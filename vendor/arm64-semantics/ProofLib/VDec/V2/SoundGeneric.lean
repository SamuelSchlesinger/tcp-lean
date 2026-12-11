/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.V2.WP

/-!
# Architecture-Parametric VDec V2 → `VDec.IR.WPGeneric` Soundness (`ProofLib.VDec.V2.SoundGeneric`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Bridges VDec V2's `V2Arch`-parametric weakest precondition (`wpOpsG`, `wpTermG`, `wpBlockG`)
    into the architecture-neutral V1 `VDec.IR.WPGeneric` judgments (`wpOpsW`, `wpTermW`,
    `IRReachesCoreW W`) once for every `V2Arch` instance (`arm64V2Arch` and other ISAs).
  - Universal `v2CalleeEnvG` resolves direct and indirect callees directly from `A.checkCall` and
    persistent `A.FnSpecAt` atoms in the caller's separation-logic context.
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 AtomSep.IPM AtomSep.ABI.V2 VDec.IR

/-! ## 0. World Compatibility Bridge (`V2WorldBridge`) -/

/-- Compatibility proofs linking a `V2Arch W.Prop_` logic to a `VDec.IR.VDecWorld` `W`. -/
class V2WorldBridge (W : VDecWorld) (A : V2Arch W.Prop_) : Prop where
  entails_eq       : A.logic.Entails = W.Entails
  emp_eq           : A.logic.emp = W.emp
  pure_eq          : A.logic.pure = W.pure
  sepConj_eq       : A.logic.sepConj = W.sepConj
  sepExists_eq     : ∀ {α : Type} (Φ : α → W.Prop_), A.logic.sepExistsT Φ = W.sepExists Φ
  bupd_eq          : A.logic.bupd = W.bupd
  ptsTo_eq         : A.logic.ptsTo = W.ptsTo
  ptsToUninit_eq   : A.logic.ptsToUninit = W.ptsToUninit
  exclFuel_eq      : A.exclFuel = W.exclFuel
  allocasUninit_eq : ∀ ab allocas idx, A.allocasUninit ab allocas idx = allocasUninitW W ab allocas idx

/-! ## 1. Generic V2 → V1 Call Environment & `ClosedWPG` Reification -/

/-- Canonical `IRCallSpecW W` wrapper for a direct V2 `GenericCallSpec` at `target`. -/
@[expose] def v2IrSpecG {W : VDecWorld} (A : V2Arch W.Prop_) (envCtx : A.EnvCtx) (target : BitVec 64)
    (spec : GenericCallSpec A.CallSig W.Prop_) (vargCount vretCount : Nat := 0) : IRCallSpecW W where
  pre argVals := A.logic.sepConj (A.FnSpecAt envCtx target spec) (spec.pre (abiValsOfVals argVals))
  post argVals retVals := spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)
  vargCount := vargCount
  vretCount := vretCount

/-- Check whether a `LowIR.Val` is a 64-bit integer word `.i64`. -/
@[expose] def isI64ValG : Val → Bool
  | .i64 _ => true
  | _ => false

/-- Check whether a `LowIR.Val` is a 128-bit vector `.v128`. -/
@[expose] def isV128ValG : Val → Bool
  | .v128 _ => true
  | _ => false

/-- Decidable check corresponding to `retValsValid rc vrc retVals`. -/
@[expose] def validRetValsBoolG (rc vrc : Nat) (retVals : List Val) : Bool :=
  match vrc with
  | 0 => (retVals.length == rc) && retVals.all isI64ValG
  | _ + 1 =>
      (retVals.length == rc + vrc) &&
      (retVals.take rc).all isI64ValG &&
      (retVals.drop rc).all isV128ValG

/-- Decidable check for indirect call argument length and trailing `.v128` SIMD arguments. -/
@[expose] def validCallArgsBoolG (acIr vac : Nat) (argVals : List Val) : Bool :=
  (argVals.length == acIr) &&
  match vac with
  | 0 => true
  | _ + 1 => (argVals.drop (acIr - vac)).all isV128ValG

/-- Expected return-list shape (`A.retCount cfg` `.i64` words followed by `A.vretCount cfg` `.v128` vectors). -/
@[expose] def validRetsG {Prop_ : Type} (A : V2Arch Prop_) (cfg : A.CallCfg) (retVals : List Val) : Bool :=
  validRetValsBoolG (A.retCount cfg) (A.vretCount cfg) retVals

theorem envGetList_lengthG (env : List Val) :
    ∀ idxs : List Nat, (envGetList env idxs).length = idxs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (envGetList_lengthG env rest)

theorem allI64G_iff_all :
    ∀ vs : List Val,
      vs.all isI64ValG = true ↔ (∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x)
  | [] => by simp
  | v :: vs => by
    have ih := allI64G_iff_all vs
    cases v <;> simp [isI64ValG, ih]

theorem allV128G_iff_all :
    ∀ vs : List Val,
      vs.all isV128ValG = true ↔ (∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q)
  | [] => by simp
  | v :: vs => by
    have ih := allV128G_iff_all vs
    cases v <;> simp [isV128ValG, ih]

theorem validRetValsBoolG_iff {rc vrc : Nat} {rv : List Val} :
    validRetValsBoolG rc vrc rv = true ↔ retValsValid rc vrc rv := by
  cases vrc with
  | zero =>
    simp only [validRetValsBoolG, retValsValid, Bool.and_eq_true, beq_iff_eq, allI64G_iff_all]
  | succ vrc' =>
    simp only [validRetValsBoolG, retValsValid, Bool.and_eq_true, beq_iff_eq,
      allI64G_iff_all, allV128G_iff_all, and_assoc]

theorem validCallArgsBoolG_iff {acIr vac : Nat} {argVals : List Val} :
    validCallArgsBoolG acIr vac argVals = true ↔
    (argVals.length = acIr ∧ callVArgsValid acIr vac argVals) := by
  cases vac with
  | zero =>
    simp only [validCallArgsBoolG, callVArgsValid, Bool.and_true, beq_iff_eq, and_true]
  | succ vac' =>
    simp only [validCallArgsBoolG, callVArgsValid, Bool.and_eq_true, beq_iff_eq, allV128G_iff_all]

theorem validRetsG_iff {Prop_ : Type} {A : V2Arch Prop_} {cfg : A.CallCfg} {rv : List Val} :
    validRetsG A cfg rv = true ↔ retValsValid (A.retCount cfg) (A.vretCount cfg) rv :=
  validRetValsBoolG_iff

/-- Address-indexed indirect-call postcondition checking expected arity & GPR/SIMD return shape. -/
@[expose] def v2CallPostAddrG {Prop_ : Type} (A : V2Arch Prop_) (spec : GenericCallSpec A.CallSig Prop_)
    (ac rc : Nat) (argVals retVals : List Val) (vac vrc : Nat := 0) : Prop_ :=
  if validCallArgsBoolG ac vac argVals && validRetValsBoolG rc vrc retVals then
    spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)
  else
    A.logic.sepExistsT fun R : Prop_ => R

/-- Canonical `IRCallSpecW W` wrapper for an indirect V2 `GenericCallSpec` at `target`. -/
@[expose] def v2IrSpecAddrG {W : VDecWorld} (A : V2Arch W.Prop_) (envCtx : A.EnvCtx) (target : BitVec 64)
    (ac rc : Nat) (spec : GenericCallSpec A.CallSig W.Prop_)
    (isSret : Bool := false) (vac vrc : Nat := 0) : IRCallSpecW W where
  pre argVals :=
    A.logic.sepConj (A.logic.pure (argVals.length = ac ∧ callVArgsValid ac vac argVals))
      (A.logic.sepConj (A.FnSpecAt envCtx target spec) (spec.pre (abiValsOfVals argVals)))
  post argVals retVals := v2CallPostAddrG A spec ac rc argVals retVals vac vrc
  isSret := isSret
  vargCount := vac
  vretCount := vrc

/-- Universal V2 `CalleeEnvW W` backed by `A.FnSpecAt` in the caller's heap. -/
@[expose] def v2CalleeEnvG {W : VDecWorld} (A : V2Arch W.Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg) :
    CalleeEnvW W where
  symAddr := A.symAddr cfg
  hasCall symId irSpec :=
    ∃ (spec : GenericCallSpec A.CallSig W.Prop_) (nIrArgs retCount vretCount : Nat),
      A.checkCall cfg (some symId) nIrArgs retCount spec.sig false
        (A.symSimdSig cfg symId).1 vretCount = true ∧
      irSpec = v2IrSpecG A envCtx (A.symAddr cfg symId) spec
        (A.symSimdSig cfg symId).1 vretCount
  hasCallAddr target irSpec :=
    ∃ (spec : GenericCallSpec A.CallSig W.Prop_) (isSret : Bool)
      (nIrArgs retCount vargCount vretCount : Nat),
      A.checkCall cfg none nIrArgs retCount spec.sig isSret vargCount vretCount = true ∧
      irSpec = v2IrSpecAddrG A envCtx target nIrArgs retCount spec isSret vargCount vretCount
  hasTailCall symId irSpec :=
    ∃ (spec : GenericCallSpec A.CallSig W.Prop_) (nIrArgs retCount vretCount : Nat),
      A.checkTailCall cfg symId nIrArgs retCount spec.sig
        (A.symSimdSig cfg symId).1 vretCount = true ∧
      irSpec = v2IrSpecG A envCtx (A.symAddr cfg symId) spec
        (A.symSimdSig cfg symId).1 vretCount
  hasCall_to_tail := fun symId _ ⟨spec, nIrArgs, retCount, vretCount, hchk, hir⟩ =>
    ⟨spec, nIrArgs, retCount, vretCount,
      A.checkCall_to_tail cfg symId nIrArgs retCount spec.sig
        (A.symSimdSig cfg symId).1 vretCount hchk, hir⟩

private def reifyPredG {Prop_ : Type} [L : IpmLogic Prop_] (Φ : Prop_ → Prop) : Prop_ :=
  L.sepExistsT fun P' : Prop_ => L.sepConj (L.pure (Φ P')) P'

private theorem reifyPredG_closedWP {Prop_ : Type} [L : IpmLogic Prop_] {Φ : Prop_ → Prop}
    (hconseq : ∀ {P Q}, L.Entails P Q → Φ Q → Φ P)
    (hbupd : ∀ {P}, Φ P → Φ (L.bupd P))
    (hpure : ∀ {φ : Prop} {P}, (φ → Φ P) → Φ (L.sepConj (L.pure φ) P))
    (hex : ∀ {f : Prop_ → Prop_}, (∀ x, Φ (f x)) → Φ (L.sepExistsT f))
    (huninit : ∀ (addr : BitVec 64) (len : Nat) (R : Prop_),
      (∀ bs : List (BitVec 8), bs.length = len → Φ (L.sepConj (L.ptsTo addr .full bs) R)) →
      Φ (L.sepConj (L.ptsToUninit addr len) R)) :
    @ClosedWPG Prop_ L (reifyPredG Φ) := by
  have hself : Φ (reifyPredG Φ) := by
    unfold reifyPredG
    refine hex fun P' => hpure fun hP' => hP'
  constructor
  · have hb : Φ (L.bupd (reifyPredG Φ)) := hbupd hself
    unfold reifyPredG
    refine L.entails_trans ?_
      (L.sepExistsT_intro (fun P' : Prop_ => L.sepConj (L.pure (Φ P')) P') (L.bupd (reifyPredG Φ)))
    exact L.pure_sepConj_intro_left hb L.entails_rfl
  · intro addr len P h
    have hu : Φ (L.sepConj (L.ptsToUninit addr len) P) :=
      huninit addr len P fun bs hbs => hconseq (h bs hbs) hself
    unfold reifyPredG
    refine L.entails_trans ?_
      (L.sepExistsT_intro (fun P' : Prop_ => L.sepConj (L.pure (Φ P')) P')
        (L.sepConj (L.ptsToUninit addr len) P))
    exact L.pure_sepConj_intro_left hu L.entails_rfl

private theorem reifyPredG_unwrap {Prop_ : Type} [L : IpmLogic Prop_] {Φ : Prop_ → Prop} {P : Prop_}
    (hconseq : ∀ {A B}, L.Entails A B → Φ B → Φ A)
    (hpure : ∀ {φ : Prop} {A}, (φ → Φ A) → Φ (L.sepConj (L.pure φ) A))
    (hex : ∀ {f : Prop_ → Prop_}, (∀ x, Φ (f x)) → Φ (L.sepExistsT f))
    (h : L.Entails P (reifyPredG Φ)) :
    Φ P :=
  hconseq h (hex fun _ => hpure fun hP' => hP')

private theorem wpModalG_elim_closed {Prop_ : Type} [L : IpmLogic Prop_] {P Q R : Prop_}
    (hcl : @ClosedWPG Prop_ L R)
    (hp : L.Entails P (@wpModalG Prop_ L Q)) (hq : L.Entails Q R) : L.Entails P R := by
  refine L.entails_trans hp ?_
  have hw : L.Entails (@wpModalG Prop_ L Q) (L.sepConj (@wpModalG Prop_ L Q) (L.sepImp Q R)) :=
    L.entails_trans (L.entails_of_eq (L.sepConj_emp _).symm)
      (L.sepConj_mono_right _ (L.sepImp_intro (by rw [L.emp_sepConj]; exact hq)))
  refine L.entails_trans hw ?_
  have hstep1 : L.Entails (@wpModalG Prop_ L Q) (L.sepImp (L.pure (@ClosedWPG Prop_ L R)) (L.sepImp (L.sepImp Q R) R)) := by
    unfold wpModalG; exact L.sepForallT_elim _ R
  have hstep2 : L.Entails (L.sepImp (L.pure (@ClosedWPG Prop_ L R)) (L.sepImp (L.sepImp Q R) R))
      (L.sepImp (L.sepImp Q R) R) := by
    rw [← L.sepConj_emp (L.sepImp (L.pure (@ClosedWPG Prop_ L R)) (L.sepImp (L.sepImp Q R) R))]
    exact L.entails_trans (L.sepConj_mono_right _ (L.pure_intro hcl)) (L.sepImp_mp _ _)
  exact L.entails_trans (L.sepConj_mono_left _ (L.entails_trans hstep1 hstep2)) (L.sepImp_mp _ _)

/-! ## 2. Transport Helpers Between `A.logic` and `W` -/

private theorem toW_entails {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {P Q : W.Prop_} (h : A.logic.Entails P Q) :
    W.Entails P Q := by
  rwa [← B.entails_eq]

private theorem ofW_entails {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {P Q : W.Prop_} (h : W.Entails P Q) :
    A.logic.Entails P Q := by
  rwa [B.entails_eq]

private theorem wpOpsW_conseqL {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P Q : W.Prop_}
    {K : List Val → W.Prop_ → Prop}
    (h : A.logic.Entails P Q) (hw : wpOpsW W callees ab ops env Q K) :
    wpOpsW W callees ab ops env P K :=
  wpOpsW.conseq (toW_entails h) hw

private theorem wpOpsW_bupdL {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : W.Prop_}
    {K : List Val → W.Prop_ → Prop}
    (hw : wpOpsW W callees ab ops env P K) :
    wpOpsW W callees ab ops env (A.logic.bupd P) K := by
  rw [B.bupd_eq]; exact wpOpsW.bupd hw

private theorem wpOpsW_pureL {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {φ : Prop} {P : W.Prop_}
    {K : List Val → W.Prop_ → Prop}
    (hw : φ → wpOpsW W callees ab ops env P K) :
    wpOpsW W callees ab ops env (A.logic.sepConj (A.logic.pure φ) P) K := by
  rw [B.sepConj_eq, B.pure_eq]; exact wpOpsW.pure_left hw

private theorem wpOpsW_existsL {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {f : W.Prop_ → W.Prop_} {K : List Val → W.Prop_ → Prop}
    (hw : ∀ x, wpOpsW W callees ab ops env (f x) K) :
    wpOpsW W callees ab ops env (A.logic.sepExistsT f) K := by
  rw [B.sepExists_eq]; exact wpOpsW.exists_left hw

private theorem wpOpsW_uninitL {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    (addr : BitVec 64) (len : Nat) (R : W.Prop_)
    {K : List Val → W.Prop_ → Prop}
    (hw : ∀ bs : List (BitVec 8), bs.length = len →
      wpOpsW W callees ab ops env (A.logic.sepConj (A.logic.ptsTo addr .full bs) R) K) :
    wpOpsW W callees ab ops env (A.logic.sepConj (A.logic.ptsToUninit addr len) R) K := by
  rw [B.sepConj_eq, B.ptsToUninit_eq]
  refine wpOpsW.materialize_uninit addr len fun bs hbs => ?_
  have h := hw bs hbs
  rwa [B.sepConj_eq, B.ptsTo_eq] at h

/-! ## 3. Generic Soundness of `wpOpsG`, `wpTermG`, and `wpBlockG` into `WPGeneric` -/

/-- Lift any V2 `wpOpsG` derivation into V1 `VDec.IR.wpOpsW W`. -/
theorem wpOpsG_soundW {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : W.Prop_}
    {K : List Val → W.Prop_ → Prop}
    {K2 : List Val → W.Prop_}
    (hconseq : ∀ {env' B C}, A.logic.Entails B C → K env' C → K env' B)
    (hbupd : ∀ {env' B}, K env' B → K env' (A.logic.bupd B))
    (hpure : ∀ {env'} {φ : Prop} {B}, (φ → K env' B) → K env' (A.logic.sepConj (A.logic.pure φ) B))
    (hex : ∀ {env'} {f : W.Prop_ → W.Prop_}, (∀ x, K env' (f x)) → K env' (A.logic.sepExistsT f))
    (huninit : ∀ (env' : List Val) (addr : BitVec 64) (len : Nat) (R : W.Prop_),
      (∀ bs : List (BitVec 8), bs.length = len →
        K env' (A.logic.sepConj (A.logic.ptsTo addr .full bs) R)) →
      K env' (A.logic.sepConj (A.logic.ptsToUninit addr len) R))
    (hcont : ∀ env' P', A.logic.Entails P' (K2 env') → K env' P')
    (hwp : A.logic.Entails P (wpOpsG A envCtx cfg allocaBase ops env K2)) :
    wpOpsW W (v2CalleeEnvG A envCtx cfg) allocaBase ops env P K := by
  letI := A.logic
  let callees := v2CalleeEnvG A envCtx cfg
  induction ops generalizing env P with
  | nil =>
    let R := reifyPredG (K env)
    have hcl : @ClosedWPG W.Prop_ A.logic R := reifyPredG_closedWP
      (fun h => hconseq h) hbupd hpure hex (fun addr len _R h => huninit env addr len _R h)
    have hent : A.logic.Entails P R := wpModalG_elim_closed hcl hwp <| by
      unfold R reifyPredG
      refine A.logic.entails_trans ?_
        (A.logic.sepExistsT_intro (fun P' : W.Prop_ => A.logic.sepConj (A.logic.pure (K env P')) P') (K2 env))
      exact A.logic.pure_sepConj_intro_left (hcont env (K2 env) A.logic.entails_rfl) A.logic.entails_rfl
    exact wpOpsW.nil (reifyPredG_unwrap (fun h => hconseq h) hpure hex hent)
  | cons op rest ih =>
    let R := reifyPredG (fun P' => wpOpsW W callees allocaBase (op :: rest) env P' K)
    have hcl : @ClosedWPG W.Prop_ A.logic R := reifyPredG_closedWP
      wpOpsW_conseqL wpOpsW_bupdL wpOpsW_pureL wpOpsW_existsL
      (fun addr len R0 h => wpOpsW_uninitL addr len R0 h)
    have hstep_r : A.logic.Entails
        (wpOpBodyG A envCtx cfg allocaBase op env (fun env' => wpOpsG A envCtx cfg allocaBase rest env' K2))
        R := by
      let wrap (Q0 : W.Prop_)
          (hw : wpOpsW W callees allocaBase (op :: rest) env Q0 K) :
          A.logic.Entails Q0 R :=
        A.logic.entails_trans (A.logic.pure_sepConj_intro_left hw A.logic.entails_rfl)
          (A.logic.sepExistsT_intro
            (fun P' : W.Prop_ => A.logic.sepConj (A.logic.pure (wpOpsW W callees allocaBase (op :: rest) env P' K)) P')
            Q0)
      unfold wpOpBodyG
      cases op with
      | pure pOp args =>
        dsimp only
        let Q0 := wpOpsG A envCtx cfg allocaBase rest
          (evalPureOp (A.symAddr cfg) allocaBase pOp (envGetList env args) :: env) K2
        refine wrap Q0 (wpOpsW_step ?_)
        exact ih A.logic.entails_rfl
      | undef64 =>
        dsimp only
        let Q0 := A.logic.sepForallT fun v : BitVec 64 =>
          wpOpsG A envCtx cfg allocaBase rest (.i64 v :: env) K2
        refine wrap Q0 (wpOpsW_step ?_)
        intro v
        exact ih (A.logic.sepForallT_elim _ v)
      | load w signed out64 addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w signed out64 bs :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs) W) (wpOpsW_step ?_)
        refine ⟨dq, bs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | loadPair64 addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs1 =>
          A.logic.sepExistsT_elim fun bs2 => A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
            (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2))
          (wpOpsG A envCtx cfg allocaBase rest
            (.i64 (Arm64.word64OfBytesLE bs2 0) :: .i64 (Arm64.word64OfBytesLE bs1 0) :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
            (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2) W))
          (wpOpsW_step ?_)
        refine ⟨dq, bs1, bs2, W, hlen.1, hlen.2, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          exact ih (by rw [← A.logic.sepConj_assoc]; exact A.logic.sepImp_mp_symm _ _)
      | loadD addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest
            (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs) W) (wpOpsW_step ?_)
        refine ⟨dq, bs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | loadQ addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest
            (.v128 (Arm64.word128OfBytesLE bs 0) :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs) W) (wpOpsW_step ?_)
        refine ⟨dq, bs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | loadPairQ addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs1 =>
          A.logic.sepExistsT_elim fun bs2 => A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
            (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2))
          (wpOpsG A envCtx cfg allocaBase rest
            (.v128 (Arm64.word128OfBytesLE bs2 0) :: .v128 (Arm64.word128OfBytesLE bs1 0) :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
            (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2) W))
          (wpOpsW_step ?_)
        refine ⟨dq, bs1, bs2, W, hlen.1, hlen.2, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          exact ih (by rw [← A.logic.sepConj_assoc]; exact A.logic.sepImp_mp_symm _ _)
      | loadVecN q n addrIdx =>
        dsimp only
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest ((decodeVecN q n bs).reverse ++ env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs) W) (wpOpsW_step ?_)
        refine ⟨dq, bs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | store w addrIdx valIdx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bsNew := encodeStoreVal w (envGet env valIdx)
        let W := A.logic.sepImp (A.logic.ptsTo addr .full bsNew) (wpOpsG A envCtx cfg allocaBase rest env K2)
        rw [A.logic.sepOr_sepConj_left]
        refine A.logic.sepOr_elim ?_ ?_
        · refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr w.bytes) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inl ?_, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
        · rw [A.logic.sepExistsT_sepConj_left]
          refine A.logic.sepExistsT_elim fun oldBs => ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.pure_sepConj_elim_left fun hlen => ?_
          refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inr ⟨oldBs, hlen, ?_⟩, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | storePair64 addrIdx val1Idx val2Idx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bs1 := leBytes64 (envGet env val1Idx).as64
        let bs2 := leBytes64 (envGet env val2Idx).as64
        let W := A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo addr .full bs1) (A.logic.ptsTo (addr + 8#64) .full bs2))
          (wpOpsG A envCtx cfg allocaBase rest env K2)
        refine A.logic.entails_trans (A.logic.bupd_frame_r _ W) (A.logic.entails_trans (A.logic.bupd_mono ?_) hcl.1)
        refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr 16) W) (wpOpsW_step ?_)
        refine ⟨W, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.bupd_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.bupd_intro _
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          exact ih (by rw [← A.logic.sepConj_assoc]; exact A.logic.sepImp_mp_symm _ _)
      | storeD addrIdx valIdx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bsNew := leBytes64 ((envGet env valIdx).as128.truncate 64)
        let W := A.logic.sepImp (A.logic.ptsTo addr .full bsNew) (wpOpsG A envCtx cfg allocaBase rest env K2)
        rw [A.logic.sepOr_sepConj_left]
        refine A.logic.sepOr_elim ?_ ?_
        · refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr 8) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inl ?_, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
        · rw [A.logic.sepExistsT_sepConj_left]
          refine A.logic.sepExistsT_elim fun oldBs => ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.pure_sepConj_elim_left fun hlen => ?_
          refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inr ⟨oldBs, hlen, ?_⟩, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | storeQ addrIdx valIdx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bsNew := leBytes128 (envGet env valIdx).as128
        let W := A.logic.sepImp (A.logic.ptsTo addr .full bsNew) (wpOpsG A envCtx cfg allocaBase rest env K2)
        rw [A.logic.sepOr_sepConj_left]
        refine A.logic.sepOr_elim ?_ ?_
        · refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr 16) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inl ?_, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
        · rw [A.logic.sepExistsT_sepConj_left]
          refine A.logic.sepExistsT_elim fun oldBs => ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.pure_sepConj_elim_left fun hlen => ?_
          refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inr ⟨oldBs, hlen, ?_⟩, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | storePairQ addrIdx val1Idx val2Idx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bs1 := leBytes128 (envGet env val1Idx).as128
        let bs2 := leBytes128 (envGet env val2Idx).as128
        let W := A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo addr .full bs1) (A.logic.ptsTo (addr + 16#64) .full bs2))
          (wpOpsG A envCtx cfg allocaBase rest env K2)
        refine A.logic.entails_trans (A.logic.bupd_frame_r _ W) (A.logic.entails_trans (A.logic.bupd_mono ?_) hcl.1)
        refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr 32) W) (wpOpsW_step ?_)
        refine ⟨W, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.bupd_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.bupd_intro _
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          exact ih (by rw [← A.logic.sepConj_assoc]; exact A.logic.sepImp_mp_symm _ _)
      | storeVecN q addrIdx valIdxs =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bsNew := encodeVecN q (envGetList env valIdxs)
        let total := valIdxs.length * (if q then 16 else 8)
        let W := A.logic.sepImp (A.logic.ptsTo addr .full bsNew) (wpOpsG A envCtx cfg allocaBase rest env K2)
        rw [A.logic.sepOr_sepConj_left]
        refine A.logic.sepOr_elim ?_ ?_
        · refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr total) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inl ?_, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
        · rw [A.logic.sepExistsT_sepConj_left]
          refine A.logic.sepExistsT_elim fun oldBs => ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.pure_sepConj_elim_left fun hlen => ?_
          refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
          refine ⟨W, Or.inr ⟨oldBs, hlen, ?_⟩, ?_⟩
          · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
          · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | loadAtomic w out64 addrIdx =>
        dsimp only
        refine A.logic.pure_sepConj_elim_left fun halign => ?_
        refine A.logic.sepExistsT_elim fun dq => A.logic.sepExistsT_elim fun bs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let W := A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 bs :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs) W) (wpOpsW_step ?_)
        refine ⟨halign, dq, bs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | storeAtomic w addrIdx valIdx =>
        dsimp only
        let addr := (envGet env addrIdx).as64
        let bsNew := encodeStoreVal w (envGet env valIdx)
        let W := A.logic.sepImp (A.logic.ptsTo addr .full bsNew) (wpOpsG A envCtx cfg allocaBase rest env K2)
        refine A.logic.pure_sepConj_elim_left fun halign => ?_
        refine A.logic.entails_trans (A.logic.bupd_frame_r _ W) (A.logic.entails_trans (A.logic.bupd_mono ?_) hcl.1)
        refine wrap (A.logic.sepConj (A.logic.ptsToUninit addr w.bytes) W) (wpOpsW_step ?_)
        refine ⟨halign, W, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.bupd_eq, ← B.sepConj_eq, ← B.ptsToUninit_eq]; exact A.logic.bupd_intro _
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | atomicRmw aop w out64 addrIdx valIdx =>
        dsimp only
        refine A.logic.pure_sepConj_elim_left fun halign => ?_
        refine A.logic.sepExistsT_elim fun oldBs => A.logic.pure_sepConj_elim_left fun hlen => ?_
        let addr := (envGet env addrIdx).as64
        let argVal := envGet env valIdx
        let W := A.logic.sepImp (A.logic.ptsTo addr .full (encodeAtomicRmwBytes aop w oldBs argVal))
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
        refine ⟨halign, oldBs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | cas w out64 addrIdx cmpIdx newValIdx =>
        dsimp only
        refine A.logic.pure_sepConj_elim_left fun halign => ?_
        refine A.logic.sepExistsT_elim fun oldBs => A.logic.pure_sepConj_elim_left fun hlen => ?_
        let addr := (envGet env addrIdx).as64
        let cmpVal := envGet env cmpIdx
        let newVal := envGet env newValIdx
        let W := A.logic.sepImp (A.logic.ptsTo addr .full (encodeCasBytes w oldBs cmpVal newVal))
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K2)
        refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) W) (wpOpsW_step ?_)
        refine ⟨halign, oldBs, W, hlen, ?_, ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]; exact ih (A.logic.sepImp_mp_symm _ _)
      | stxr w addrIdx valIdx =>
        dsimp only
        refine A.logic.pure_sepConj_elim_left fun halign => ?_
        refine A.logic.sepExistsT_elim fun fuel => A.logic.sepExistsT_elim fun oldBs =>
          A.logic.pure_sepConj_elim_left fun hlen => ?_
        let addr := (envGet env addrIdx).as64
        let bsNew := encodeStoreVal w (envGet env valIdx)
        rw [B.exclFuel_eq]
        let Bstxr := A.logic.sepAnd
          (A.logic.sepImp (A.logic.sepConj (A.logic.ptsTo addr .full bsNew) (W.exclFuel fuel))
            (wpOpsG A envCtx cfg allocaBase rest (.i32 0#32 :: env) K2))
          (A.logic.sepImp (A.logic.pure (0 < fuel))
            (A.logic.sepImp (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) (W.exclFuel (fuel - 1)))
              (wpOpsG A envCtx cfg allocaBase rest (.i32 1#32 :: env) K2)))
        refine wrap (A.logic.sepConj (A.logic.ptsTo addr .full oldBs) (A.logic.sepConj (W.exclFuel fuel) Bstxr))
          (wpOpsW_step ?_)
        refine ⟨halign, fuel, oldBs, Bstxr, hlen, ?_, ?_, fun hpos => ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.ptsTo_eq]; exact A.logic.entails_rfl
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          refine ih ?_
          rw [← A.logic.sepConj_assoc]
          exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.sepAnd_elim_left _ _))
            (A.logic.sepImp_mp_symm _ _)
        · rw [← B.sepConj_eq, ← B.ptsTo_eq]
          refine ih ?_
          rw [← A.logic.sepConj_assoc]
          refine A.logic.entails_trans
            (A.logic.sepConj_mono_right _ (A.logic.entails_trans (A.logic.sepAnd_elim_right _ _) ?_))
            (A.logic.sepImp_mp_symm _ _)
          rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure (0 < fuel)) _)]
          exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hpos))
            (A.logic.sepImp_mp _ _)
      | call sym argIdxs retCount vretCount =>
        dsimp only
        refine A.logic.sepExistsT_elim fun spec => A.logic.pure_sepConj_elim_left fun hchk => ?_
        let argVals := envGetList env argIdxs
        let Wk := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (A.logic.pure (retValsValid retCount vretCount retVals))
            (A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
              (wpOpsG A envCtx cfg allocaBase rest (retVals.reverse ++ env) K2))
        let irSpec := v2IrSpecG A envCtx (A.symAddr cfg sym) spec (A.symSimdSig cfg sym).1 vretCount
        let P0 := A.logic.sepConj (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
          (spec.pre (abiValsOfVals argVals))) Wk
        have hhas : callees.hasCall sym irSpec :=
          ⟨spec, argIdxs.length, retCount, vretCount, hchk, rfl⟩
        refine A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_assoc _ _ _).symm) ?_
        refine wrap P0 (wpOpsW_step ?_)
        have hstepK : ∀ retVals : List Val, retValsValid retCount vretCount retVals →
            wpOpsW W callees allocaBase rest (retVals.reverse ++ env)
              (W.sepConj (irSpec.post argVals retVals) Wk) K := by
          intro retVals hval
          rw [← B.sepConj_eq]; refine ih ?_
          have hw1 : A.logic.Entails (A.logic.sepConj (irSpec.post argVals retVals) Wk)
              (A.logic.sepConj (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                (A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                  (wpOpsG A envCtx cfg allocaBase rest (retVals.reverse ++ env) K2))) := by
            refine A.logic.sepConj_mono_right _ ?_
            refine A.logic.entails_trans (A.logic.sepForallT_elim _ retVals) ?_
            rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure _) _)]
            exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hval))
              (A.logic.sepImp_mp _ _)
          exact A.logic.entails_trans hw1 (A.logic.sepImp_mp_symm _ _)
        cases vretCount with
        | zero =>
          refine ⟨irSpec, Wk, hhas, ?_, fun retVals hlen h64 => hstepK retVals ⟨hlen, h64⟩⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        | succ vrc' =>
          refine ⟨irSpec, Wk, hhas, ?_, fun retVals hval => hstepK retVals hval⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
      | callIndirect targetIdx argIdxs retCount isSret vargCount vretCount =>
        dsimp only
        refine A.logic.sepExistsT_elim fun spec =>
          A.logic.pure_sepConj_elim_left fun ⟨hchk, hvargs⟩ => ?_
        let target := (envGet env targetIdx).as64
        let argVals := envGetList env argIdxs
        let Wk := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (A.logic.pure (retValsValid retCount vretCount retVals))
            (A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
              (wpOpsG A envCtx cfg allocaBase rest (retVals.reverse ++ env) K2))
        let irSpec := v2IrSpecAddrG A envCtx target argIdxs.length retCount spec isSret vargCount vretCount
        let P0 := A.logic.sepConj
          (A.logic.sepConj (A.logic.pure (argVals.length = argIdxs.length ∧
              callVArgsValid argIdxs.length vargCount argVals))
            (A.logic.sepConj (A.FnSpecAt envCtx target spec) (spec.pre (abiValsOfVals argVals)))) Wk
        have hargLen : argVals.length = argIdxs.length := envGetList_lengthG env argIdxs
        have hpreP0 : A.logic.Entails
            (A.logic.sepConj (A.logic.sepConj (A.FnSpecAt envCtx target spec)
              (spec.pre (abiValsOfVals argVals))) Wk) P0 :=
          A.logic.sepConj_mono_left Wk
            (A.logic.pure_sepConj_intro_left ⟨hargLen, hvargs⟩ A.logic.entails_rfl)
        refine A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_assoc _ _ _).symm) ?_
        refine A.logic.entails_trans hpreP0 ?_
        refine wrap P0 (wpOpsW_step ?_)
        have hhas : callees.hasCallAddr target irSpec :=
          ⟨spec, isSret, argIdxs.length, retCount, vargCount, vretCount, hchk, rfl⟩
        have hstepK : ∀ retVals : List Val, retValsValid retCount vretCount retVals →
            wpOpsW W callees allocaBase rest (retVals.reverse ++ env)
              (W.sepConj (irSpec.post argVals retVals) Wk) K := by
          intro retVals hval
          rw [← B.sepConj_eq]; refine ih ?_
          have hcond : (validCallArgsBoolG argIdxs.length vargCount argVals &&
              validRetValsBoolG retCount vretCount retVals) = true := by
            rw [Bool.and_eq_true, validCallArgsBoolG_iff, validRetValsBoolG_iff]
            exact ⟨⟨hargLen, hvargs⟩, hval⟩
          have hpostEq : irSpec.post argVals retVals =
              spec.post (abiValsOfVals argVals) (abiValsOfVals retVals) := by
            simp only [irSpec, v2IrSpecAddrG, v2CallPostAddrG, hcond, ↓reduceIte]
          rw [hpostEq]
          refine A.logic.entails_trans ?_
            (A.logic.sepImp_mp_symm (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)) _)
          refine A.logic.sepConj_mono_right _ ?_
          refine A.logic.entails_trans (A.logic.sepForallT_elim _ retVals) ?_
          rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure _) _)]
          exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hval))
            (A.logic.sepImp_mp _ _)
        cases vargCount <;> cases vretCount
        · refine ⟨irSpec, Wk, hhas, rfl, ?_, fun retVals hlen h64 => hstepK retVals ⟨hlen, h64⟩⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, fun retVals hval => hstepK retVals hval⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, fun retVals hval => hstepK retVals hval⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, fun retVals hval => hstepK retVals hval⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
    have hent : A.logic.Entails P R := wpModalG_elim_closed hcl hwp hstep_r
    exact reifyPredG_unwrap (Φ := fun P' => wpOpsW W callees allocaBase (op :: rest) env P' K)
      wpOpsW_conseqL wpOpsW_pureL wpOpsW_existsL hent

private theorem wpOpsW_flatten_nil_aux {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : W.Prop_}
    {k k0 : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env P k0)
    (hk0 : ∀ e q, k0 e q → wpOpsW W callees allocaBase [] e q k) :
    wpOpsW W callees allocaBase ops env P k := by
  induction h with
  | nil hk => exact hk0 _ _ hk
  | step hs _ ih => exact wpOpsW.step hs fun e q hq => ih e q hq hk0
  | conseq hc _ ih => exact wpOpsW.conseq hc (ih hk0)
  | bupd _ ih => exact wpOpsW.bupd (ih hk0)
  | pure_left _ ih => exact wpOpsW.pure_left fun hp => ih hp hk0
  | exists_left _ ih => exact wpOpsW.exists_left fun x => ih x hk0
  | materialize_uninit addr len _ ih =>
    exact wpOpsW.materialize_uninit addr len fun bs hbs => ih bs hbs hk0

private theorem wpOpsW_flatten_nil {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : W.Prop_}
    {k : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env P (fun env' P' => wpOpsW W callees allocaBase [] env' P' k)) :
    wpOpsW W callees allocaBase ops env P k :=
  wpOpsW_flatten_nil_aux h (fun _ _ hk => hk)

private theorem wpOpsW_nil_subst_env_aux {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env0 : List Val} {P : W.Prop_}
    {k1 k2 : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env0 P k1)
    (hmono : ∀ Q, k1 env0 Q → k2 env0 Q)
    (hops : ops = []) :
    wpOpsW W callees allocaBase [] env0 P k2 := by
  induction h with
  | nil hk => exact wpOpsW.nil (hmono _ hk)
  | step => cases hops
  | conseq hc _ ih => exact wpOpsW.conseq hc (ih hmono hops)
  | bupd _ ih => exact wpOpsW.bupd (ih hmono hops)
  | pure_left _ ih => exact wpOpsW.pure_left fun hphi => ih hphi hmono hops
  | exists_left _ ih => exact wpOpsW.exists_left fun x => ih x hmono hops
  | materialize_uninit addr len _ ih =>
    exact wpOpsW.materialize_uninit addr len fun bs hbs => ih bs hbs hmono hops

private theorem wpOpsW_nil_subst_env {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {env : List Val} {P : W.Prop_}
    {k1 k2 : List Val → W.Prop_ → Prop}
    (hmono : ∀ Q, k1 env Q → k2 env Q)
    (h : wpOpsW W callees allocaBase [] env P k1) :
    wpOpsW W callees allocaBase [] env P k2 :=
  wpOpsW_nil_subst_env_aux h hmono rfl

private theorem wpSwitchG_soundW {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64}
    {onJump1 : BlockId → List Val → W.Prop_}
    {onJump2 : BlockId → List Val → W.Prop_ → Prop}
    {env : List Val} {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)}
    {P : W.Prop_}
    (hjump : ∀ b a P', A.logic.Entails P' (onJump1 b a) → onJump2 b a P')
    (h : A.logic.Entails P (@wpSwitchG W.Prop_ A.logic onJump1 env (envGet env scrut).as64 cases)) :
    wpOpsW W callees allocaBase [] env P
      (fun env' P' => wpSwitchW W onJump2 env' (envGet env' scrut).as64 P' cases) := by
  letI := A.logic
  induction cases generalizing P with
  | nil =>
    have hfalse : A.logic.Entails P (A.logic.sepConj (A.logic.pure False) A.logic.emp) :=
      A.logic.entails_trans h (A.logic.entails_of_eq (A.logic.sepConj_emp (A.logic.pure False)).symm)
    exact wpOpsW_conseqL hfalse (wpOpsW_pureL False.elim)
  | cons c rest ih =>
    rcases c with ⟨k, tgt, args⟩
    by_cases hk : (envGet env scrut).as64 = k
    · refine wpOpsW.nil ⟨fun _ => ?_, fun hne => absurd hk hne⟩
      refine hjump tgt (envGetList env args) P ?_
      refine A.logic.entails_trans h (A.logic.entails_trans (A.logic.sepAnd_elim_left _ _) ?_)
      rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure ((envGet env scrut).as64 = k)) _)]
      exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hk))
        (A.logic.sepImp_mp _ _)
    · have hrest : A.logic.Entails P (@wpSwitchG W.Prop_ A.logic onJump1 env (envGet env scrut).as64 rest) := by
        refine A.logic.entails_trans h (A.logic.entails_trans (A.logic.sepAnd_elim_right _ _) ?_)
        rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure ((envGet env scrut).as64 ≠ k)) _)]
        exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hk))
          (A.logic.sepImp_mp _ _)
      exact wpOpsW_nil_subst_env (fun P' hs => ⟨fun heq => absurd heq hk, fun _ => hs⟩) (ih hrest)

private theorem wpTermG_soundW {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post1 tailPost1 post2 tailPost2 : List Val → W.Prop_}
    {t : Term} {env : List Val} {P : W.Prop_}
    (K_ir : BlockId → List Val → W.Prop_ → Prop)
    (hjump : ∀ b a P',
      A.logic.Entails P' (@reifyPredG W.Prop_ A.logic (fun Q =>
        IRReachesCoreW W fn (v2CalleeEnvG A envCtx cfg) allocaBase post2 tailPost2 b a Q)) →
      K_ir b a P')
    (hret : ∀ rv, A.logic.Entails (post1 rv) (post2 rv))
    (htail : ∀ rv, A.logic.Entails (tailPost1 rv) (tailPost2 rv))
    (hretBad : ∀ rv P', fn.allocas = [] → validRetsG A cfg rv = false →
      A.logic.Entails P' (A.logic.bupd (post2 rv)))
    (htailBad : ∀ rv P', validRetsG A cfg rv = false →
      A.logic.Entails P' (A.logic.bupd (tailPost2 rv)))
    (h : A.logic.Entails P (wpTermG A envCtx cfg
      (fun b a => @reifyPredG W.Prop_ A.logic (fun Q =>
        IRReachesCoreW W fn (v2CalleeEnvG A envCtx cfg) allocaBase post2 tailPost2 b a Q))
      post1 t env fn.allocas allocaBase tailPost1)) :
    wpOpsW W (v2CalleeEnvG A envCtx cfg) allocaBase [] env P
      (fun env' P' => wpTermW W (v2CalleeEnvG A envCtx cfg) K_ir
        (fun rv Q => W.Entails Q (W.bupd (post2 rv))) t env' P' fn.allocas allocaBase
        (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv)))) := by
  letI := A.logic
  let callees := v2CalleeEnvG A envCtx cfg
  let R_blk : BlockId → List Val → W.Prop_ := fun b a =>
    reifyPredG (fun Q => IRReachesCoreW W fn callees allocaBase post2 tailPost2 b a Q)
  let R := reifyPredG (fun P' =>
    wpOpsW W callees allocaBase [] env P'
      (fun env' P'' => wpTermW W callees K_ir
        (fun rv Q => W.Entails Q (W.bupd (post2 rv))) t env' P'' fn.allocas allocaBase
        (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv)))))
  have hcl : @ClosedWPG W.Prop_ A.logic R :=
    reifyPredG_closedWP wpOpsW_conseqL wpOpsW_bupdL wpOpsW_pureL wpOpsW_existsL
      (fun addr len R0 h => wpOpsW_uninitL addr len R0 h)
  have wrap (Q0 : W.Prop_)
      (hw : wpOpsW W callees allocaBase [] env Q0
        (fun env' P'' => wpTermW W callees K_ir
          (fun rv Q => W.Entails Q (W.bupd (post2 rv))) t env' P'' fn.allocas allocaBase
          (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv))))) :
      A.logic.Entails Q0 R :=
    A.logic.entails_trans (A.logic.pure_sepConj_intro_left hw A.logic.entails_rfl)
      (A.logic.sepExistsT_intro (fun P' : W.Prop_ =>
        A.logic.sepConj (A.logic.pure (wpOpsW W callees allocaBase [] env P'
          (fun env' P'' => wpTermW W callees K_ir
            (fun rv Q => W.Entails Q (W.bupd (post2 rv))) t env' P'' fn.allocas allocaBase
            (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv)))))) P') Q0)
  have hstep_r : A.logic.Entails
      (wpTermBodyG A envCtx cfg R_blk post1 t env fn.allocas allocaBase tailPost1) R := by
    unfold wpTermBodyG
    cases t with
    | jump target argIdxs =>
      dsimp only
      exact wrap (R_blk target (envGetList env argIdxs)) (wpOpsW.nil (hjump _ _ _ A.logic.entails_rfl))
    | condBr c tTarget tArgs fTarget fArgs =>
      dsimp only
      let B := A.logic.sepAnd
        (A.logic.sepImp (A.logic.pure (evalCond env c = true)) (R_blk tTarget (envGetList env tArgs)))
        (A.logic.sepImp (A.logic.pure (evalCond env c = false)) (R_blk fTarget (envGetList env fArgs)))
      refine wrap B (wpOpsW.nil ⟨fun ht => ?_, fun hf => ?_⟩)
      · refine hjump _ _ B ?_
        refine A.logic.entails_trans (A.logic.sepAnd_elim_left _ _) ?_
        rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure (evalCond env c = true)) _)]
        exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro ht))
          (A.logic.sepImp_mp _ _)
      · refine hjump _ _ B ?_
        refine A.logic.entails_trans (A.logic.sepAnd_elim_right _ _) ?_
        rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure (evalCond env c = false)) _)]
        exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hf))
          (A.logic.sepImp_mp _ _)
    | ret valIdxs =>
      dsimp only
      refine wrap (A.logic.bupd (post1 (envGetList env valIdxs))) (wpOpsW.nil ?_)
      rw [← B.entails_eq, ← B.bupd_eq]
      exact A.logic.bupd_mono (hret _)
    | tailCall sym argIdxs =>
      dsimp only
      refine A.logic.sepExistsT_elim fun spec => A.logic.pure_sepConj_elim_left fun hchk => ?_
      let argVals := envGetList env argIdxs
      let irSpec := v2IrSpecG A envCtx (A.symAddr cfg sym) spec
        (A.symSimdSig cfg sym).1 (A.symSimdSig cfg sym).2
      have hhas : callees.hasTailCall sym irSpec :=
        ⟨spec, argIdxs.length,
          A.symRetCount cfg sym (A.sigRetCount spec.sig - (A.symSimdSig cfg sym).2),
          (A.symSimdSig cfg sym).2, hchk, rfl⟩
      cases hallocas : fn.allocas with
      | nil =>
        let W := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
            (A.logic.bupd (post1 retVals))
        let P0 := A.logic.sepConj
          (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec) (spec.pre (abiValsOfVals argVals)))
          (A.logic.sepConj A.logic.emp W)
        have hre : A.logic.Entails
            (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
              (A.logic.sepConj (spec.pre (abiValsOfVals argVals)) (A.logic.sepConj A.logic.emp W))) P0 := by
          simp only [P0, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        refine A.logic.entails_trans hre (wrap P0 (wpOpsW.nil ?_))
        rw [hallocas]
        refine ⟨irSpec, A.logic.sepConj A.logic.emp W, hhas, ?_, fun retVals => ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.bupd_eq]
          refine A.logic.entails_trans
            (A.logic.sepConj_mono_right _ (A.logic.entails_trans (A.logic.sepConj_elim_right _ _)
              (A.logic.sepForallT_elim _ retVals))) ?_
          exact A.logic.entails_trans (by simpa [irSpec, v2IrSpecG] using A.logic.sepImp_mp_symm _ _)
            (A.logic.bupd_mono (hret retVals))
      | cons sz restAlloca =>
        let Allo := A.allocasUninit allocaBase (sz :: restAlloca) 0
        let W := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
            (A.logic.bupd (tailPost1 retVals))
        let P0 := A.logic.sepConj
          (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec) (spec.pre (abiValsOfVals argVals)))
          (A.logic.sepConj Allo W)
        have hre : A.logic.Entails
            (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
              (A.logic.sepConj (spec.pre (abiValsOfVals argVals)) (A.logic.sepConj Allo W))) P0 := by
          simp only [P0, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        refine A.logic.entails_trans hre (wrap P0 (wpOpsW.nil ?_))
        rw [hallocas]
        refine ⟨irSpec, W, hhas, ?_, fun retVals => ?_⟩
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.allocasUninit_eq]
          simp only [P0, Allo, irSpec, v2IrSpecG, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        · rw [← B.entails_eq, ← B.sepConj_eq, ← B.bupd_eq]
          refine A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.sepForallT_elim _ retVals)) ?_
          exact A.logic.entails_trans (by simpa [irSpec, v2IrSpecG] using A.logic.sepImp_mp_symm _ _)
            (A.logic.bupd_mono (htail retVals))
    | callNoRet sym argIdxs =>
      dsimp only
      refine A.logic.sepExistsT_elim fun spec => A.logic.sepExistsT_elim fun R0 =>
        A.logic.pure_sepConj_elim_left fun ⟨hchk, habs⟩ => ?_
      let argVals := envGetList env argIdxs
      let irSpec := v2IrSpecG A envCtx (A.symAddr cfg sym) spec
        (A.symSimdSig cfg sym).1 (A.symSimdSig cfg sym).2
      let P0 := A.logic.sepConj
        (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec) (spec.pre (abiValsOfVals argVals))) R0
      refine A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_assoc _ _ _).symm) ?_
      refine wrap P0 (wpOpsW.nil ?_)
      refine ⟨irSpec, R0,
        ⟨spec, argIdxs.length,
          A.symRetCount cfg sym (A.sigRetCount spec.sig - (A.symSimdSig cfg sym).2),
          (A.symSimdSig cfg sym).2, hchk, rfl⟩,
        ?_, fun retVals => ?_⟩
      · rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
      · rw [← B.entails_eq, ← B.pure_eq]; exact habs retVals
    | tailCallIndirect targetIdx argIdxs vargCount vretCount =>
      dsimp only
      refine A.logic.sepExistsT_elim fun spec =>
        A.logic.pure_sepConj_elim_left fun ⟨hchk, hvret, hvargs⟩ => ?_
      let target := (envGet env targetIdx).as64
      let argVals := envGetList env argIdxs
      let irSpec := v2IrSpecAddrG A envCtx target argIdxs.length (A.retCount cfg) spec
        false vargCount vretCount
      have hhas : callees.hasCallAddr target irSpec :=
        ⟨spec, false, argIdxs.length, A.retCount cfg, vargCount, vretCount, hchk, rfl⟩
      have hargLen : argVals.length = argIdxs.length := envGetList_lengthG env argIdxs
      cases hallocas : fn.allocas with
      | nil =>
        let Wk := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (A.logic.pure (retValsValid (A.retCount cfg) (A.vretCount cfg) retVals))
            (A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
              (A.logic.bupd (post1 retVals)))
        let P0 := A.logic.sepConj
          (A.logic.sepConj (A.logic.pure (argVals.length = argIdxs.length ∧
              callVArgsValid argIdxs.length vargCount argVals))
            (A.logic.sepConj (A.FnSpecAt envCtx target spec) (spec.pre (abiValsOfVals argVals))))
          (A.logic.sepConj A.logic.emp Wk)
        have hre : A.logic.Entails
            (A.logic.sepConj (A.FnSpecAt envCtx target spec)
              (A.logic.sepConj (spec.pre (abiValsOfVals argVals)) (A.logic.sepConj A.logic.emp Wk))) P0 :=
          A.logic.entails_trans (A.logic.entails_of_eq (by simp only [A.logic.sepConj_assoc]))
            (A.logic.sepConj_mono_left _
              (A.logic.pure_sepConj_intro_left ⟨hargLen, hvargs⟩ A.logic.entails_rfl))
        refine A.logic.entails_trans hre (wrap P0 (wpOpsW.nil ?_))
        rw [hallocas]
        have hretK : ∀ retVals : List Val,
            W.Entails (W.sepConj (irSpec.post argVals retVals) (A.logic.sepConj A.logic.emp Wk))
              (W.bupd (post2 retVals)) := by
          intro retVals
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.bupd_eq]
          cases hvalid : validRetsG A cfg retVals
          · exact hretBad retVals _ hallocas hvalid
          · have hvr := validRetsG_iff.mp hvalid
            have hcond : (validCallArgsBoolG argIdxs.length vargCount argVals &&
                validRetValsBoolG (A.retCount cfg) vretCount retVals) = true := by
              rw [Bool.and_eq_true, validCallArgsBoolG_iff, validRetValsBoolG_iff, hvret]
              exact ⟨⟨hargLen, hvargs⟩, hvr⟩
            have hpostEq : irSpec.post argVals retVals =
                spec.post (abiValsOfVals argVals) (abiValsOfVals retVals) := by
              simp only [irSpec, v2IrSpecAddrG, v2CallPostAddrG, hcond, ↓reduceIte]
            rw [hpostEq]
            refine A.logic.entails_trans ?_ (A.logic.bupd_mono (hret retVals))
            refine A.logic.entails_trans
              (A.logic.sepConj_mono_right _ (A.logic.entails_trans (A.logic.sepConj_elim_right _ _) ?_))
              (A.logic.sepImp_mp_symm _ _)
            refine A.logic.entails_trans (A.logic.sepForallT_elim _ retVals) ?_
            rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure _) _)]
            exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hvr))
              (A.logic.sepImp_mp _ _)
        cases vargCount <;> cases vretCount
        · refine ⟨irSpec, A.logic.sepConj A.logic.emp Wk, hhas, rfl, ?_, hretK⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, A.logic.sepConj A.logic.emp Wk, hhas, rfl, rfl, rfl, ?_, hretK⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, A.logic.sepConj A.logic.emp Wk, hhas, rfl, rfl, rfl, ?_, hretK⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
        · refine ⟨irSpec, A.logic.sepConj A.logic.emp Wk, hhas, rfl, rfl, rfl, ?_, hretK⟩
          rw [← B.entails_eq, ← B.sepConj_eq]; exact A.logic.entails_rfl
      | cons sz restAlloca =>
        let Allo := A.allocasUninit allocaBase (sz :: restAlloca) 0
        let Wk := A.logic.sepForallT fun retVals : List Val =>
          A.logic.sepImp (A.logic.pure (retValsValid (A.retCount cfg) (A.vretCount cfg) retVals))
            (A.logic.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
              (A.logic.bupd (tailPost1 retVals)))
        let P0 := A.logic.sepConj
          (A.logic.sepConj (A.logic.pure (argVals.length = argIdxs.length ∧
              callVArgsValid argIdxs.length vargCount argVals))
            (A.logic.sepConj (A.FnSpecAt envCtx target spec) (spec.pre (abiValsOfVals argVals))))
          (A.logic.sepConj Allo Wk)
        have hre : A.logic.Entails
            (A.logic.sepConj (A.FnSpecAt envCtx target spec)
              (A.logic.sepConj (spec.pre (abiValsOfVals argVals)) (A.logic.sepConj Allo Wk))) P0 :=
          A.logic.entails_trans (A.logic.entails_of_eq (by simp only [A.logic.sepConj_assoc]))
            (A.logic.sepConj_mono_left _
              (A.logic.pure_sepConj_intro_left ⟨hargLen, hvargs⟩ A.logic.entails_rfl))
        refine A.logic.entails_trans hre (wrap P0 (wpOpsW.nil ?_))
        rw [hallocas]
        have htailK : ∀ retVals : List Val,
            W.Entails (W.sepConj (irSpec.post argVals retVals) Wk)
              (W.bupd (tailPost2 retVals)) := by
          intro retVals
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.bupd_eq]
          cases hvalid : validRetsG A cfg retVals
          · exact htailBad retVals _ hvalid
          · have hvr := validRetsG_iff.mp hvalid
            have hcond : (validCallArgsBoolG argIdxs.length vargCount argVals &&
                validRetValsBoolG (A.retCount cfg) vretCount retVals) = true := by
              rw [Bool.and_eq_true, validCallArgsBoolG_iff, validRetValsBoolG_iff, hvret]
              exact ⟨⟨hargLen, hvargs⟩, hvr⟩
            have hpostEq : irSpec.post argVals retVals =
                spec.post (abiValsOfVals argVals) (abiValsOfVals retVals) := by
              simp only [irSpec, v2IrSpecAddrG, v2CallPostAddrG, hcond, ↓reduceIte]
            rw [hpostEq]
            refine A.logic.entails_trans ?_ (A.logic.bupd_mono (htail retVals))
            refine A.logic.entails_trans (A.logic.sepConj_mono_right _ ?_) (A.logic.sepImp_mp_symm _ _)
            refine A.logic.entails_trans (A.logic.sepForallT_elim _ retVals) ?_
            rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure _) _)]
            exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hvr))
              (A.logic.sepImp_mp _ _)
        cases vargCount <;> cases vretCount
        · refine ⟨irSpec, Wk, hhas, rfl, ?_, htailK⟩
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.allocasUninit_eq]
          simp only [P0, Allo, irSpec, v2IrSpecAddrG, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, htailK⟩
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.allocasUninit_eq]
          simp only [P0, Allo, irSpec, v2IrSpecAddrG, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, htailK⟩
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.allocasUninit_eq]
          simp only [P0, Allo, irSpec, v2IrSpecAddrG, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
        · refine ⟨irSpec, Wk, hhas, rfl, rfl, rfl, ?_, htailK⟩
          rw [← B.entails_eq, ← B.sepConj_eq, ← B.allocasUninit_eq]
          simp only [P0, Allo, irSpec, v2IrSpecAddrG, A.logic.sepConj_assoc]; exact A.logic.entails_rfl
    | switch scrut cases =>
      dsimp only
      let S := @wpSwitchG W.Prop_ A.logic R_blk env (envGet env scrut).as64 cases
      refine wrap S (wpSwitchG_soundW (onJump1 := R_blk) (onJump2 := K_ir)
        (fun b a P' hp => hjump b a P' hp) A.logic.entails_rfl)
    | unreachable =>
      dsimp only
      refine A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_emp (A.logic.pure False)).symm) ?_
      exact wrap (A.logic.sepConj (A.logic.pure False) A.logic.emp) (wpOpsW_pureL False.elim)
  exact reifyPredG_unwrap
    (Φ := fun P' => wpOpsW W callees allocaBase [] env P'
      (fun env' P'' => wpTermW W callees K_ir
        (fun rv Q => W.Entails Q (W.bupd (post2 rv))) t env' P'' fn.allocas allocaBase
        (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv)))))
    wpOpsW_conseqL wpOpsW_pureL wpOpsW_existsL (wpModalG_elim_closed hcl h hstep_r)

/-- Lift any V2 `wpBlockG` derivation directly into V1 `VDec.IR.IRReachesCoreW W`. -/
theorem wpBlockG_soundW {W : VDecWorld} {A : V2Arch W.Prop_} [B : V2WorldBridge W A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → W.Prop_} {bid : BlockId} {args : List Val} {P : W.Prop_}
    (h : A.logic.Entails P (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost)) :
    IRReachesCoreW W fn (v2CalleeEnvG A envCtx cfg) allocaBase
      (fun rv => if fn.allocas.isEmpty then
        (if validRetsG A cfg rv then post rv else A.logic.sepExistsT fun R : W.Prop_ => R)
        else post rv)
      (fun rv => if validRetsG A cfg rv then tailPost rv else A.logic.sepExistsT fun R : W.Prop_ => R)
      bid args P := by
  letI := A.logic
  let callees := v2CalleeEnvG A envCtx cfg
  let post2 : List Val → W.Prop_ := fun rv =>
    if fn.allocas.isEmpty then
      (if validRetsG A cfg rv then post rv else A.logic.sepExistsT fun R : W.Prop_ => R)
    else post rv
  let tailPost2 : List Val → W.Prop_ := fun rv =>
    if validRetsG A cfg rv then tailPost rv else A.logic.sepExistsT fun R : W.Prop_ => R
  let K_ir : BlockId → List Val → W.Prop_ → Prop :=
    fun b a Q => IRReachesCoreW W fn callees allocaBase post2 tailPost2 b a Q
  let R_blk : BlockId → List Val → W.Prop_ :=
    fun b a => reifyPredG (K_ir b a)
  have hret_ok : ∀ rv, A.logic.Entails (post rv) (post2 rv) := by
    intro rv; simp only [post2]
    cases fn.allocas.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact A.logic.entails_rfl
    · simp only [↓reduceIte]
      cases validRetsG A cfg rv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact A.logic.sepExistsT_intro (fun R : W.Prop_ => R) _
      · simp only [↓reduceIte]; exact A.logic.entails_rfl
  have htail_ok : ∀ rv, A.logic.Entails (tailPost rv) (tailPost2 rv) := by
    intro rv; simp only [tailPost2]
    cases validRetsG A cfg rv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact A.logic.sepExistsT_intro (fun R : W.Prop_ => R) _
    · simp only [↓reduceIte]; exact A.logic.entails_rfl
  have hret_bad : ∀ rv P', fn.allocas = [] → validRetsG A cfg rv = false →
      A.logic.Entails P' (A.logic.bupd (post2 rv)) := by
    intro rv P' hnil hv
    simp only [post2, hnil, List.isEmpty_nil, ↓reduceIte, hv, Bool.false_eq_true]
    exact A.logic.entails_trans (A.logic.sepExistsT_intro (fun R : W.Prop_ => R) P')
      (A.logic.bupd_intro _)
  have htail_bad : ∀ rv P', validRetsG A cfg rv = false →
      A.logic.Entails P' (A.logic.bupd (tailPost2 rv)) := by
    intro rv P' hv
    simp only [tailPost2, hv, Bool.false_eq_true, ↓reduceIte]
    exact A.logic.entails_trans (A.logic.sepExistsT_intro (fun R : W.Prop_ => R) P')
      (A.logic.bupd_intro _)
  have hconseq_ir : ∀ {b a B C}, A.logic.Entails B C → K_ir b a C → K_ir b a B :=
    fun hc hr => IRReachesCoreW.conseq (toW_entails hc) hr
  have hpure_ir : ∀ {b a} {φ : Prop} {Q0}, (φ → K_ir b a Q0) →
      K_ir b a (A.logic.sepConj (A.logic.pure φ) Q0) := by
    intro b a φ Q0 hp; rw [B.sepConj_eq, B.pure_eq]; exact IRReachesCoreW.pure_left hp
  have hex_ir : ∀ {b a} {f : W.Prop_ → W.Prop_}, (∀ x, K_ir b a (f x)) →
      K_ir b a (A.logic.sepExistsT f) := by
    intro b a f hx; rw [B.sepExists_eq]; exact IRReachesCoreW.exists_left hx
  have hcl : ∀ b a, @ClosedWPG W.Prop_ A.logic (R_blk b a) := fun b a =>
    reifyPredG_closedWP hconseq_ir
      (fun hr => by rw [B.bupd_eq]; exact IRReachesCoreW.bupd W.entails_refl hr)
      hpure_ir hex_ir
      (fun addr len R0 hu => by
        rw [B.sepConj_eq, B.ptsToUninit_eq]
        refine IRReachesCoreW.materialize_uninit addr len fun bs hbs => ?_
        have h := hu bs hbs
        rwa [B.sepConj_eq, B.ptsTo_eq] at h)
  have hstep : A.logic.Entails A.logic.emp
      (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
        A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost R_blk b a) (R_blk b a))) := by
    rw [← A.logic.pers_emp]
    refine A.logic.pers_mono ?_
    apply A.logic.sepForallT_intro; intro b
    apply A.logic.sepForallT_intro; intro a
    apply A.logic.sepImp_intro; rw [A.logic.emp_sepConj]
    unfold wpBlockStepG
    cases hb : fn.blocks[b]? with
    | none =>
      have hirFalse : K_ir b a (A.logic.sepConj (A.logic.pure False) A.logic.emp) :=
        hpure_ir False.elim
      refine A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_emp (A.logic.pure False)).symm) ?_
      refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hirFalse A.logic.entails_rfl) ?_
      exact A.logic.sepExistsT_intro
        (fun P' : W.Prop_ => A.logic.sepConj (A.logic.pure (K_ir b a P')) P')
        (A.logic.sepConj (A.logic.pure False) A.logic.emp)
    | some blk =>
      refine A.logic.entails_trans ?_
        (A.logic.sepExistsT_intro
          (fun P' : W.Prop_ => A.logic.sepConj (A.logic.pure (K_ir b a P')) P')
          (wpOpsG A envCtx cfg allocaBase blk.ops a.reverse (fun env' =>
            wpTermG A envCtx cfg R_blk post blk.term env' fn.allocas allocaBase tailPost)))
      refine A.logic.pure_sepConj_intro_left ?_ A.logic.entails_rfl
      refine IRReachesCoreW.step_block hb ?_ (fun _ _ _ hre => hre)
      unfold wpBlockW
      refine wpOpsW_flatten_nil ?_
      refine wpOpsG_soundW
        (K := fun env' P' => wpOpsW W callees allocaBase [] env' P'
          (fun env'' P'' => wpTermW W callees K_ir
            (fun rv Q => W.Entails Q (W.bupd (post2 rv)))
            blk.term env'' P'' fn.allocas allocaBase
            (fun rv Q => W.Entails Q (W.bupd (tailPost2 rv)))))
        wpOpsW_conseqL wpOpsW_bupdL wpOpsW_pureL wpOpsW_existsL
        (fun _ addr len R0 hu => wpOpsW_uninitL addr len R0 hu)
        (fun env' P' hp' => wpTermG_soundW K_ir
          (fun nb na P'' hp'' => reifyPredG_unwrap hconseq_ir hpure_ir hex_ir hp'')
          hret_ok htail_ok hret_bad htail_bad hp')
        A.logic.entails_rfl
  have h0 : A.logic.Entails (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost)
      (A.logic.sepImp (A.logic.pure (∀ b a, @ClosedWPG W.Prop_ A.logic (R_blk b a)))
        (A.logic.sepImp
          (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
            A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost R_blk b a) (R_blk b a)))
          (R_blk bid args))) := by
    unfold wpBlockG
    exact A.logic.sepForallT_elim _ R_blk
  have h1 : A.logic.Entails
      (A.logic.sepImp (A.logic.pure (∀ b a, @ClosedWPG W.Prop_ A.logic (R_blk b a)))
        (A.logic.sepImp
          (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
            A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost R_blk b a) (R_blk b a)))
          (R_blk bid args)))
      (A.logic.sepImp
        (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
          A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost R_blk b a) (R_blk b a)))
        (R_blk bid args)) := by
    rw [← A.logic.sepConj_emp (A.logic.sepImp (A.logic.pure _) _)]
    exact A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hcl))
      (A.logic.sepImp_mp _ _)
  have h2 : A.logic.Entails
      (A.logic.sepImp
        (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
          A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost R_blk b a) (R_blk b a)))
        (R_blk bid args))
      (R_blk bid args) := by
    rw [← A.logic.sepConj_emp (A.logic.sepImp _ (R_blk bid args))]
    exact A.logic.entails_trans (A.logic.sepConj_mono_right _ hstep) (A.logic.sepImp_mp _ _)
  have hent : A.logic.Entails P (R_blk bid args) :=
    A.logic.entails_trans h (A.logic.entails_trans h0 (A.logic.entails_trans h1 h2))
  exact reifyPredG_unwrap hconseq_ir hpure_ir hex_ir hent

/-! ## 4. Callee-Environment Monotonicity over `WPGeneric` -/

/-- Lift `wpOpStepW` along an inclusion of callee environments with identical `symAddr`. -/
theorem wpOpStepW_mono_callees {W : VDecWorld} {c1 c2 : CalleeEnvW W}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ tgt s, c1.hasCallAddr tgt s → c2.hasCallAddr tgt s)
    {ab : AllocaId → BitVec 64} {op : Op} {env : List Val} {P : W.Prop_}
    {k : List Val → W.Prop_ → Prop}
    (h : wpOpStepW W c1 ab op env P k) :
    wpOpStepW W c2 ab op env P k := by
  cases op with
  | pure _ _ => simpa [wpOpStepW, hsym] using h
  | undef64 | load _ _ _ _ | loadPair64 _ | loadD _ | loadQ _ | loadPairQ _ | loadVecN _ _ _
  | store _ _ _ | storePair64 _ _ _ | storeD _ _ | storeQ _ _ | storePairQ _ _ _ | storeVecN _ _ _
  | loadAtomic _ _ _ | storeAtomic _ _ _ | atomicRmw _ _ _ _ _ | cas _ _ _ _ _ | stxr _ _ _ =>
    exact h
  | call sym argIdxs retCount vretCount =>
    cases vretCount with
    | zero =>
      rcases h with ⟨spec, R, hc, hpre, hpost⟩
      exact ⟨spec, R, hcall sym spec hc, hpre, hpost⟩
    | succ vrc' =>
      rcases h with ⟨spec, R, hc, hpre, hpost⟩
      exact ⟨spec, R, hcall sym spec hc, hpre, hpost⟩
  | callIndirect targetIdx argIdxs retCount isSret vac vrc =>
    cases vac <;> cases vrc
    · rcases h with ⟨spec, R, hc, hsret, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩

/-- Lift `wpOpsW` along an inclusion of callee environments with identical `symAddr`. -/
theorem wpOpsW_mono_callees {W : VDecWorld} {c1 c2 : CalleeEnvW W}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ tgt s, c1.hasCallAddr tgt s → c2.hasCallAddr tgt s)
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : W.Prop_}
    {k : List Val → W.Prop_ → Prop}
    (h : wpOpsW W c1 ab ops env P k) :
    wpOpsW W c2 ab ops env P k := by
  induction h with
  | nil hk => exact .nil hk
  | step hs _ ih => exact .step (wpOpStepW_mono_callees hsym hcall haddr hs) ih
  | conseq hc _ ih => exact .conseq hc ih
  | bupd _ ih => exact .bupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih

/-- Lift `wpTermW` along an inclusion of callee environments. -/
theorem wpTermW_mono_callees {W : VDecWorld} {c1 c2 : CalleeEnvW W}
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ tgt s, c1.hasCallAddr tgt s → c2.hasCallAddr tgt s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {onJump : BlockId → List Val → W.Prop_ → Prop}
    {onRet onTailRet : List Val → W.Prop_ → Prop}
    {t : Term} {env : List Val} {P : W.Prop_} {allocas : List Nat}
    {ab : AllocaId → BitVec 64}
    (h : wpTermW W c1 onJump onRet t env P allocas ab onTailRet) :
    wpTermW W c2 onJump onRet t env P allocas ab onTailRet := by
  cases t with
  | jump _ _ | condBr _ _ _ _ _ | ret _ | switch _ _ | unreachable => exact h
  | tailCall sym argIdxs =>
    cases allocas with
    | nil =>
      rcases h with ⟨spec, R, hc, hpre, hpost⟩
      exact ⟨spec, R, htail sym spec hc, hpre, hpost⟩
    | cons _ _ =>
      rcases h with ⟨spec, R, hc, hpre, hpost⟩
      exact ⟨spec, R, htail sym spec hc, hpre, hpost⟩
  | callNoRet sym argIdxs =>
    rcases h with ⟨spec, R, hc, hpre, hpost⟩
    exact ⟨spec, R, hcall sym spec hc, hpre, hpost⟩
  | tailCallIndirect targetIdx argIdxs vac vrc =>
    cases vac <;> cases vrc <;> cases allocas
    · rcases h with ⟨spec, R, hc, hsret, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩
    · rcases h with ⟨spec, R, hc, hsret, hva, hvr, hpre, hpost⟩
      exact ⟨spec, R, haddr _ spec hc, hsret, hva, hvr, hpre, hpost⟩

/-- Lift `IRReachesCoreW` along an inclusion of callee environments with identical `symAddr`. -/
theorem irReachesCoreW_mono_callees {W : VDecWorld} {fn : IRFn} {c1 c2 : CalleeEnvW W}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ tgt s, c1.hasCallAddr tgt s → c2.hasCallAddr tgt s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P : W.Prop_}
    (h : IRReachesCoreW W fn c1 ab post tailPost bid args P) :
    IRReachesCoreW W fn c2 ab post tailPost bid args P := by
  induction h with
  | conseq hc _ ih => exact .conseq hc ih
  | bupd hb _ ih => exact .bupd hb ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hb hblk _ ih =>
    refine .step_block hb ?_ ih
    unfold wpBlockW at hblk ⊢
    exact wpOpsW_mono_callees hsym hcall haddr
      (wpOpsW_mono_k hblk (fun _ _ ht => wpTermW_mono_callees hcall haddr htail ht))

end VDec.V2
