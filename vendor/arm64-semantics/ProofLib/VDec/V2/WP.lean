/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import ProofLib.IPM.Core
public import ProofLib.VDec.IR.WP

/-!
# Unified Architecture-Parametric IPM-Native Weakest Precondition over `LowIR` (`ProofLib.VDec.V2.WP`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - `wpModalG Q` is an impredicative continuation modality over any `IpmLogic Prop_` closed under
    BOTH `|==>` (`ElimBupd`) and `ptsToUninit` materialization (`ElimUninit`), so every IPM tactic
    (`iMod`, `iMaterialize`, `iIntros`, `iFrame`, `iFocus`, ...) works natively inside VDec V2 goals.
  - `V2Arch Prop_` packages an architecture's `IpmLogic`, memory predicates, calling-convention
    signature (`CallSig`, `CallCfg`), persistent function-spec atom (`FnSpecAt`), and entry/alloca
    predicates (independent of `VDecWorld`, bridged separately via `V2WorldBridge`).
  - `wpOpG`, `wpOpsG`, `wpSwitchG`, `wpTermG`, `wpBlockG`, and `FnV2OkG` (plus all monotonicity,
    framing, stepping, and loop-induction theorems) are defined and proved once over any `A : V2Arch`.
  - `arm64V2Arch` instantiates `V2Arch` for AArch64 (`AtomSep.SepProp`), exporting zero-cost
    backwards-compatible abbreviations (`wpOp`, `wpOps`, `wpSwitch`, `wpTerm`, `wpBlock`, `FnV2Ok`).
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Process AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.IR

/-! ## 1. Value Conversion (`Val ↔ AbiVal`) -/

/-- Project a `LowIR.Val` to an ABI-level `AbiVal`. -/
@[expose, reducible] def abiValOfVal : Val → AbiVal
  | .i32 v   => .gpr (v.zeroExtend 64)
  | .i64 v   => .gpr v
  | .v128 v  => .simd v
  | .flags _ => .gpr 0#64

/-- Embed an `AbiVal` into `LowIR.Val`. -/
@[expose, reducible] def valOfAbiVal : AbiVal → Val
  | .gpr v  => .i64 v
  | .simd v => .v128 v

/-- Map `List Val` to `List AbiVal`. -/
@[expose, reducible] def abiValsOfVals (vs : List Val) : List AbiVal :=
  vs.map abiValOfVal

@[simp] theorem abiValsOfVals_nil : abiValsOfVals [] = [] := rfl
@[simp] theorem abiValsOfVals_cons (v : Val) (vs : List Val) :
    abiValsOfVals (v :: vs) = abiValOfVal v :: abiValsOfVals vs := rfl
@[simp] theorem abiValsOfVals_length (vs : List Val) :
    (abiValsOfVals vs).length = vs.length := List.length_map ..

/-! ## 2. Modal Closure (`ClosedWPG` & `wpModalG`) over Any `IpmLogic` -/

/-- A proposition `R` in any `IpmLogic Prop_` is WP-closed if it absorbs `bupd` and `ptsToUninit`
    materialization. -/
@[expose] def ClosedWPG {Prop_ : Type} [L : IpmLogic Prop_] (R : Prop_) : Prop :=
  L.Entails (L.bupd R) R ∧
  (∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
    (∀ bs : List (BitVec 8), bs.length = len →
      L.Entails (L.sepConj (L.ptsTo addr .full bs) P) R) →
    L.Entails (L.sepConj (L.ptsToUninit addr len) P) R)

/-- Impredicative weakest-precondition modality over any `IpmLogic Prop_`, supporting both
    `ElimBupd` and `ElimUninit` without exposing execution primitives. -/
@[expose] def wpModalG {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) : Prop_ :=
  L.sepForallT fun R : Prop_ =>
    L.sepImp (L.pure (ClosedWPG R)) (L.sepImp (L.sepImp Q R) R)

private theorem pure_wand_elimG {Prop_ : Type} [L : IpmLogic Prop_] {φ : Prop} {P : Prop_}
    (h : φ) : L.Entails (L.sepImp (L.pure φ) P) P := by
  rw [← L.sepConj_emp (L.sepImp (L.pure φ) P)]
  exact L.entails_trans (L.sepConj_mono_right _ (L.pure_intro h)) (L.sepImp_mp _ _)

private theorem wpModalG_elim {Prop_ : Type} [L : IpmLogic Prop_] {Q R : Prop_}
    (hcl : ClosedWPG R) :
    L.Entails (L.sepConj (wpModalG Q) (L.sepImp Q R)) R := by
  unfold wpModalG
  refine L.entails_trans (L.sepConj_mono_left _ (L.entails_trans (L.sepForallT_elim _ R)
    (pure_wand_elimG hcl))) ?_
  exact L.sepImp_mp _ _

theorem wpModalG_intro {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    L.Entails Q (wpModalG Q) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro R
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun _ => ?_
  apply L.sepImp_intro
  exact L.sepImp_mp_symm Q R

theorem wpModalG_mono {Prop_ : Type} [L : IpmLogic Prop_] {Q1 Q2 : Prop_}
    (h : L.Entails Q1 Q2) : L.Entails (wpModalG Q1) (wpModalG Q2) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro R
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  exact L.entails_trans (L.sepConj_mono_right _ (L.sepImp_mono h L.entails_rfl)) (wpModalG_elim hcl)

theorem wpModalG_frame {Prop_ : Type} [L : IpmLogic Prop_] (Q R : Prop_) :
    L.Entails (L.sepConj (wpModalG Q) R) (wpModalG (L.sepConj Q R)) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro S
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  have hstep : L.Entails (L.sepConj R (L.sepImp (L.sepConj Q R) S)) (L.sepImp Q S) := by
    apply L.sepImp_intro
    rw [L.sepConj_assoc, L.sepConj_comm (L.sepImp (L.sepConj Q R) S) Q,
        ← L.sepConj_assoc, L.sepConj_comm R Q]
    exact L.sepImp_mp_symm _ _
  rw [L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono_right _ hstep) (wpModalG_elim hcl)

theorem wpModalG_bind {Prop_ : Type} [L : IpmLogic Prop_] (Q1 Q2 : Prop_) :
    L.Entails (L.sepConj (wpModalG Q1) (L.sepImp Q1 (wpModalG Q2))) (wpModalG Q2) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro R
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  have hstep1 : L.Entails (L.sepConj (L.sepImp Q1 (wpModalG Q2)) (L.sepImp Q2 R)) (L.sepImp Q1 R) := by
    apply L.sepImp_intro
    rw [L.sepConj_assoc, L.sepConj_comm (L.sepImp Q2 R) Q1, ← L.sepConj_assoc]
    exact L.entails_trans (L.sepConj_mono_left _ (L.sepImp_mp _ _)) (wpModalG_elim hcl)
  rw [L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono_right _ hstep1) (wpModalG_elim hcl)

theorem wpModalG_idem {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    L.Entails (wpModalG (wpModalG Q)) (wpModalG Q) := by
  have hid : L.Entails L.emp (L.sepImp (wpModalG Q) (wpModalG Q)) :=
    L.sepImp_intro (by rw [L.emp_sepConj]; exact L.entails_rfl)
  have h1 : L.Entails (wpModalG (wpModalG Q))
      (L.sepConj (wpModalG (wpModalG Q)) (L.sepImp (wpModalG Q) (wpModalG Q))) :=
    L.entails_trans (L.entails_of_eq (L.sepConj_emp _).symm) (L.sepConj_mono_right _ hid)
  exact L.entails_trans h1 (wpModalG_bind (wpModalG Q) Q)

theorem wpModalG_bupd {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    L.Entails (L.bupd (wpModalG Q)) (wpModalG Q) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro R
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  exact L.entails_trans (L.bupd_frame_r _ _) (L.entails_trans (L.bupd_mono (wpModalG_elim hcl)) hcl.1)

theorem wpModalG_uninit {Prop_ : Type} [L : IpmLogic Prop_] {Q : Prop_}
    (addr : BitVec 64) (len : Nat) (P : Prop_)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      L.Entails (L.sepConj (L.ptsTo addr .full bs) P) (wpModalG Q)) :
    L.Entails (L.sepConj (L.ptsToUninit addr len) P) (wpModalG Q) := by
  unfold wpModalG
  apply L.sepForallT_intro; intro R
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  rw [L.sepConj_assoc]
  refine hcl.2 addr len (L.sepConj P (L.sepImp Q R)) fun bs hbs => ?_
  rw [← L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono_left _ (h bs hbs)) (wpModalG_elim hcl)

instance instElimBupdWpModalG {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    ElimBupd (wpModalG Q) where
  elim_bupd := wpModalG_bupd Q

instance instElimUninitWpModalG {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    ElimUninit (wpModalG Q) where
  elim_uninit _ _ _ h := wpModalG_uninit _ _ _ h

/-- AArch64 `AtomSep.SepProp` specialization of `ClosedWPG`. -/
abbrev ClosedWP (R : SepProp) : Prop := ClosedWPG R

/-- AArch64 `AtomSep.SepProp` specialization of `wpModalG`. -/
abbrev wpModal (Q : SepProp) : SepProp := wpModalG Q

theorem wpModal_intro (Q : SepProp) : Q ⊢ wpModal Q := wpModalG_intro (L := instIpmLogicAtomSep) Q
theorem wpModal_mono {Q1 Q2 : SepProp} (h : Q1 ⊢ Q2) : wpModal Q1 ⊢ wpModal Q2 :=
  wpModalG_mono (L := instIpmLogicAtomSep) h
theorem wpModal_frame (Q R : SepProp) : (wpModal Q ∗ R) ⊢ wpModal (Q ∗ R) :=
  wpModalG_frame (L := instIpmLogicAtomSep) Q R
theorem wpModal_bind (Q1 Q2 : SepProp) : (wpModal Q1 ∗ (Q1 -∗ wpModal Q2)) ⊢ wpModal Q2 :=
  wpModalG_bind (L := instIpmLogicAtomSep) Q1 Q2
theorem wpModal_idem (Q : SepProp) : wpModal (wpModal Q) ⊢ wpModal Q :=
  wpModalG_idem (L := instIpmLogicAtomSep) Q
theorem wpModal_bupd (Q : SepProp) : (|==> wpModal Q) ⊢ wpModal Q :=
  wpModalG_bupd (L := instIpmLogicAtomSep) Q
theorem wpModal_uninit {Q : SepProp} (addr : BitVec 64) (len : Nat) (P : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ wpModal Q) :
    (ptsToUninit addr len ∗ P) ⊢ wpModal Q :=
  wpModalG_uninit (L := instIpmLogicAtomSep) addr len P h

/-! ## 3. Architecture Interface (`V2Arch`) -/

/-- Architecture interface for unified VDec V2 weakest preconditions and IPM tactics.
    Any ISA providing a `VDecWorld`, a compatible `IpmLogic`, a calling-convention signature,
    and a persistent `FnSpecAt` predicate shares 100% of `wpOpG`/`wpOpsG`/`wpTermG`/`wpBlockG`,
    their soundness bridge into `VDec.IR.IRReachesCoreW`, and all VDec V2 IPM tactics. -/
structure V2Arch (Prop_ : Type) where
  logic            : IpmLogic Prop_
  EnvCtx           : Type
  CallSig          : Type
  CallCfg          : Type
  FnSpecAt         : EnvCtx → BitVec 64 → GenericCallSpec CallSig Prop_ → Prop_
  symAddr          : CallCfg → SymId → BitVec 64
  retCount         : CallCfg → Nat
  vretCount        : CallCfg → Nat := fun _ => 0
  sigRetCount      : CallSig → Nat
  symRetCount      : CallCfg → SymId → Nat → Nat
  symSimdSig       : CallCfg → SymId → Nat × Nat := fun _ _ => (0, 0)
  checkCall        : CallCfg → Option SymId → Nat → Nat → CallSig → Bool → Nat → Nat → Bool
  checkTailCall    : CallCfg → SymId → Nat → Nat → CallSig → Nat → Nat → Bool :=
    fun cfg sym nIrArgs retCount sig nSimdArgs nSimdRets =>
      checkCall cfg (some sym) nIrArgs retCount sig false nSimdArgs nSimdRets
  checkCall_to_tail : ∀ cfg sym nIrArgs retCount sig nSimdArgs nSimdRets,
      checkCall cfg (some sym) nIrArgs retCount sig false nSimdArgs nSimdRets = true →
      checkTailCall cfg sym nIrArgs retCount sig nSimdArgs nSimdRets = true := by
    exact fun _ _ _ _ _ _ _ h => h
  argsMatchSig     : CallSig → List Val → Prop
  allocaBaseOk     : List Nat → (AllocaId → BitVec 64) → Prop
  allocasUninit    : (AllocaId → BitVec 64) → List Nat → Nat → Prop_
  exclFuel         : Nat → Prop_
  ptsTo_to_uninit  : ∀ (addr : BitVec 64) (bs : List (BitVec 8)),
    logic.Entails (logic.ptsTo addr .full bs) (logic.bupd (logic.ptsToUninit addr bs.length))

/-- Check that the trailing `vargCount` values of an indirect call's argument list are `.v128`.
    Reduces definitionally to `True` when `vargCount = 0`. -/
@[expose, reducible] def callVArgsValid (nIrArgs vargCount : Nat) (argVals : List Val) : Prop :=
  match vargCount with
  | 0 => True
  | _ + 1 => ∀ v ∈ argVals.drop (nIrArgs - vargCount), ∃ q : BitVec 128, v = .v128 q

/-- Check whether `cfg.symSig? sym` agrees with `(nGprArgs, retCount)`. -/
@[expose, reducible] def symSigMatches (symSig? : SymId → Option (Nat × Nat))
    (sym : SymId) (nGprArgs retCount : Nat) : Bool :=
  match symSig? sym with
  | some (ac, rc) => ac == nGprArgs && rc == retCount
  | none => true

/-! ## 4. Generic Weakest Preconditions over `V2Arch` -/

/-- Unwrapped single-operation `LowIR` weakest precondition body inside `wpModalG`. -/
@[expose, reducible] def wpOpBodyG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → Prop_) : Prop_ :=
  let L := A.logic
  match op with
  | .pure pOp args =>
      K (evalPureOp (A.symAddr cfg) allocaBase pOp (envGetList env args) :: env)
  | .undef64 =>
      L.sepForallT fun v : BitVec 64 => K (.i64 v :: env)
  | .load w signed out64 addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs : List (BitVec 8) =>
        L.sepConj (L.pure (bs.length = w.bytes))
          (L.sepConj (L.ptsTo addr dq bs)
            (L.sepImp (L.ptsTo addr dq bs) (K (decodeLoadVal w signed out64 bs :: env))))
  | .loadPair64 addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs1 : List (BitVec 8) =>
        L.sepExistsT fun bs2 : List (BitVec 8) =>
          L.sepConj (L.pure (bs1.length = 8 ∧ bs2.length = 8))
            (L.sepConj (L.ptsTo addr dq bs1)
              (L.sepConj (L.ptsTo (addr + 8#64) dq bs2)
                (L.sepImp (L.sepConj (L.ptsTo addr dq bs1) (L.ptsTo (addr + 8#64) dq bs2))
                  (K (.i64 (Arm64.word64OfBytesLE bs2 0) ::
                      .i64 (Arm64.word64OfBytesLE bs1 0) :: env)))))
  | .loadD addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs : List (BitVec 8) =>
        L.sepConj (L.pure (bs.length = 8))
          (L.sepConj (L.ptsTo addr dq bs)
            (L.sepImp (L.ptsTo addr dq bs)
              (K (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env))))
  | .loadQ addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs : List (BitVec 8) =>
        L.sepConj (L.pure (bs.length = 16))
          (L.sepConj (L.ptsTo addr dq bs)
            (L.sepImp (L.ptsTo addr dq bs)
              (K (.v128 (Arm64.word128OfBytesLE bs 0) :: env))))
  | .loadPairQ addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs1 : List (BitVec 8) =>
        L.sepExistsT fun bs2 : List (BitVec 8) =>
          L.sepConj (L.pure (bs1.length = 16 ∧ bs2.length = 16))
            (L.sepConj (L.ptsTo addr dq bs1)
              (L.sepConj (L.ptsTo (addr + 16#64) dq bs2)
                (L.sepImp (L.sepConj (L.ptsTo addr dq bs1) (L.ptsTo (addr + 16#64) dq bs2))
                  (K (.v128 (Arm64.word128OfBytesLE bs2 0) ::
                      .v128 (Arm64.word128OfBytesLE bs1 0) :: env)))))
  | .loadVecN q n addrIdx =>
      let addr := (envGet env addrIdx).as64
      let total := n * (if q then 16 else 8)
      L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs : List (BitVec 8) =>
        L.sepConj (L.pure (bs.length = total))
          (L.sepConj (L.ptsTo addr dq bs)
            (L.sepImp (L.ptsTo addr dq bs) (K ((decodeVecN q n bs).reverse ++ env))))
  | .store w addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      L.sepConj
        (L.sepOr (L.ptsToUninit addr w.bytes)
          (L.sepExistsT fun oldBs : List (BitVec 8) =>
            L.sepConj (L.pure (oldBs.length = w.bytes)) (L.ptsTo addr .full oldBs)))
        (L.sepImp (L.ptsTo addr .full bsNew) (K env))
  | .storePair64 addrIdx val1Idx val2Idx =>
      let addr := (envGet env addrIdx).as64
      let bs1 := leBytes64 (envGet env val1Idx).as64
      let bs2 := leBytes64 (envGet env val2Idx).as64
      L.sepConj (L.bupd (L.ptsToUninit addr 16))
        (L.sepImp (L.sepConj (L.ptsTo addr .full bs1) (L.ptsTo (addr + 8#64) .full bs2)) (K env))
  | .storeD addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let bsNew := leBytes64 ((envGet env valIdx).as128.truncate 64)
      L.sepConj
        (L.sepOr (L.ptsToUninit addr 8)
          (L.sepExistsT fun oldBs : List (BitVec 8) =>
            L.sepConj (L.pure (oldBs.length = 8)) (L.ptsTo addr .full oldBs)))
        (L.sepImp (L.ptsTo addr .full bsNew) (K env))
  | .storeQ addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let bsNew := leBytes128 (envGet env valIdx).as128
      L.sepConj
        (L.sepOr (L.ptsToUninit addr 16)
          (L.sepExistsT fun oldBs : List (BitVec 8) =>
            L.sepConj (L.pure (oldBs.length = 16)) (L.ptsTo addr .full oldBs)))
        (L.sepImp (L.ptsTo addr .full bsNew) (K env))
  | .storePairQ addrIdx val1Idx val2Idx =>
      let addr := (envGet env addrIdx).as64
      let bs1 := leBytes128 (envGet env val1Idx).as128
      let bs2 := leBytes128 (envGet env val2Idx).as128
      L.sepConj (L.bupd (L.ptsToUninit addr 32))
        (L.sepImp (L.sepConj (L.ptsTo addr .full bs1) (L.ptsTo (addr + 16#64) .full bs2)) (K env))
  | .storeVecN q addrIdx valIdxs =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeVecN q (envGetList env valIdxs)
      let total := valIdxs.length * (if q then 16 else 8)
      L.sepConj
        (L.sepOr (L.ptsToUninit addr total)
          (L.sepExistsT fun oldBs : List (BitVec 8) =>
            L.sepConj (L.pure (oldBs.length = total)) (L.ptsTo addr .full oldBs)))
        (L.sepImp (L.ptsTo addr .full bsNew) (K env))
  | .loadAtomic w out64 addrIdx =>
      let addr := (envGet env addrIdx).as64
      L.sepConj (L.pure (w.isAligned addr = true))
        (L.sepExistsT fun dq : Dfrac => L.sepExistsT fun bs : List (BitVec 8) =>
          L.sepConj (L.pure (bs.length = w.bytes))
            (L.sepConj (L.ptsTo addr dq bs)
              (L.sepImp (L.ptsTo addr dq bs) (K (decodeLoadVal w false out64 bs :: env)))))
  | .storeAtomic w addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      L.sepConj (L.pure (w.isAligned addr = true))
        (L.sepConj (L.bupd (L.ptsToUninit addr w.bytes))
          (L.sepImp (L.ptsTo addr .full bsNew) (K env)))
  | .atomicRmw aop w out64 addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let argVal := envGet env valIdx
      L.sepConj (L.pure (w.isAligned addr = true))
        (L.sepExistsT fun oldBs : List (BitVec 8) =>
          L.sepConj (L.pure (oldBs.length = w.bytes))
            (L.sepConj (L.ptsTo addr .full oldBs)
              (L.sepImp (L.ptsTo addr .full (encodeAtomicRmwBytes aop w oldBs argVal))
                (K (decodeLoadVal w false out64 oldBs :: env)))))
  | .cas w out64 addrIdx cmpIdx newValIdx =>
      let addr := (envGet env addrIdx).as64
      let cmpVal := envGet env cmpIdx
      let newVal := envGet env newValIdx
      L.sepConj (L.pure (w.isAligned addr = true))
        (L.sepExistsT fun oldBs : List (BitVec 8) =>
          L.sepConj (L.pure (oldBs.length = w.bytes))
            (L.sepConj (L.ptsTo addr .full oldBs)
              (L.sepImp (L.ptsTo addr .full (encodeCasBytes w oldBs cmpVal newVal))
                (K (decodeLoadVal w false out64 oldBs :: env)))))
  | .stxr w addrIdx valIdx =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      L.sepConj (L.pure (w.isAligned addr = true))
        (L.sepExistsT fun fuel : Nat => L.sepExistsT fun oldBs : List (BitVec 8) =>
          L.sepConj (L.pure (oldBs.length = w.bytes))
            (L.sepConj (L.ptsTo addr .full oldBs)
              (L.sepConj (A.exclFuel fuel)
                (L.sepAnd
                  (L.sepImp (L.sepConj (L.ptsTo addr .full bsNew) (A.exclFuel fuel))
                    (K (.i32 0#32 :: env)))
                  (L.sepImp (L.pure (0 < fuel))
                    (L.sepImp (L.sepConj (L.ptsTo addr .full oldBs) (A.exclFuel (fuel - 1)))
                      (K (.i32 1#32 :: env))))))))
  | .call sym argIdxs retCount vretCount =>
      let argVals := envGetList env argIdxs
      L.sepExistsT fun spec : GenericCallSpec A.CallSig Prop_ =>
        L.sepConj (L.pure (A.checkCall cfg (some sym) argIdxs.length retCount spec.sig false
            (A.symSimdSig cfg sym).1 vretCount = true))
          (L.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
            (L.sepConj (spec.pre (abiValsOfVals argVals))
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (L.pure (retValsValid retCount vretCount retVals))
                  (L.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                    (K (retVals.reverse ++ env))))))
  | .callIndirect targetIdx argIdxs retCount isSret vargCount vretCount =>
      let target := (envGet env targetIdx).as64
      let argVals := envGetList env argIdxs
      L.sepExistsT fun spec : GenericCallSpec A.CallSig Prop_ =>
        L.sepConj (L.pure (A.checkCall cfg none argIdxs.length retCount spec.sig isSret
            vargCount vretCount = true ∧
            callVArgsValid argIdxs.length vargCount argVals))
          (L.sepConj (A.FnSpecAt envCtx target spec)
            (L.sepConj (spec.pre (abiValsOfVals argVals))
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (L.pure (retValsValid retCount vretCount retVals))
                  (L.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                    (K (retVals.reverse ++ env))))))

/-- Single-operation `LowIR` weakest precondition returning `Prop_` directly. -/
@[expose] def wpOpG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → Prop_) : Prop_ :=
  @wpModalG Prop_ A.logic (wpOpBodyG A envCtx cfg allocaBase op env K)

instance instElimBupdWpOpG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → Prop_) :
    @ElimBupd Prop_ A.logic (wpOpG A envCtx cfg allocaBase op env K) := by
  letI := A.logic; unfold wpOpG; infer_instance

instance instElimUninitWpOpG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → Prop_) :
    @ElimUninit Prop_ A.logic (wpOpG A envCtx cfg allocaBase op env K) := by
  letI := A.logic; unfold wpOpG; infer_instance

/-- Weakest precondition for a sequence of operations `ops` over any `A : V2Arch`. -/
@[expose] def wpOpsG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) :
    List Op → List Val → (List Val → Prop_) → Prop_
  | [], env, K => @wpModalG Prop_ A.logic (K env)
  | op :: rest, env, K =>
      wpOpG A envCtx cfg allocaBase op env (fun env' => wpOpsG A envCtx cfg allocaBase rest env' K)

instance instElimBupdWpOpsG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (K : List Val → Prop_) :
    @ElimBupd Prop_ A.logic (wpOpsG A envCtx cfg allocaBase ops env K) := by
  letI := A.logic
  cases ops with
  | nil => unfold wpOpsG; infer_instance
  | cons _ _ => unfold wpOpsG; infer_instance

instance instElimUninitWpOpsG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (allocaBase : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (K : List Val → Prop_) :
    @ElimUninit Prop_ A.logic (wpOpsG A envCtx cfg allocaBase ops env K) := by
  letI := A.logic
  cases ops with
  | nil => unfold wpOpsG; infer_instance
  | cons _ _ => unfold wpOpsG; infer_instance

/-- Weakest precondition for `Term.switch` over any `IpmLogic Prop_`. -/
@[expose] def wpSwitchG {Prop_ : Type} [L : IpmLogic Prop_]
    (onJump : BlockId → List Val → Prop_)
    (env : List Val) (v : BitVec 64) : List (BitVec 64 × BlockId × List Nat) → Prop_
  | [] => L.pure False
  | (k, tgt, args) :: rest =>
      L.sepAnd
        (L.sepImp (L.pure (v = k)) (onJump tgt (envGetList env args)))
        (L.sepImp (L.pure (v ≠ k)) (wpSwitchG onJump env v rest))

/-- Unwrapped terminator weakest precondition body inside `wpModalG`. -/
@[expose, reducible] def wpTermBodyG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onJump : BlockId → List Val → Prop_)
    (onRet : List Val → Prop_)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → Prop_ := onRet) : Prop_ :=
  let L := A.logic
  match t with
  | .jump target argIdxs =>
      onJump target (envGetList env argIdxs)
  | .condBr c tTarget tArgs fTarget fArgs =>
      L.sepAnd
        (L.sepImp (L.pure (evalCond env c = true)) (onJump tTarget (envGetList env tArgs)))
        (L.sepImp (L.pure (evalCond env c = false)) (onJump fTarget (envGetList env fArgs)))
  | .ret valIdxs =>
      L.bupd (onRet (envGetList env valIdxs))
  | .tailCall sym argIdxs =>
      let argVals := envGetList env argIdxs
      let (vargCount, vretCount) := A.symSimdSig cfg sym
      L.sepExistsT fun spec : GenericCallSpec A.CallSig Prop_ =>
        L.sepConj (L.pure (A.checkTailCall cfg sym argIdxs.length
            (A.symRetCount cfg sym (A.sigRetCount spec.sig - vretCount)) spec.sig
            vargCount vretCount = true))
          (L.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
            (L.sepConj (spec.pre (abiValsOfVals argVals))
              (L.sepConj (match allocas with
                | [] => L.emp
                | _ :: _ => A.allocasUninit allocaBase allocas 0)
                (L.sepForallT fun retVals : List Val =>
                  L.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                    (L.bupd (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))))))
  | .callNoRet sym argIdxs =>
      let argVals := envGetList env argIdxs
      let (vargCount, vretCount) := A.symSimdSig cfg sym
      L.sepExistsT fun spec : GenericCallSpec A.CallSig Prop_ =>
        L.sepExistsT fun R : Prop_ =>
          L.sepConj (L.pure (A.checkCall cfg (some sym) argIdxs.length
              (A.symRetCount cfg sym (A.sigRetCount spec.sig - vretCount)) spec.sig
              false vargCount vretCount = true ∧
            (∀ retVals : List Val,
              L.Entails (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)) (L.pure False))))
            (L.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
              (L.sepConj (spec.pre (abiValsOfVals argVals)) R))
  | .tailCallIndirect targetIdx argIdxs vargCount vretCount =>
      let target := (envGet env targetIdx).as64
      let argVals := envGetList env argIdxs
      L.sepExistsT fun spec : GenericCallSpec A.CallSig Prop_ =>
        L.sepConj (L.pure (A.checkCall cfg none argIdxs.length (A.retCount cfg) spec.sig false
            vargCount vretCount = true ∧
            vretCount = A.vretCount cfg ∧
            callVArgsValid argIdxs.length vargCount argVals))
          (L.sepConj (A.FnSpecAt envCtx target spec)
            (L.sepConj (spec.pre (abiValsOfVals argVals))
              (L.sepConj (match allocas with
                | [] => L.emp
                | _ :: _ => A.allocasUninit allocaBase allocas 0)
                (L.sepForallT fun retVals : List Val =>
                  L.sepImp (L.pure (retValsValid (A.retCount cfg) (A.vretCount cfg) retVals))
                    (L.sepImp (spec.post (abiValsOfVals argVals) (abiValsOfVals retVals))
                      (L.bupd (match allocas with
                        | [] => onRet retVals
                        | _ :: _ => onTailRet retVals)))))))
  | .switch scrut cases =>
      @wpSwitchG Prop_ A.logic onJump env (envGet env scrut).as64 cases
  | .unreachable =>
      L.pure False

/-- Weakest precondition for a basic-block terminator over any `A : V2Arch`. -/
@[expose] def wpTermG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onJump : BlockId → List Val → Prop_)
    (onRet : List Val → Prop_)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → Prop_ := onRet) : Prop_ :=
  @wpModalG Prop_ A.logic
    (wpTermBodyG A envCtx cfg onJump onRet t env allocas allocaBase onTailRet)

instance instElimBupdWpTermG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onJump : BlockId → List Val → Prop_) (onRet : List Val → Prop_)
    (t : Term) (env : List Val) (allocas : List Nat) (allocaBase : AllocaId → BitVec 64)
    (onTailRet : List Val → Prop_) :
    @ElimBupd Prop_ A.logic
      (wpTermG A envCtx cfg onJump onRet t env allocas allocaBase onTailRet) := by
  letI := A.logic; unfold wpTermG; infer_instance

instance instElimUninitWpTermG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onJump : BlockId → List Val → Prop_) (onRet : List Val → Prop_)
    (t : Term) (env : List Val) (allocas : List Nat) (allocaBase : AllocaId → BitVec 64)
    (onTailRet : List Val → Prop_) :
    @ElimUninit Prop_ A.logic
      (wpTermG A envCtx cfg onJump onRet t env allocas allocaBase onTailRet) := by
  letI := A.logic; unfold wpTermG; infer_instance

/-- Single basic-block step transformer over a continuation `K : BlockId → List Val → Prop_`. -/
@[expose] def wpBlockStepG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (K : BlockId → List Val → Prop_)
    (bid : BlockId) (args : List Val) : Prop_ :=
  match fn.blocks[bid]? with
  | none => A.logic.pure False
  | some b =>
      wpOpsG A envCtx cfg allocaBase b.ops args.reverse fun env' =>
        wpTermG A envCtx cfg K post b.term env' fn.allocas allocaBase tailPost

/-- Total-correctness weakest precondition for a `LowIR` block `bid` via impredicative
    Knaster-Tarski least fixpoint over `ClosedWPG` block continuations. -/
@[expose] def wpBlockG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → Prop_) (bid : BlockId) (args : List Val)
    (tailPost : List Val → Prop_ := post) : Prop_ :=
  let L := A.logic
  L.sepForallT fun K : BlockId → List Val → Prop_ =>
    L.sepImp (L.pure (∀ b a, @ClosedWPG Prop_ A.logic (K b a)))
      (L.sepImp
        (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
          L.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K b a) (K b a)))
        (K bid args))

theorem wpBlockG_closed {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → Prop_) (bid : BlockId) (args : List Val)
    (tailPost : List Val → Prop_ := post) :
    @ClosedWPG Prop_ A.logic
      (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) := by
  letI := A.logic
  constructor
  · unfold wpBlockG
    apply A.logic.sepForallT_intro; intro K
    apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun hcl => ?_
    apply A.logic.sepImp_intro
    refine A.logic.entails_trans (A.logic.bupd_frame_r _ _) ?_
    refine A.logic.entails_trans (A.logic.bupd_mono ?_) (hcl bid args).1
    refine A.logic.entails_trans
      (A.logic.sepConj_mono_left _
        (A.logic.entails_trans (A.logic.sepForallT_elim _ K) (pure_wand_elimG hcl))) ?_
    exact A.logic.sepImp_mp _ _
  · intro addr len P h
    unfold wpBlockG
    apply A.logic.sepForallT_intro; intro K
    apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun hcl => ?_
    apply A.logic.sepImp_intro
    rw [A.logic.sepConj_assoc]
    refine (hcl bid args).2 addr len _ fun bs hbs => ?_
    rw [← A.logic.sepConj_assoc]
    refine A.logic.entails_trans
      (A.logic.sepConj_mono_left _ (A.logic.entails_trans (h bs hbs) ?_)) (A.logic.sepImp_mp _ _)
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ K) (pure_wand_elimG hcl)

instance instElimBupdWpBlockG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → Prop_) (bid : BlockId) (args : List Val)
    (tailPost : List Val → Prop_) :
    @ElimBupd Prop_ A.logic
      (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) :=
  @ElimBupd.mk Prop_ A.logic _
    (wpBlockG_closed A envCtx cfg fn allocaBase post bid args tailPost).1

instance instElimUninitWpBlockG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → Prop_) (bid : BlockId) (args : List Val)
    (tailPost : List Val → Prop_) :
    @ElimUninit Prop_ A.logic
      (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) :=
  @ElimUninit.mk Prop_ A.logic _
    (fun _ _ _ h => (wpBlockG_closed A envCtx cfg fn allocaBase post bid args tailPost).2 _ _ _ h)

/-- Whole-function V2 correctness predicate (`Prop`) over any `A : V2Arch`. -/
@[expose] def FnV2OkG {Prop_ : Type} (A : V2Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (ctx : Prop_) (fn : IRFn) (spec : GenericCallSpec A.CallSig Prop_) : Prop :=
  let L := A.logic
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    A.allocaBaseOk fn.allocas allocaBase →
    A.argsMatchSig spec.sig args →
    L.Entails
      (L.sepConj ctx (L.sepConj (spec.pre (abiValsOfVals args)) (A.allocasUninit allocaBase fn.allocas 0)))
      (wpBlockG A envCtx cfg fn allocaBase
        (fun retVals => L.sepConj (spec.post (abiValsOfVals args) (abiValsOfVals retVals))
          (A.allocasUninit allocaBase fn.allocas 0))
        fn.entry args
        (tailPost := fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv)))

/-! ## 5. Generic Monotonicity, Framing, & Loop Induction -/

private theorem _root_.AtomSep.IPM.IpmLogic.sepExistsT_mono {Prop_ : Type} (L : IpmLogic Prop_)
    {α : Type} {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepImp_frame_rG {Prop_ : Type} [L : IpmLogic Prop_] (A B R : Prop_) :
    L.Entails (L.sepConj (L.sepImp A B) R) (L.sepImp A (L.sepConj B R)) := by
  apply L.sepImp_intro
  rw [L.sepConj_assoc, L.sepConj_comm R A, ← L.sepConj_assoc]
  exact L.sepConj_mono_left _ (L.sepImp_mp A B)

private theorem sepForallT_frame_rG {Prop_ : Type} [L : IpmLogic Prop_] {α : Type}
    (Φ : α → Prop_) (R : Prop_) :
    L.Entails (L.sepConj (L.sepForallT Φ) R) (L.sepForallT fun x => L.sepConj (Φ x) R) := by
  apply L.sepForallT_intro; intro x
  exact L.sepConj_mono_left _ (L.sepForallT_elim Φ x)

private theorem sepAnd_frame_rG {Prop_ : Type} [L : IpmLogic Prop_] (A B R : Prop_) :
    L.Entails (L.sepConj (L.sepAnd A B) R) (L.sepAnd (L.sepConj A R) (L.sepConj B R)) :=
  L.sepAnd_intro (L.sepConj_mono_left _ (L.sepAnd_elim_left A B))
    (L.sepConj_mono_left _ (L.sepAnd_elim_right A B))

theorem wpOpG_mono {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val}
    {K1 K2 : List Val → Prop_}
    (h : ∀ env', A.logic.Entails (K1 env') (K2 env')) :
    A.logic.Entails (wpOpG A envCtx cfg allocaBase op env K1)
      (wpOpG A envCtx cfg allocaBase op env K2) := by
  letI := A.logic
  unfold wpOpG
  refine wpModalG_mono ?_
  cases op with
  | pure _ _ => exact h _
  | undef64 =>
    exact A.logic.sepForallT_intro fun v => A.logic.entails_trans (A.logic.sepForallT_elim _ v) (h _)
  | load _ _ _ _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
  | loadPair64 _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs1 =>
      A.logic.sepExistsT_mono fun bs2 =>
        A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
          (A.logic.sepImp_mono A.logic.entails_rfl (h _))))
  | loadD _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
  | loadQ _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
  | loadPairQ _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs1 =>
      A.logic.sepExistsT_mono fun bs2 =>
        A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
          (A.logic.sepImp_mono A.logic.entails_rfl (h _))))
  | loadVecN _ _ _ =>
    exact A.logic.sepExistsT_mono fun dq => A.logic.sepExistsT_mono fun bs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
  | store _ _ _ | storeD _ _ | storeQ _ _ | storePair64 _ _ _ | storePairQ _ _ _ | storeVecN _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepImp_mono A.logic.entails_rfl (h _))
  | loadAtomic _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepExistsT_mono fun dq =>
      A.logic.sepExistsT_mono fun bs =>
        A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
          (A.logic.sepImp_mono A.logic.entails_rfl (h _))))
  | storeAtomic _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
  | atomicRmw _ _ _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepExistsT_mono fun oldBs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _))))
  | cas _ _ _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepExistsT_mono fun oldBs =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepImp_mono A.logic.entails_rfl (h _))))
  | stxr _ _ _ =>
    exact A.logic.sepConj_mono_right _ (A.logic.sepExistsT_mono fun fuel =>
      A.logic.sepExistsT_mono fun oldBs =>
        A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
          (A.logic.sepAnd_intro
            (A.logic.entails_trans (A.logic.sepAnd_elim_left _ _)
              (A.logic.sepImp_mono A.logic.entails_rfl (h _)))
            (A.logic.entails_trans (A.logic.sepAnd_elim_right _ _)
              (A.logic.sepImp_mono A.logic.entails_rfl
                (A.logic.sepImp_mono A.logic.entails_rfl (h _))))))))
  | call _ _ _ _ | callIndirect _ _ _ _ _ _ =>
    exact A.logic.sepExistsT_mono fun spec =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepForallT_intro fun rv => A.logic.entails_trans (A.logic.sepForallT_elim _ rv)
          (A.logic.sepImp_mono A.logic.entails_rfl
            (A.logic.sepImp_mono A.logic.entails_rfl (h _))))))

theorem wpOpG_frame {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val}
    {K : List Val → Prop_} (R : Prop_) :
    A.logic.Entails (A.logic.sepConj (wpOpG A envCtx cfg allocaBase op env K) R)
      (wpOpG A envCtx cfg allocaBase op env (fun env' => A.logic.sepConj (K env') R)) := by
  letI := A.logic
  unfold wpOpG
  refine A.logic.entails_trans (wpModalG_frame _ R) (wpModalG_mono ?_)
  cases op with
  | pure _ _ => exact A.logic.entails_rfl
  | undef64 => exact sepForallT_frame_rG _ R
  | load _ _ _ _ | loadD _ | loadQ _ | loadVecN _ _ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro dq
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro bs
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (sepImp_frame_rG _ _ R))
  | loadPair64 _ | loadPairQ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro dq
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro bs1
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro bs2
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (sepImp_frame_rG _ _ R)))
  | store _ _ _ | storeD _ _ | storeQ _ _ | storePair64 _ _ _ | storePairQ _ _ _ | storeVecN _ _ _ =>
    rw [A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (sepImp_frame_rG _ _ R)
  | loadAtomic _ _ _ =>
    rw [A.logic.sepConj_assoc]; refine A.logic.sepConj_mono_right _ ?_
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro dq
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro bs
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (sepImp_frame_rG _ _ R))
  | storeAtomic _ _ _ =>
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (sepImp_frame_rG _ _ R))
  | atomicRmw _ _ _ _ _ | cas _ _ _ _ _ =>
    rw [A.logic.sepConj_assoc]; refine A.logic.sepConj_mono_right _ ?_
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro oldBs
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (sepImp_frame_rG _ _ R))
  | stxr _ _ _ =>
    rw [A.logic.sepConj_assoc]; refine A.logic.sepConj_mono_right _ ?_
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro fuel
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro oldBs
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    refine A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ ?_))
    refine A.logic.entails_trans (sepAnd_frame_rG _ _ R) (A.logic.sepAnd_intro ?_ ?_)
    · exact A.logic.entails_trans (A.logic.sepAnd_elim_left _ _) (sepImp_frame_rG _ _ R)
    · exact A.logic.entails_trans (A.logic.sepAnd_elim_right _ _)
        (A.logic.entails_trans (sepImp_frame_rG _ _ R)
          (A.logic.sepImp_mono A.logic.entails_rfl (sepImp_frame_rG _ _ R)))
  | call _ _ _ _ | callIndirect _ _ _ _ _ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro spec
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    refine A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ ?_))
    refine A.logic.entails_trans (sepForallT_frame_rG _ R) (A.logic.sepForallT_intro fun rv => ?_)
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ rv) ?_
    exact A.logic.entails_trans (sepImp_frame_rG _ _ R)
      (A.logic.sepImp_mono A.logic.entails_rfl (sepImp_frame_rG _ _ R))

theorem wpOpsG_mono {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K1 K2 : List Val → Prop_}
    (h : ∀ env', A.logic.Entails (K1 env') (K2 env')) :
    A.logic.Entails (wpOpsG A envCtx cfg allocaBase ops env K1)
      (wpOpsG A envCtx cfg allocaBase ops env K2) := by
  letI := A.logic
  induction ops generalizing env with
  | nil => exact wpModalG_mono (h env)
  | cons op rest ih => exact wpOpG_mono (fun env' => ih)

theorem wpOpsG_frame {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K : List Val → Prop_} (R : Prop_) :
    A.logic.Entails (A.logic.sepConj (wpOpsG A envCtx cfg allocaBase ops env K) R)
      (wpOpsG A envCtx cfg allocaBase ops env (fun env' => A.logic.sepConj (K env') R)) := by
  letI := A.logic
  induction ops generalizing env with
  | nil => exact wpModalG_frame _ R
  | cons op rest ih =>
    exact A.logic.entails_trans (wpOpG_frame R) (wpOpG_mono fun env' => ih)

theorem wpSwitchG_mono {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump1 onJump2 : BlockId → List Val → Prop_}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)}
    (hj : ∀ b a, L.Entails (onJump1 b a) (onJump2 b a)) :
    L.Entails (wpSwitchG onJump1 env v cases) (wpSwitchG onJump2 env v cases) := by
  induction cases with
  | nil => exact L.entails_rfl
  | cons c rest ih =>
    rcases c with ⟨k, tgt, args⟩
    exact L.sepAnd_intro
      (L.entails_trans (L.sepAnd_elim_left _ _) (L.sepImp_mono L.entails_rfl (hj _ _)))
      (L.entails_trans (L.sepAnd_elim_right _ _) (L.sepImp_mono L.entails_rfl ih))

theorem wpSwitchG_frame {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)} (R : Prop_) :
    L.Entails (L.sepConj (wpSwitchG onJump env v cases) R)
      (wpSwitchG (fun b a => L.sepConj (onJump b a) R) env v cases) := by
  induction cases with
  | nil => simp only [wpSwitchG]; exact L.pure_sepConj_elim_left False.elim
  | cons c rest ih =>
    rcases c with ⟨k, tgt, args⟩
    refine L.entails_trans (sepAnd_frame_rG _ _ R) (L.sepAnd_intro ?_ ?_)
    · exact L.entails_trans (L.sepAnd_elim_left _ _) (sepImp_frame_rG _ _ R)
    · exact L.entails_trans (L.sepAnd_elim_right _ _)
        (L.entails_trans (sepImp_frame_rG _ _ R) (L.sepImp_mono L.entails_rfl ih))

theorem wpTermG_mono {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump1 onJump2 : BlockId → List Val → Prop_}
    {onRet1 onRet2 : List Val → Prop_}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet1 onTailRet2 : List Val → Prop_}
    (hj : ∀ b a, A.logic.Entails (onJump1 b a) (onJump2 b a))
    (hr : ∀ rv, A.logic.Entails (onRet1 rv) (onRet2 rv))
    (htr : ∀ rv, A.logic.Entails (onTailRet1 rv) (onTailRet2 rv)) :
    A.logic.Entails
      (wpTermG A envCtx cfg onJump1 onRet1 t env allocas allocaBase onTailRet1)
      (wpTermG A envCtx cfg onJump2 onRet2 t env allocas allocaBase onTailRet2) := by
  letI := A.logic
  unfold wpTermG
  refine wpModalG_mono ?_
  cases t with
  | jump _ _ => exact hj _ _
  | condBr _ _ _ _ _ =>
    exact A.logic.sepAnd_intro
      (A.logic.entails_trans (A.logic.sepAnd_elim_left _ _)
        (A.logic.sepImp_mono A.logic.entails_rfl (hj _ _)))
      (A.logic.entails_trans (A.logic.sepAnd_elim_right _ _)
        (A.logic.sepImp_mono A.logic.entails_rfl (hj _ _)))
  | ret _ => exact A.logic.bupd_mono (hr _)
  | tailCall _ _ =>
    exact A.logic.sepExistsT_mono fun spec =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepConj_mono_right _ (A.logic.sepForallT_intro fun rv =>
          A.logic.entails_trans (A.logic.sepForallT_elim _ rv)
            (A.logic.sepImp_mono A.logic.entails_rfl
              (A.logic.bupd_mono (by cases allocas <;> simp <;> first | exact hr _ | exact htr _)))))))
  | tailCallIndirect _ _ _ _ =>
    exact A.logic.sepExistsT_mono fun spec =>
      A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
        (A.logic.sepConj_mono_right _ (A.logic.sepForallT_intro fun rv =>
          A.logic.entails_trans (A.logic.sepForallT_elim _ rv)
            (A.logic.sepImp_mono A.logic.entails_rfl (A.logic.sepImp_mono A.logic.entails_rfl
              (A.logic.bupd_mono (by cases allocas <;> simp <;> first | exact hr _ | exact htr _))))))))
  | callNoRet _ _ => exact A.logic.entails_rfl
  | switch _ _ => exact wpSwitchG_mono hj
  | unreachable => exact A.logic.entails_rfl

theorem wpTermG_frame {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_}
    {onRet : List Val → Prop_}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (wpTermG A envCtx cfg onJump onRet t env allocas allocaBase onTailRet) R)
      (wpTermG A envCtx cfg (fun b a => A.logic.sepConj (onJump b a) R)
        (fun rv => A.logic.sepConj (onRet rv) R)
        t env allocas allocaBase (fun rv => A.logic.sepConj (onTailRet rv) R)) := by
  letI := A.logic
  unfold wpTermG
  refine A.logic.entails_trans (wpModalG_frame _ R) (wpModalG_mono ?_)
  cases t with
  | jump _ _ => exact A.logic.entails_rfl
  | condBr _ _ _ _ _ =>
    refine A.logic.entails_trans (sepAnd_frame_rG _ _ R) (A.logic.sepAnd_intro ?_ ?_)
    · exact A.logic.entails_trans (A.logic.sepAnd_elim_left _ _) (sepImp_frame_rG _ _ R)
    · exact A.logic.entails_trans (A.logic.sepAnd_elim_right _ _) (sepImp_frame_rG _ _ R)
  | ret _ => exact A.logic.bupd_frame_r _ R
  | tailCall _ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro spec
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    refine A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ ?_)))
    refine A.logic.entails_trans (sepForallT_frame_rG _ R) (A.logic.sepForallT_intro fun rv => ?_)
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ rv) ?_
    refine A.logic.entails_trans (sepImp_frame_rG _ _ R) (A.logic.sepImp_mono A.logic.entails_rfl ?_)
    refine A.logic.entails_trans (A.logic.bupd_frame_r _ R) (A.logic.bupd_mono ?_)
    cases allocas <;> exact A.logic.entails_rfl
  | tailCallIndirect _ _ _ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro spec
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    refine A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _ ?_)))
    refine A.logic.entails_trans (sepForallT_frame_rG _ R) (A.logic.sepForallT_intro fun rv => ?_)
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ rv) ?_
    refine A.logic.entails_trans (sepImp_frame_rG _ _ R) (A.logic.sepImp_mono A.logic.entails_rfl ?_)
    refine A.logic.entails_trans (sepImp_frame_rG _ _ R) (A.logic.sepImp_mono A.logic.entails_rfl ?_)
    refine A.logic.entails_trans (A.logic.bupd_frame_r _ R) (A.logic.bupd_mono ?_)
    cases allocas <;> exact A.logic.entails_rfl
  | callNoRet _ _ =>
    rw [A.logic.sepExistsT_sepConj_left]; apply A.logic.sepExistsT_mono; intro spec
    rw [A.logic.sepExistsT_sepConj_left]; refine A.logic.sepExistsT_elim fun R0 => ?_
    refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ (A.logic.sepConj R0 R))
    rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc, A.logic.sepConj_assoc]
    exact A.logic.entails_rfl
  | switch _ _ => exact wpSwitchG_frame R
  | unreachable => exact A.logic.pure_sepConj_elim_left False.elim

theorem wpBlockStepG_mono {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {K1 K2 : BlockId → List Val → Prop_}
    (hK : ∀ b a, A.logic.Entails (K1 b a) (K2 b a)) (bid : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K1 bid args)
      (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K2 bid args) := by
  unfold wpBlockStepG
  cases fn.blocks[bid]? with
  | none => exact A.logic.entails_rfl
  | some b =>
    exact wpOpsG_mono fun _ => wpTermG_mono hK (fun _ => A.logic.entails_rfl) (fun _ => A.logic.entails_rfl)

/-- Unfold one basic-block step of `wpBlockG`. -/
theorem wpBlockG_step {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_} {bid : BlockId} {args : List Val}
    {b : BasicBlock} (hb : fn.blocks[bid]? = some b) :
    A.logic.Entails
      (wpOpsG A envCtx cfg allocaBase b.ops args.reverse (fun env' =>
        wpTermG A envCtx cfg
          (fun nextBid nextArgs => wpBlockG A envCtx cfg fn allocaBase post nextBid nextArgs tailPost)
          post b.term env' fn.allocas allocaBase tailPost))
      (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) := by
  letI := A.logic
  unfold wpBlockG
  apply A.logic.sepForallT_intro; intro K
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hcl => ?_
  apply A.logic.sepImp_intro
  let I := A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
    A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K b a) (K b a))
  have hK : ∀ bId bArgs,
      A.logic.Entails
        (A.logic.sepConj (wpBlockG A envCtx cfg fn allocaBase post bId bArgs tailPost) I)
        (K bId bArgs) := by
    intro bId bArgs
    unfold wpBlockG
    exact A.logic.entails_trans
      (A.logic.sepConj_mono_left _
        (A.logic.entails_trans (A.logic.sepForallT_elim _ K) (pure_wand_elimG hcl)))
      (A.logic.sepImp_mp _ _)
  have hstep :
      A.logic.Entails
        (A.logic.sepConj
          (wpOpsG A envCtx cfg allocaBase b.ops args.reverse (fun env' =>
            wpTermG A envCtx cfg
              (fun nb na => wpBlockG A envCtx cfg fn allocaBase post nb na tailPost)
              post b.term env' fn.allocas allocaBase tailPost))
          I)
        (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K bid args) := by
    unfold wpBlockStepG; rw [hb]
    refine A.logic.entails_trans (wpOpsG_frame I) ?_
    refine wpOpsG_mono fun env' => ?_
    refine A.logic.entails_trans (wpTermG_frame I) ?_
    exact wpTermG_mono hK (fun _ => A.logic.sepConj_elim_left _ _)
      (fun _ => A.logic.sepConj_elim_left _ _)
  have hfold : A.logic.Entails
      (A.logic.sepConj (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K bid args) I)
      (K bid args) := by
    refine A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pers_elim _)) ?_
    refine A.logic.entails_trans (A.logic.sepConj_mono_right _
      (A.logic.entails_trans (A.logic.sepForallT_elim _ bid) (A.logic.sepForallT_elim _ args))) ?_
    exact A.logic.sepImp_mp_symm _ _
  have hdup : A.logic.Entails I (A.logic.sepConj I I) :=
    A.logic.entails_of_eq (A.logic.pers_dup_box _)
  exact A.logic.entails_trans (A.logic.sepConj_mono_right _ hdup)
    (A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_assoc _ _ _).symm)
      (A.logic.entails_trans (A.logic.sepConj_mono_left _ hstep) hfold))

/-- Frame an arbitrary spatial resource `R` across `wpBlockG`. -/
theorem wpBlockG_frame {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_} {bid : BlockId} {args : List Val}
    (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) R)
      (wpBlockG A envCtx cfg fn allocaBase (fun rv => A.logic.sepConj (post rv) R) bid args
        (fun rv => A.logic.sepConj (tailPost rv) R)) := by
  letI := A.logic
  unfold wpBlockG
  apply A.logic.sepForallT_intro; intro K
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hcl => ?_
  apply A.logic.sepImp_intro
  let I := A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
    A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase
      (fun rv => A.logic.sepConj (post rv) R) (fun rv => A.logic.sepConj (tailPost rv) R) K b a)
      (K b a))
  let K' : BlockId → List Val → Prop_ := fun b a => A.logic.sepImp R (K b a)
  have hcl' : ∀ b a, @ClosedWPG Prop_ A.logic (K' b a) := fun b a => by
    constructor
    · apply A.logic.sepImp_intro
      exact A.logic.entails_trans (A.logic.bupd_frame_r _ _)
        (A.logic.entails_trans (A.logic.bupd_mono (A.logic.sepImp_mp _ _)) (hcl b a).1)
    · intro addr len P h
      apply A.logic.sepImp_intro; rw [A.logic.sepConj_assoc]
      refine (hcl b a).2 addr len (A.logic.sepConj P R) fun bs hbs => ?_
      rw [← A.logic.sepConj_assoc]
      exact A.logic.sepImp_elim (h bs hbs)
  have hI : A.logic.Entails I (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
      A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K' b a) (K' b a))) := by
    refine A.logic.pers_mono ?_
    apply A.logic.sepForallT_intro; intro b
    apply A.logic.sepForallT_intro; intro a
    apply A.logic.sepImp_intro; apply A.logic.sepImp_intro
    have hstep_f :
        A.logic.Entails
          (A.logic.sepConj (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K' b a) R)
          (wpBlockStepG A envCtx cfg fn allocaBase
            (fun rv => A.logic.sepConj (post rv) R) (fun rv => A.logic.sepConj (tailPost rv) R)
            K b a) := by
      unfold wpBlockStepG
      cases fn.blocks[b]? with
      | none => exact A.logic.pure_sepConj_elim_left False.elim
      | some blk =>
        refine A.logic.entails_trans (wpOpsG_frame R) (wpOpsG_mono fun env' => ?_)
        refine A.logic.entails_trans (wpTermG_frame R) ?_
        exact wpTermG_mono (fun nb na => A.logic.sepImp_mp _ _)
          (fun _ => A.logic.entails_rfl) (fun _ => A.logic.entails_rfl)
    rw [A.logic.sepConj_assoc]
    refine A.logic.entails_trans (A.logic.sepConj_mono_right _ hstep_f) ?_
    refine A.logic.entails_trans
      (A.logic.sepConj_mono_left _
        (A.logic.entails_trans (A.logic.sepForallT_elim _ b) (A.logic.sepForallT_elim _ a))) ?_
    exact A.logic.sepImp_mp _ _
  have hI_wrap : A.logic.Entails (A.logic.sepConj R I)
      (A.logic.sepConj (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
        A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K' b a) (K' b a))) R) := by
    rw [A.logic.sepConj_comm R I]
    exact A.logic.sepConj_mono_left R hI
  have hmain : A.logic.Entails
      (A.logic.sepConj (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost)
        (A.logic.pers (A.logic.sepForallT fun b => A.logic.sepForallT fun a =>
          A.logic.sepImp (wpBlockStepG A envCtx cfg fn allocaBase post tailPost K' b a) (K' b a))))
      (K' bid args) := by
    unfold wpBlockG
    refine A.logic.entails_trans
      (A.logic.sepConj_mono_left _
        (A.logic.entails_trans (A.logic.sepForallT_elim _ K') (pure_wand_elimG hcl'))) ?_
    exact A.logic.sepImp_mp _ _
  change A.logic.Entails
    (A.logic.sepConj (A.logic.sepConj (wpBlockG A envCtx cfg fn allocaBase post bid args tailPost) R) I)
    (K bid args)
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans (A.logic.sepConj_mono_right _ hI_wrap) ?_
  rw [← A.logic.sepConj_assoc]
  exact A.logic.entails_trans (A.logic.sepConj_mono_left _ hmain) (A.logic.sepImp_mp _ _)

/-- General well-founded induction principle for loops / recursive CFGs over any `A : V2Arch`. -/
theorem wpBlockG_wf_loop {Prop_ : Type} {A : V2Arch Prop_} {α : Sort _} (r : α → α → Prop) (hr : WellFounded r)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    (Inv : α → BlockId → List Val → Prop_)
    (hstep : ∀ x b a,
      (∀ y, r y x → ∀ b' a',
        A.logic.Entails (Inv y b' a') (wpBlockG A envCtx cfg fn allocaBase post b' a' tailPost)) →
      A.logic.Entails (Inv x b a) (wpBlockG A envCtx cfg fn allocaBase post b a tailPost)) :
    ∀ x b a, A.logic.Entails (Inv x b a) (wpBlockG A envCtx cfg fn allocaBase post b a tailPost) :=
  fun x => hr.induction x fun x ih b a => hstep x b a ih

/-- Natural-number decreasing loop induction over any `A : V2Arch`. -/
theorem wpBlockG_nat_loop {Prop_ : Type} {A : V2Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    (Inv : Nat → BlockId → List Val → Prop_)
    (hstep : ∀ n b a,
      (∀ m, m < n → ∀ b' a',
        A.logic.Entails (Inv m b' a') (wpBlockG A envCtx cfg fn allocaBase post b' a' tailPost)) →
      A.logic.Entails (Inv n b a) (wpBlockG A envCtx cfg fn allocaBase post b a tailPost)) :
    ∀ n b a, A.logic.Entails (Inv n b a) (wpBlockG A envCtx cfg fn allocaBase post b a tailPost) :=
  wpBlockG_wf_loop Nat.lt Nat.lt_wfRel.wf Inv hstep

/-! ## 6. Generic Direct IPM Stepping Lemmas (`wpOpsG_*` & `wpTermG_*`) -/

theorem wpOpsG_nil {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails (K env) (wpOpsG A envCtx cfg allocaBase [] env K) :=
  @wpModalG_intro Prop_ A.logic (K env)

theorem wpOpsG_pure {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {pOp : PureOp} {args : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (wpOpsG A envCtx cfg allocaBase rest
        (evalPureOp (A.symAddr cfg) allocaBase pOp (envGetList env args) :: env) K)
      (wpOpsG A envCtx cfg allocaBase (.pure pOp args :: rest) env K) :=
  @wpModalG_intro Prop_ A.logic _

theorem wpOpsG_undef64 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {rest : List Op} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun v : BitVec 64 => wpOpsG A envCtx cfg allocaBase rest (.i64 v :: env) K)
      (wpOpsG A envCtx cfg allocaBase (.undef64 :: rest) env K) :=
  @wpModalG_intro Prop_ A.logic _

theorem wpOpsG_load {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w signed out64 bs :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.load w signed out64 addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_loadPair64 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
        (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2))
            (wpOpsG A envCtx cfg allocaBase rest
              (.i64 (Arm64.word64OfBytesLE bs2 0) ::
               .i64 (Arm64.word64OfBytesLE bs1 0) :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.loadPair64 addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs1)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs2)
  exact A.logic.pure_sepConj_intro_left ⟨h1, h2⟩ A.logic.entails_rfl

theorem wpOpsG_loadD {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest
            (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.loadD addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_loadQ {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest
            (.v128 (Arm64.word128OfBytesLE bs 0) :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.loadQ addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_loadPairQ {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
        (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs1)
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2))
            (wpOpsG A envCtx cfg allocaBase rest
              (.v128 (Arm64.word128OfBytesLE bs2 0) ::
               .v128 (Arm64.word128OfBytesLE bs1 0) :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.loadPairQ addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs1)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs2)
  exact A.logic.pure_sepConj_intro_left ⟨h1, h2⟩ A.logic.entails_rfl

theorem wpOpsG_store_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 w.bytes)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.sepOr_intro_left _ _)

theorem wpOpsG_store_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.sepConj_mono_left _ (A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _))
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

private theorem arch_ptsTo_uninit_of_full {Prop_ : Type} (A : V2Arch Prop_) (addr : BitVec 64) (bs : List (BitVec 8)) :
    A.logic.Entails (A.logic.ptsTo addr .full bs) (A.logic.bupd (A.logic.ptsToUninit addr bs.length)) :=
  A.ptsTo_to_uninit addr bs

theorem wpOpsG_storePair64_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 16)
        (A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64))
            (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.bupd_intro _)

theorem wpOpsG_storePair64_split_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 8)
        (A.logic.sepConj (A.logic.ptsToUninit ((envGet env addrIdx).as64 + 8#64) 8)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64))
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64)))
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K) := by
  rw [← A.logic.sepConj_assoc,
      ← A.logic.ptsToUninit_add (addr := (envGet env addrIdx).as64) (m := 8) (n := 8) (by decide)]
  exact wpOpsG_storePair64_uninit

theorem wpOpsG_storePair64_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 8) (h2 : oldBs2.length = 8) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs1)
        (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) .full oldBs2)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64))
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64)))
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  rw [← A.logic.sepConj_assoc]
  refine A.logic.sepConj_mono_left _ ?_
  have hr := A.logic.sepConj_mono
    (arch_ptsTo_uninit_of_full A (envGet env addrIdx).as64 oldBs1)
    (arch_ptsTo_uninit_of_full A ((envGet env addrIdx).as64 + 8#64) oldBs2)
  rw [h1, h2] at hr
  refine A.logic.entails_trans hr (A.logic.entails_trans (A.logic.bupd_sepConj _ _) (A.logic.bupd_mono ?_))
  rw [← A.logic.ptsToUninit_add (by decide)]
  exact A.logic.entails_rfl

theorem wpOpsG_storePairQ_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 32)
        (A.logic.sepImp
          (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128))
            (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.bupd_intro _)

theorem wpOpsG_storePairQ_split_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 16)
        (A.logic.sepConj (A.logic.ptsToUninit ((envGet env addrIdx).as64 + 16#64) 16)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128))
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128)))
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K) := by
  rw [← A.logic.sepConj_assoc,
      ← A.logic.ptsToUninit_add (addr := (envGet env addrIdx).as64) (m := 16) (n := 16) (by decide)]
  exact wpOpsG_storePairQ_uninit

theorem wpOpsG_storePairQ_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 16) (h2 : oldBs2.length = 16) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs1)
        (A.logic.sepConj (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) .full oldBs2)
          (A.logic.sepImp
            (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128))
              (A.logic.ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128)))
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  rw [← A.logic.sepConj_assoc]
  refine A.logic.sepConj_mono_left _ ?_
  have hr := A.logic.sepConj_mono
    (arch_ptsTo_uninit_of_full A (envGet env addrIdx).as64 oldBs1)
    (arch_ptsTo_uninit_of_full A ((envGet env addrIdx).as64 + 16#64) oldBs2)
  rw [h1, h2] at hr
  refine A.logic.entails_trans hr (A.logic.entails_trans (A.logic.bupd_sepConj _ _) (A.logic.bupd_mono ?_))
  rw [← A.logic.ptsToUninit_add (by decide)]
  exact A.logic.entails_rfl

theorem wpOpsG_storeQ_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 16)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.sepOr_intro_left _ _)

theorem wpOpsG_storeQ_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 16) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.sepConj_mono_left _ (A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _))
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_storeD_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 8)
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeD addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.sepOr_intro_left _ _)

theorem wpOpsG_storeD_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 8) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeD addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.sepConj_mono_left _ (A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _))
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_loadVecN {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {n addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = n * (if q then 16 else 8)) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest ((decodeVecN q n bs).reverse ++ env) K)))
      (wpOpsG A envCtx cfg allocaBase (.loadVecN q n addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_storeVecN_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 (valIdxs.length * (if q then 16 else 8)))
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  exact A.logic.sepConj_mono_left _ (A.logic.sepOr_intro_left _ _)

theorem wpOpsG_storeVecN_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = valIdxs.length * (if q then 16 else 8)) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.sepConj_mono_left _ (A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _))
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_loadAtomic {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : bs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 dq bs)
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 bs :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.loadAtomic w out64 addrIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_storeAtomic_uninit {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (halign : w.isAligned (envGet env addrIdx).as64 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addrIdx).as64 w.bytes)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  exact A.logic.sepConj_mono_left _ (A.logic.bupd_intro _)

theorem wpOpsG_storeAtomic_full {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)))
          (wpOpsG A envCtx cfg allocaBase rest env K)))
      (wpOpsG A envCtx cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  have hr := A.ptsTo_to_uninit (envGet env addrIdx).as64 oldBs
  rw [hlen] at hr
  exact A.logic.sepConj_mono_left _ hr

theorem wpOpsG_atomicRmw {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {aop : AtomicRmwOp} {w : MemWidth}
    {out64 : Bool} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full
            (encodeAtomicRmwBytes aop w oldBs (envGet env valIdx)))
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.atomicRmw aop w out64 addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_cas {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool}
    {addrIdx cmpIdx newValIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepImp
          (A.logic.ptsTo (envGet env addrIdx).as64 .full
            (encodeCasBytes w oldBs (envGet env cmpIdx) (envGet env newValIdx)))
          (wpOpsG A envCtx cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)))
      (wpOpsG A envCtx cfg allocaBase (.cas w out64 addrIdx cmpIdx newValIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_stxr {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    {fuel : Nat} {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
        (A.logic.sepConj (A.exclFuel fuel)
          (A.logic.sepAnd
            (A.logic.sepImp
              (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)))
                (A.exclFuel fuel))
              (wpOpsG A envCtx cfg allocaBase rest (.i32 0#32 :: env) K))
            (A.logic.sepImp (A.logic.pure (0 < fuel))
              (A.logic.sepImp
                (A.logic.sepConj (A.logic.ptsTo (envGet env addrIdx).as64 .full oldBs)
                  (A.exclFuel (fuel - 1)))
                (wpOpsG A envCtx cfg allocaBase rest (.i32 1#32 :: env) K))))))
      (wpOpsG A envCtx cfg allocaBase (.stxr w addrIdx valIdx :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.pure_sepConj_intro_left halign ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ fuel)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
  exact A.logic.pure_sepConj_intro_left hlen A.logic.entails_rfl

theorem wpOpsG_call {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {retCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length retCount spec.sig false
      (A.symSimdSig cfg sym).1 vretCount = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun retVals : List Val =>
            A.logic.sepImp
              (A.logic.pure (retValsValid retCount vretCount retVals))
              (A.logic.sepImp
                (spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals))
                (wpOpsG A envCtx cfg allocaBase rest (retVals.reverse ++ env) K)))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs retCount vretCount :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  exact A.logic.pure_sepConj_intro_left hchk A.logic.entails_rfl

theorem wpOpsG_callIndirect {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {retCount : Nat} {isSret : Bool} {vargCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length retCount spec.sig isSret vargCount vretCount = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun retVals : List Val =>
            A.logic.sepImp
              (A.logic.pure (retValsValid retCount vretCount retVals))
              (A.logic.sepImp
                (spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals))
                (wpOpsG A envCtx cfg allocaBase rest (retVals.reverse ++ env) K)))))
      (wpOpsG A envCtx cfg allocaBase
        (.callIndirect targetIdx argIdxs retCount isSret vargCount vretCount :: rest) env K) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  exact A.logic.pure_sepConj_intro_left ⟨hchk, hvargs⟩ A.logic.entails_rfl

theorem wpTermG_jump {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {target : BlockId} {argIdxs : List Nat} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} :
    A.logic.Entails (onJump target (envGetList env argIdxs))
      (wpTermG A envCtx cfg onJump onRet (.jump target argIdxs) env allocas allocaBase onTailRet) :=
  @wpModalG_intro Prop_ A.logic _

theorem wpTermG_condBr {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {c : Cond} {tTarget : BlockId} {tArgs : List Nat} {fTarget : BlockId} {fArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {P : Prop_}
    (ht : evalCond env c = true → A.logic.Entails P (onJump tTarget (envGetList env tArgs)))
    (hf : evalCond env c = false → A.logic.Entails P (onJump fTarget (envGetList env fArgs))) :
    A.logic.Entails P
      (wpTermG A envCtx cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs)
        env allocas allocaBase onTailRet) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.sepAnd_intro ?_ ?_
  · apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]; exact A.logic.pure_sepConj_elim_left ht
  · apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]; exact A.logic.pure_sepConj_elim_left hf

theorem wpTermG_ret {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {valIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → Prop_} :
    A.logic.Entails (onRet (envGetList env valIdxs))
      (wpTermG A envCtx cfg onJump onRet (.ret valIdxs) env allocas allocaBase onTailRet) :=
  A.logic.entails_trans (A.logic.bupd_intro _) (@wpModalG_intro Prop_ A.logic _)

theorem wpTermG_tailCall {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkTailCall cfg sym argIdxs.length
      (A.symRetCount cfg sym (A.sigRetCount spec.sig - (A.symSimdSig cfg sym).2)) spec.sig
      (A.symSimdSig cfg sym).1 (A.symSimdSig cfg sym).2 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepConj (match allocas with
            | [] => A.logic.emp
            | _ :: _ => A.allocasUninit allocaBase allocas 0)
            (A.logic.sepForallT fun retVals : List Val =>
              A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals))
                (A.logic.bupd (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))))))
      (wpTermG A envCtx cfg onJump onRet (.tailCall sym argIdxs) env allocas allocaBase onTailRet) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  exact A.logic.pure_sepConj_intro_left hchk A.logic.entails_rfl

theorem wpTermG_callNoRet {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_) {R : Prop_}
    (hchk : A.checkCall cfg (some sym) argIdxs.length
      (A.symRetCount cfg sym (A.sigRetCount spec.sig - (A.symSimdSig cfg sym).2)) spec.sig
      false (A.symSimdSig cfg sym).1 (A.symSimdSig cfg sym).2 = true)
    (habs : ∀ retVals : List Val,
      A.logic.Entails (spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals))
        (A.logic.pure False)) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs))) R))
      (wpTermG A envCtx cfg onJump onRet (.callNoRet sym argIdxs) env allocas allocaBase onTailRet) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ R)
  exact A.logic.pure_sepConj_intro_left ⟨hchk, habs⟩ A.logic.entails_rfl

theorem wpTermG_tailCallIndirect {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {targetIdx : VarId} {argIdxs : List VarId} {vargCount vretCount : Nat}
    {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length (A.retCount cfg) spec.sig false vargCount vretCount = true)
    (hvret : vretCount = A.vretCount cfg := by rfl)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepConj (match allocas with
            | [] => A.logic.emp
            | _ :: _ => A.allocasUninit allocaBase allocas 0)
            (A.logic.sepForallT fun retVals : List Val =>
              A.logic.sepImp (A.logic.pure (retValsValid (A.retCount cfg) (A.vretCount cfg) retVals))
                (A.logic.sepImp
                  (spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals))
                  (A.logic.bupd (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals)))))))
      (wpTermG A envCtx cfg onJump onRet (.tailCallIndirect targetIdx argIdxs vargCount vretCount)
        env allocas allocaBase onTailRet) := by
  letI := A.logic
  refine A.logic.entails_trans ?_ (@wpModalG_intro Prop_ A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  exact A.logic.pure_sepConj_intro_left ⟨hchk, hvret, hvargs⟩ A.logic.entails_rfl

theorem wpSwitchG_cons {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {P : Prop_}
    (heq : v = k → L.Entails P (onJump tgt (envGetList env args)))
    (hne : v ≠ k → L.Entails P (wpSwitchG onJump env v rest)) :
    L.Entails P (wpSwitchG onJump env v ((k, tgt, args) :: rest)) := by
  refine L.sepAnd_intro ?_ ?_
  · apply L.sepImp_intro; rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left heq
  · apply L.sepImp_intro; rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left hne

theorem wpTermG_switch {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {P : Prop_}
    (h : A.logic.Entails P (@wpSwitchG Prop_ A.logic onJump env (envGet env scrut).as64 cases)) :
    A.logic.Entails P
      (wpTermG A envCtx cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet) :=
  A.logic.entails_trans h (@wpModalG_intro Prop_ A.logic _)

theorem wpTermG_unreachable {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} :
    A.logic.Entails (A.logic.pure False)
      (wpTermG A envCtx cfg onJump onRet .unreachable env allocas allocaBase onTailRet) :=
  @wpModalG_intro Prop_ A.logic _

/-! ## 7. AArch64 (`AtomSep.SepProp`) Instantiation & Backwards-Compatible Aliases -/

/-- Check whether `sig` matches a compiled AArch64 VDec call site (`isSret`, GPR/SIMD arg counts,
    GPR/SIMD return counts, maximum callee stack budget, and ABI flavor). -/
@[expose] def _root_.AtomSep.ABI.V2.CallSig.fitsCall (sig : CallSig) (isSret : Bool)
    (nGprArgs retCount maxStack : Nat) (flavor : AbiFlavor)
    (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  nGprArgs ≤ 8 &&
  nSimdArgs ≤ 8 &&
  retCount ≤ 2 &&
  nSimdRets ≤ 8 &&
  (sig.argLocs ==
    (if isSret then .sret :: RegLoc.gprs nGprArgs else RegLoc.gprs nGprArgs) ++
      RegLoc.simds nSimdArgs) &&
  (sig.retLocs == RegLoc.gprs retCount ++ RegLoc.simds nSimdRets) &&
  decide (sig.stackNeed ≤ maxStack) &&
  (sig.flavor == flavor)

/-- Per-function ABI & symbol-resolution configuration for AArch64 VDec V2 weakest preconditions. -/
structure CallCfg where
  symAddr        : SymId → BitVec 64
  symSig?        : SymId → Option (Nat × Nat) := fun _ => none
  maxCalleeStack : Nat := 0
  maxTailStack   : Nat := maxCalleeStack
  sretSyms       : List SymId := []
  flavor         : AbiFlavor := .sysv
  retCount       : Nat := 0
  symSimdSig     : SymId → Nat × Nat := fun _ => (0, 0)
  vretCount      : Nat := 0

/-- Single-entry value well-formedness matching an AArch64 `RegLoc`. -/
@[expose, reducible] def _root_.AtomSep.ABI.V2.RegLoc.matchesVal : RegLoc → Val → Prop
  | .x _,  .i64 _  => True
  | .sret, .i64 _  => True
  | .v _,  .v128 _ => True
  | _,     _       => False

/-- Entry argument list well-typedness against `List RegLoc`. -/
@[expose] def ArgsMatchLocs : List RegLoc → List Val → Prop
  | [], [] => True
  | l :: ls, v :: vs => l.matchesVal v ∧ ArgsMatchLocs ls vs
  | _, _ => False

/-- Entry argument list well-typedness against `sig.argLocs`. -/
@[expose, reducible] def ArgsMatchSig (sig : CallSig) (args : List Val) : Prop :=
  ArgsMatchLocs sig.argLocs args

/-- Effective expected GPR return count for a direct `tailCall`/`callNoRet` symbol. -/
@[expose, reducible] def CallCfg.symRetCount (cfg : CallCfg) (sym : SymId)
    (fallback : Nat) : Nat :=
  match cfg.symSig? sym with
  | some (_, rc) => rc
  | none => fallback

/-- Decide whether `sig` agrees with the call configuration at a direct (`some sym`) or
    indirect (`none`) call site (including FP/SIMD `v0..v7` argument and return counts). -/
@[expose, reducible] def CallCfg.checkCall (cfg : CallCfg)
    (sym? : Option SymId) (nIrArgs retCount : Nat) (sig : CallSig)
    (isSretInd : Bool := false) (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  match sym? with
  | some sym =>
      let isSret := cfg.sretSyms.contains sym
      let (vargSig, vretSig) := cfg.symSimdSig sym
      let sretOff := if isSret then 1 else 0
      let nGprArgs := nIrArgs - sretOff - vargSig
      decide (sretOff + vargSig ≤ nIrArgs) &&
      (vargSig == nSimdArgs) &&
      (vretSig == nSimdRets) &&
      symSigMatches cfg.symSig? sym nGprArgs retCount &&
      sig.fitsCall isSret nGprArgs retCount cfg.maxCalleeStack cfg.flavor vargSig vretSig
  | none =>
      let sretOff := if isSretInd then 1 else 0
      let nGprArgs := nIrArgs - sretOff - nSimdArgs
      decide (sretOff + nSimdArgs ≤ nIrArgs) &&
      sig.fitsCall isSretInd nGprArgs retCount cfg.maxCalleeStack cfg.flavor nSimdArgs nSimdRets

/-- Decide whether `sig` agrees with the call configuration at a direct tail-call site
    (using `max cfg.maxCalleeStack cfg.maxTailStack`, which includes the caller's popped `frameSize`). -/
@[expose, reducible] def CallCfg.checkTailCall (cfg : CallCfg)
    (sym : SymId) (nIrArgs retCount : Nat) (sig : CallSig)
    (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  let isSret := cfg.sretSyms.contains sym
  let (vargSig, vretSig) := cfg.symSimdSig sym
  let sretOff := if isSret then 1 else 0
  let nGprArgs := nIrArgs - sretOff - vargSig
  decide (sretOff + vargSig ≤ nIrArgs) &&
  (vargSig == nSimdArgs) &&
  (vretSig == nSimdRets) &&
  symSigMatches cfg.symSig? sym nGprArgs retCount &&
  sig.fitsCall isSret nGprArgs retCount (max cfg.maxCalleeStack cfg.maxTailStack) cfg.flavor vargSig vretSig

/-- Any valid non-tail `checkCall` automatically satisfies `checkTailCall`. -/
theorem CallCfg.checkTailCall_of_checkCall {cfg : CallCfg} {sym : SymId}
    {nIrArgs retCount nSimdArgs nSimdRets : Nat} {sig : CallSig}
    (h : cfg.checkCall (some sym) nIrArgs retCount sig false nSimdArgs nSimdRets = true) :
    cfg.checkTailCall sym nIrArgs retCount sig nSimdArgs nSimdRets = true := by
  unfold CallCfg.checkCall at h
  unfold CallCfg.checkTailCall
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hfits := h.2
  unfold CallSig.fitsCall at hfits ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits ⊢
  exact ⟨⟨hfits.1.1, Nat.le_trans hfits.1.2 (Nat.le_max_left _ _)⟩, hfits.2⟩

/-- Canonical AArch64 `V2Arch` instance backed by `arm64VDecWorld` and `instIpmLogicAtomSep`. -/
@[expose, reducible] def arm64V2Arch : V2Arch SepProp where
  logic             := instIpmLogicAtomSep
  EnvCtx            := ProcessOutcome → Prop
  CallSig           := CallSig
  CallCfg           := CallCfg
  FnSpecAt          := FnSpecAt
  symAddr           := CallCfg.symAddr
  retCount          := CallCfg.retCount
  vretCount         := CallCfg.vretCount
  sigRetCount       := fun sig => sig.retLocs.length
  symRetCount       := CallCfg.symRetCount
  symSimdSig        := CallCfg.symSimdSig
  checkCall         := fun cfg sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets =>
    cfg.checkCall sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets
  checkTailCall     := fun cfg sym nIrArgs retCount sig nSimdArgs nSimdRets =>
    cfg.checkTailCall sym nIrArgs retCount sig nSimdArgs nSimdRets
  checkCall_to_tail := fun _ _ _ _ _ _ _ h => CallCfg.checkTailCall_of_checkCall h
  argsMatchSig      := ArgsMatchSig
  allocaBaseOk      := AllocaBaseBoundsOk
  allocasUninit     := allocasUninit
  exclFuel          := AtomSep.exclFuel
  ptsTo_to_uninit   := AtomSep.ptsTo_uninit_of_full

/-- AArch64 `wpOpBody` specialization of `wpOpBodyG`. -/
abbrev wpOpBody (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → SepProp) : SepProp :=
  wpOpBodyG arm64V2Arch onExit cfg allocaBase op env K

/-- AArch64 `wpOp` specialization of `wpOpG`. -/
abbrev wpOp (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → SepProp) : SepProp :=
  wpOpG arm64V2Arch onExit cfg allocaBase op env K

/-- AArch64 `wpOps` specialization of `wpOpsG`. -/
abbrev wpOps (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64)
    (ops : List Op) (env : List Val) (K : List Val → SepProp) : SepProp :=
  wpOpsG arm64V2Arch onExit cfg allocaBase ops env K

/-- AArch64 `wpSwitch` specialization of `wpSwitchG`. -/
abbrev wpSwitch (onJump : BlockId → List Val → SepProp)
    (env : List Val) (v : BitVec 64) (cases : List (BitVec 64 × BlockId × List Nat)) : SepProp :=
  wpSwitchG onJump env v cases

/-- AArch64 `wpTermBody` specialization of `wpTermBodyG`. -/
abbrev wpTermBody (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (onJump : BlockId → List Val → SepProp)
    (onRet : List Val → SepProp)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → SepProp := onRet) : SepProp :=
  wpTermBodyG arm64V2Arch onExit cfg onJump onRet t env allocas allocaBase onTailRet

/-- AArch64 `wpTerm` specialization of `wpTermG`. -/
abbrev wpTerm (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (onJump : BlockId → List Val → SepProp)
    (onRet : List Val → SepProp)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → SepProp := onRet) : SepProp :=
  wpTermG arm64V2Arch onExit cfg onJump onRet t env allocas allocaBase onTailRet

/-- AArch64 `wpBlockStep` specialization of `wpBlockStepG`. -/
abbrev wpBlockStep (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (K : BlockId → List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockStepG arm64V2Arch onExit cfg fn allocaBase post tailPost K bid args

/-- AArch64 `wpBlock` specialization of `wpBlockG`. -/
abbrev wpBlock (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post) : SepProp :=
  wpBlockG arm64V2Arch onExit cfg fn allocaBase post bid args tailPost

/-- AArch64 `FnV2Ok` specialization of `FnV2OkG`, stated directly in terms of concrete
    `AtomSep.Entails` (`⊢`) and `AtomSep.sepConj` (`∗`) so direct instantiation never leaks raw
    `IpmLogic.*` projections while remaining definitionally equal (`rfl`) to `FnV2OkG arm64V2Arch`. -/
@[expose] def FnV2Ok (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    AllocaBaseBoundsOk fn.allocas allocaBase →
    ArgsMatchSig spec.sig args →
    (ctx ∗ (spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0)) ⊢
      wpBlock onExit cfg fn allocaBase
        (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit allocaBase fn.allocas 0)
        fn.entry args
        (tailPost := fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

theorem fnV2Ok_eq_fnV2OkG (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) :
    FnV2Ok onExit cfg ctx fn spec = FnV2OkG arm64V2Arch onExit cfg ctx fn spec :=
  rfl

theorem wpBlock_closed (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post) :
    ClosedWP (wpBlock onExit cfg fn allocaBase post bid args tailPost) :=
  wpBlockG_closed arm64V2Arch onExit cfg fn allocaBase post bid args tailPost

theorem wpOp_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val} {K1 K2 : List Val → SepProp}
    (h : ∀ env', K1 env' ⊢ K2 env') :
    wpOp onExit cfg allocaBase op env K1 ⊢ wpOp onExit cfg allocaBase op env K2 :=
  wpOpG_mono (A := arm64V2Arch) h

theorem wpOp_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val}
    {K : List Val → SepProp} (R : SepProp) :
    (wpOp onExit cfg allocaBase op env K ∗ R) ⊢
      wpOp onExit cfg allocaBase op env (fun env' => K env' ∗ R) :=
  wpOpG_frame (A := arm64V2Arch) R

theorem wpOps_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K1 K2 : List Val → SepProp} (h : ∀ env', K1 env' ⊢ K2 env') :
    wpOps onExit cfg allocaBase ops env K1 ⊢ wpOps onExit cfg allocaBase ops env K2 :=
  wpOpsG_mono (A := arm64V2Arch) h

theorem wpOps_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K : List Val → SepProp} (R : SepProp) :
    (wpOps onExit cfg allocaBase ops env K ∗ R) ⊢
      wpOps onExit cfg allocaBase ops env (fun env' => K env' ∗ R) :=
  wpOpsG_frame (A := arm64V2Arch) R

theorem wpSwitch_mono {onJump1 onJump2 : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)}
    (hj : ∀ b a, onJump1 b a ⊢ onJump2 b a) :
    wpSwitch onJump1 env v cases ⊢ wpSwitch onJump2 env v cases :=
  wpSwitchG_mono (L := instIpmLogicAtomSep) hj

theorem wpSwitch_frame {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)} (R : SepProp) :
    (wpSwitch onJump env v cases ∗ R) ⊢ wpSwitch (fun b a => onJump b a ∗ R) env v cases :=
  wpSwitchG_frame (L := instIpmLogicAtomSep) R

theorem wpTerm_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump1 onJump2 : BlockId → List Val → SepProp}
    {onRet1 onRet2 : List Val → SepProp}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet1 onTailRet2 : List Val → SepProp}
    (hj : ∀ b a, onJump1 b a ⊢ onJump2 b a)
    (hr : ∀ rv, onRet1 rv ⊢ onRet2 rv)
    (htr : ∀ rv, onTailRet1 rv ⊢ onTailRet2 rv) :
    wpTerm onExit cfg onJump1 onRet1 t env allocas allocaBase onTailRet1 ⊢
      wpTerm onExit cfg onJump2 onRet2 t env allocas allocaBase onTailRet2 :=
  wpTermG_mono (A := arm64V2Arch) hj hr htr

theorem wpTerm_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp}
    {onRet : List Val → SepProp}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} (R : SepProp) :
    (wpTerm onExit cfg onJump onRet t env allocas allocaBase onTailRet ∗ R) ⊢
      wpTerm onExit cfg (fun b a => onJump b a ∗ R) (fun rv => onRet rv ∗ R)
        t env allocas allocaBase (fun rv => onTailRet rv ∗ R) :=
  wpTermG_frame (A := arm64V2Arch) R

theorem wpBlockStep_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {K1 K2 : BlockId → List Val → SepProp}
    (hK : ∀ b a, K1 b a ⊢ K2 b a) (bid : BlockId) (args : List Val) :
    wpBlockStep onExit cfg fn allocaBase post tailPost K1 bid args ⊢
      wpBlockStep onExit cfg fn allocaBase post tailPost K2 bid args :=
  wpBlockStepG_mono (A := arm64V2Arch) hK bid args

theorem wpBlock_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {b : BasicBlock} (hb : fn.blocks[bid]? = some b) :
    wpOps onExit cfg allocaBase b.ops args.reverse (fun env' =>
      wpTerm onExit cfg
        (fun nextBid nextArgs => wpBlock onExit cfg fn allocaBase post nextBid nextArgs tailPost)
        post b.term env' fn.allocas allocaBase tailPost) ⊢
      wpBlock onExit cfg fn allocaBase post bid args tailPost :=
  wpBlockG_step (A := arm64V2Arch) hb

theorem wpBlock_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} (R : SepProp) :
    (wpBlock onExit cfg fn allocaBase post bid args tailPost ∗ R) ⊢
      wpBlock onExit cfg fn allocaBase (fun rv => post rv ∗ R) bid args (fun rv => tailPost rv ∗ R) :=
  wpBlockG_frame (A := arm64V2Arch) R

theorem wpBlock_wf_loop {α : Sort _} (r : α → α → Prop) (hr : WellFounded r)
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Inv : α → BlockId → List Val → SepProp)
    (hstep : ∀ x b a,
      (∀ y, r y x → ∀ b' a',
        Inv y b' a' ⊢ wpBlock onExit cfg fn allocaBase post b' a' tailPost) →
      Inv x b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost) :
    ∀ x b a, Inv x b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost :=
  wpBlockG_wf_loop (A := arm64V2Arch) r hr Inv hstep

theorem wpBlock_nat_loop
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Inv : Nat → BlockId → List Val → SepProp)
    (hstep : ∀ n b a,
      (∀ m, m < n → ∀ b' a',
        Inv m b' a' ⊢ wpBlock onExit cfg fn allocaBase post b' a' tailPost) →
      Inv n b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost) :
    ∀ n b a, Inv n b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost :=
  wpBlockG_nat_loop (A := arm64V2Arch) Inv hstep

theorem wpOps_nil {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {env : List Val} {K : List Val → SepProp} :
    K env ⊢ wpOps onExit cfg allocaBase [] env K :=
  wpOpsG_nil (A := arm64V2Arch)

theorem wpOps_pure {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {pOp : PureOp} {args : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    wpOps onExit cfg allocaBase rest
      (evalPureOp cfg.symAddr allocaBase pOp (envGetList env args) :: env) K ⊢
    wpOps onExit cfg allocaBase (.pure pOp args :: rest) env K :=
  wpOpsG_pure (A := arm64V2Arch)

theorem wpOps_undef64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} :
    (∀ₛ v : BitVec 64, wpOps onExit cfg allocaBase rest (.i64 v :: env) K) ⊢
      wpOps onExit cfg allocaBase (.undef64 :: rest) env K :=
  wpOpsG_undef64 (A := arm64V2Arch)

theorem wpOps_load {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w signed out64 bs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.load w signed out64 addrIdx :: rest) env K :=
  wpOpsG_load (A := arm64V2Arch) hlen

theorem wpOps_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2 ∗
      (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2 -∗
        wpOps onExit cfg allocaBase rest
          (.i64 (Arm64.word64OfBytesLE bs2 0) :: .i64 (Arm64.word64OfBytesLE bs1 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadPair64 addrIdx :: rest) env K :=
  wpOpsG_loadPair64 (A := arm64V2Arch) h1 h2

theorem wpOps_loadD {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadD addrIdx :: rest) env K :=
  wpOpsG_loadD (A := arm64V2Arch) hlen

theorem wpOps_loadQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE bs 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadQ addrIdx :: rest) env K :=
  wpOpsG_loadQ (A := arm64V2Arch) hlen

theorem wpOps_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2 ∗
      (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2 -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE bs2 0) ::
           .v128 (Arm64.word128OfBytesLE bs1 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadPairQ addrIdx :: rest) env K :=
  wpOpsG_loadPairQ (A := arm64V2Arch) h1 h2

theorem wpOps_store_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 w.bytes ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_uninit (A := arm64V2Arch)

theorem wpOps_store_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_full (A := arm64V2Arch) hlen

theorem wpOps_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_uninit (A := arm64V2Arch)

theorem wpOps_storePair64_split_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 8 ∗
     ptsToUninit ((envGet env addrIdx).as64 + 8#64) 8 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_split_uninit (A := arm64V2Arch)

theorem wpOps_storePair64_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 8) (h2 : oldBs2.length = 8) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 8#64) .full oldBs2 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_full (A := arm64V2Arch) h1 h2

theorem wpOps_storePairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 32 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_uninit (A := arm64V2Arch)

theorem wpOps_storePairQ_split_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
     ptsToUninit ((envGet env addrIdx).as64 + 16#64) 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_split_uninit (A := arm64V2Arch)

theorem wpOps_storePairQ_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 16) (h2 : oldBs2.length = 16) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 16#64) .full oldBs2 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_full (A := arm64V2Arch) h1 h2

theorem wpOps_storeQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_uninit (A := arm64V2Arch)

theorem wpOps_storeQ_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 16) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_full (A := arm64V2Arch) hlen

theorem wpOps_storeD_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 8 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_uninit (A := arm64V2Arch)

theorem wpOps_storeD_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 8) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_full (A := arm64V2Arch) hlen

theorem wpOps_loadVecN {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {n addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = n * (if q then 16 else 8)) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest ((decodeVecN q n bs).reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadVecN q n addrIdx :: rest) env K :=
  wpOpsG_loadVecN (A := arm64V2Arch) hlen

theorem wpOps_storeVecN_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 (valIdxs.length * (if q then 16 else 8)) ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K :=
  wpOpsG_storeVecN_uninit (A := arm64V2Arch)

theorem wpOps_storeVecN_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = valIdxs.length * (if q then 16 else 8)) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K :=
  wpOpsG_storeVecN_full (A := arm64V2Arch) hlen

theorem wpOps_loadAtomic {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : bs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 bs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadAtomic w out64 addrIdx :: rest) env K :=
  wpOpsG_loadAtomic (A := arm64V2Arch) halign hlen

theorem wpOps_storeAtomic_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (halign : w.isAligned (envGet env addrIdx).as64 = true) :
    (ptsToUninit (envGet env addrIdx).as64 w.bytes ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K :=
  wpOpsG_storeAtomic_uninit (A := arm64V2Arch) halign

theorem wpOps_storeAtomic_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K :=
  wpOpsG_storeAtomic_full (A := arm64V2Arch) halign hlen

theorem wpOps_atomicRmw {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {aop : AtomicRmwOp} {w : MemWidth}
    {out64 : Bool} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full
          (encodeAtomicRmwBytes aop w oldBs (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.atomicRmw aop w out64 addrIdx valIdx :: rest) env K :=
  wpOpsG_atomicRmw (A := arm64V2Arch) halign hlen

theorem wpOps_cas {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool}
    {addrIdx cmpIdx newValIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full
          (encodeCasBytes w oldBs (envGet env cmpIdx) (envGet env newValIdx)) -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.cas w out64 addrIdx cmpIdx newValIdx :: rest) env K :=
  wpOpsG_cas (A := arm64V2Arch) halign hlen

theorem wpOps_stxr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {fuel : Nat} {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗ exclFuel fuel ∗
      ((ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) ∗
        exclFuel fuel -∗
          wpOps onExit cfg allocaBase rest (.i32 0#32 :: env) K) ∧ₛ
       (⌜0 < fuel⌝ -∗
        ptsTo (envGet env addrIdx).as64 .full oldBs ∗ exclFuel (fuel - 1) -∗
          wpOps onExit cfg allocaBase rest (.i32 1#32 :: env) K))) ⊢
    wpOps onExit cfg allocaBase (.stxr w addrIdx valIdx :: rest) env K :=
  wpOpsG_stxr (A := arm64V2Arch) halign hlen

theorem wpOps_call {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {retCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length retCount spec.sig false
      (cfg.symSimdSig sym).1 vretCount = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid retCount vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       wpOps onExit cfg allocaBase rest (retVals.reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs retCount vretCount :: rest) env K :=
  wpOpsG_call (A := arm64V2Arch) spec hchk

theorem wpOps_callIndirect {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {retCount : Nat} {isSret : Bool} {vargCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length retCount spec.sig isSret vargCount vretCount = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid retCount vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       wpOps onExit cfg allocaBase rest (retVals.reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase
      (.callIndirect targetIdx argIdxs retCount isSret vargCount vretCount :: rest) env K :=
  wpOpsG_callIndirect (A := arm64V2Arch) spec hchk hvargs

theorem wpTerm_jump {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {target : BlockId} {argIdxs : List Nat} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp} :
    onJump target (envGetList env argIdxs) ⊢
      wpTerm onExit cfg onJump onRet (.jump target argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_jump (A := arm64V2Arch)

theorem wpTerm_condBr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {c : Cond} {tTarget : BlockId} {tArgs : List Nat} {fTarget : BlockId} {fArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} {P : SepProp}
    (ht : evalCond env c = true → P ⊢ onJump tTarget (envGetList env tArgs))
    (hf : evalCond env c = false → P ⊢ onJump fTarget (envGetList env fArgs)) :
    P ⊢ wpTerm onExit cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs)
      env allocas allocaBase onTailRet :=
  wpTermG_condBr (A := arm64V2Arch) ht hf

theorem wpTerm_ret {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {valIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp} :
    onRet (envGetList env valIdxs) ⊢
      wpTerm onExit cfg onJump onRet (.ret valIdxs) env allocas allocaBase onTailRet :=
  wpTermG_ret (A := arm64V2Arch)

theorem wpTerm_tailCall {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkTailCall sym argIdxs.length
      (cfg.symRetCount sym (spec.sig.retLocs.length - (cfg.symSimdSig sym).2)) spec.sig
      (cfg.symSimdSig sym).1 (cfg.symSimdSig sym).2 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (match allocas with
      | [] => emp
      | _ :: _ => allocasUninit allocaBase allocas 0) ∗
     (∀ₛ retVals : List Val,
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       |==> (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))) ⊢
    wpTerm onExit cfg onJump onRet (.tailCall sym argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_tailCall (A := arm64V2Arch) spec hchk

theorem wpTerm_callNoRet {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec) {R : SepProp}
    (hchk : cfg.checkCall (some sym) argIdxs.length
      (cfg.symRetCount sym (spec.sig.retLocs.length - (cfg.symSimdSig sym).2)) spec.sig
      false (cfg.symSimdSig sym).1 (cfg.symSimdSig sym).2 = true)
    (habs : ∀ retVals : List Val,
      spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) ⊢ ⌜False⌝) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ⊢
    wpTerm onExit cfg onJump onRet (.callNoRet sym argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_callNoRet (A := arm64V2Arch) spec hchk habs

theorem wpTerm_tailCallIndirect {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {targetIdx : VarId} {argIdxs : List VarId} {vargCount vretCount : Nat}
    {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length cfg.retCount spec.sig false vargCount vretCount = true)
    (hvret : vretCount = cfg.vretCount := by rfl)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (match allocas with
      | [] => emp
      | _ :: _ => allocasUninit allocaBase allocas 0) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid cfg.retCount cfg.vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       |==> (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))) ⊢
    wpTerm onExit cfg onJump onRet (.tailCallIndirect targetIdx argIdxs vargCount vretCount)
      env allocas allocaBase onTailRet :=
  wpTermG_tailCallIndirect (A := arm64V2Arch) spec hchk hvret hvargs

theorem wpSwitch_cons {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {P : SepProp}
    (heq : v = k → P ⊢ onJump tgt (envGetList env args))
    (hne : v ≠ k → P ⊢ wpSwitch onJump env v rest) :
    P ⊢ wpSwitch onJump env v ((k, tgt, args) :: rest) :=
  wpSwitchG_cons (L := instIpmLogicAtomSep) heq hne

theorem wpTerm_switch {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    {P : SepProp} (h : P ⊢ wpSwitch onJump env (envGet env scrut).as64 cases) :
    P ⊢ wpTerm onExit cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet :=
  wpTermG_switch (A := arm64V2Arch) h

theorem wpTerm_unreachable {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} :
    ⌜False⌝ ⊢ wpTerm onExit cfg onJump onRet .unreachable env allocas allocaBase onTailRet :=
  wpTermG_unreachable (A := arm64V2Arch)

end VDec.V2
