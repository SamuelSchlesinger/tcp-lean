/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Tactics
public import ProofLib.VDec.V2.WP
public meta import ProofLib.IPM.Engine

/-!
# Architecture-Parametric IPM-Native Tactics for VDec V2 (`ProofLib.VDec.V2.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Public Tactic Surface** (shared across every registered `V2Arch` backend):
  - Entry & control: `v2_start`, `wp_block`, `wp_pure`, `wp_undef`, `wp_step`, `wp_steps`
  - Calls & terminators: `wp_call`, `wp_jump`, `wp_branch`, `wp_switch`, `wp_ret`,
    `wp_ret_raw`, `wp_tail_call`, `wp_call_noret`, `wp_unreachable`
  - Loops: `wp_loop`, `wp_nat_loop`
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM VDec.IR

/-! ## 1. Generic IPM Framing & Call-Continuation Helpers -/

theorem ipm_step_spatialG {Prop_ : Type} [L : IpmLogic Prop_] (name : String)
    {Δp Δs Δs' : Env Prop_} {P R Q G : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hstep : L.Entails (L.sepConj P (L.sepImp R Q)) G)
    (hnext : EnvsEntails Δp (.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_spatial_left hpull L.entails_rfl (EnvsEntails.wand_intro_spatial name hnext))

theorem ipm_step_persG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δp' Δs : Env Prop_} {P Q G : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (hstep : L.Entails (L.sepConj P (L.sepImp P Q)) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_pers_left hpull L.entails_rfl (EnvsEntails.wand_intro_drop hnext))

theorem ipm_step_spatial_pairG {Prop_ : Type} [L : IpmLogic Prop_] (n1 n2 : String)
    {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 R1 R2 Q G : Prop_}
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (hstep : L.Entails (L.sepConj P1 (L.sepConj P2 (L.sepImp (L.sepConj R1 R2) Q))) G)
    (hnext : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    EnvsEntails Δp Δs G := by
  refine EnvsEntails.conseq_goal hstep ?_
  refine EnvsEntails.frame_spatial_left hpull1 L.entails_rfl ?_
  refine EnvsEntails.frame_spatial_left hpull2 L.entails_rfl ?_
  unfold EnvsEntails at hnext ⊢
  rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hnext
  apply L.sepImp_intro
  rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp R1 R2]
  exact hnext

theorem ipm_step_pers_pairG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δp1 Δp2 Δs : Env Prop_} {P1 P2 Q G : Prop_}
    (hpull1 : Δp.interp = L.sepConj P1 Δp1.interp)
    (hpull2 : Δp.interp = L.sepConj P2 Δp2.interp)
    (hstep : L.Entails (L.sepConj P1 (L.sepConj P2 (L.sepImp (L.sepConj P1 P2) Q))) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_pers_left hpull1 L.entails_rfl
      (EnvsEntails.frame_pers_left hpull2 L.entails_rfl (EnvsEntails.wand_intro_drop hnext)))

theorem ipm_step_stxrG {Prop_ : Type} [L : IpmLogic Prop_] (n1 n2 : String)
    {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 R1 R2 Q1 Q2 G : Prop_} {φ : Prop}
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (hstep : L.Entails
      (L.sepConj P1 (L.sepConj P2
        (L.sepAnd (L.sepImp (L.sepConj R1 P2) Q1)
          (L.sepImp (L.pure φ) (L.sepImp (L.sepConj P1 R2) Q2))))) G)
    (hsucc : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 P2)) Q1)
    (hfail : φ → EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 P1)) (.leaf n2 R2)) Q2) :
    EnvsEntails Δp Δs G := by
  refine EnvsEntails.conseq_goal hstep ?_
  refine EnvsEntails.frame_spatial_left hpull1 L.entails_rfl ?_
  refine EnvsEntails.frame_spatial_left hpull2 L.entails_rfl ?_
  unfold EnvsEntails at hsucc hfail ⊢
  refine L.sepAnd_intro ?_ ?_
  · rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hsucc
    apply L.sepImp_intro
    rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp R1 P2]
    exact hsucc
  · apply L.sepImp_intro
    rw [L.sepConj_comm]
    refine L.pure_sepConj_elim_left fun hφ => ?_
    have hf := hfail hφ
    rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hf
    apply L.sepImp_intro
    rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp P1 R2]
    exact hf

theorem ptsToUninit_split3G {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {off len total : Nat} (hbound : off + len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
        (L.sepConj (L.ptsToUninit base off)
          (L.ptsToUninit (base + BitVec.ofNat 64 (off + len)) (total - (off + len))))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun hle => ?_
  have h1 : total = off + (len + (total - (off + len))) := by omega
  have hadd1 := @IpmLogic.ptsToUninit_add Prop_ L base off (len + (total - (off + len))) (by omega)
  have hadd2 := @IpmLogic.ptsToUninit_add Prop_ L (base + BitVec.ofNat 64 off) len (total - (off + len)) (by omega)
  rw [← h1] at hadd1
  rw [hadd1, hadd2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [IpmLogic.sepConj_left_comm (L.ptsToUninit base off) (L.ptsToUninit (base + BitVec.ofNat 64 off) len)]
  exact L.entails_rfl

theorem ptsToUninit_split2_zeroG {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {len total : Nat} (hbound : len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit base len) (L.ptsToUninit (base + BitVec.ofNat 64 len) (total - len))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun _ => ?_
  have h1 : total = len + (total - len) := by omega
  have hadd := @IpmLogic.ptsToUninit_add Prop_ L base len (total - len) (by omega)
  rw [← h1] at hadd
  rw [hadd]
  exact L.entails_rfl

private theorem wpCallContG_0 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepImp (spec.post argVals []) (K env))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _⟩ => ?_
  cases retVals with
  | nil => exact A.logic.entails_rfl
  | cons _ _ => simp at hlen

private theorem wpCallContG_1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 =>
        A.logic.sepImp (spec.post argVals [.gpr r0]) (K (.i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 1 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64⟩ => ?_
  rcases retVals with _ | ⟨v0, _ | _⟩
  · simp at hlen
  · rcases h64 v0 (by simp) with ⟨r0, rfl⟩
    exact A.logic.sepForallT_elim _ r0
  · simp at hlen

private theorem wpCallContG_2 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
        A.logic.sepImp (spec.post argVals [.gpr r0, .gpr r1]) (K (.i64 r1 :: .i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 2 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64⟩ => ?_
  rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h64 v0 (by simp) with ⟨r0, rfl⟩
    rcases h64 v1 (by simp) with ⟨r1, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ r0) (A.logic.sepForallT_elim _ r1)
  · simp at hlen

private theorem wpCallContG_v1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun v0 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.simd v0]) (K (.v128 v0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 1 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | _⟩
  · simp at hlen
  · rcases h128 u0 (by simp) with ⟨v0, rfl⟩
    exact A.logic.sepForallT_elim _ v0
  · simp at hlen

private theorem wpCallContG_v2 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.simd v0, .simd v1]) (K (.v128 v1 :: .v128 v0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 2 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h128 u0 (by simp) with ⟨v0, rfl⟩
    rcases h128 u1 (by simp) with ⟨v1, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ v0) (A.logic.sepForallT_elim _ v1)
  · simp at hlen

private theorem wpCallContG_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.gpr r0, .simd v0]) (K (.v128 v0 :: .i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 1 1 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h64 u0 (by simp) with ⟨r0, rfl⟩
    rcases h128 u1 (by simp) with ⟨v0, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ r0) (A.logic.sepForallT_elim _ v0)
  · simp at hlen

theorem wpOpsG_call_0 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [])
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_0 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 1 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 1 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 2 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 2 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 1 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_v2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 2 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 2 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 1 spec.sig false (A.symSimdSig cfg sym).1 1 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 1 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_callIndirect_0 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [])
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_0 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 1 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 2 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 2 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_v2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 2 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 2 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 1 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpTermG_condBr_ipm {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {c : Cond} {tBid : BlockId} {tArgs : List Nat} {eBid : BlockId} {eArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {Δp Δs : Env Prop_}
    (ht : evalCond env c = true →
      @EnvsEntails Prop_ A.logic Δp Δs (onJump tBid (envGetList env tArgs)))
    (hf : evalCond env c = false →
      @EnvsEntails Prop_ A.logic Δp Δs (onJump eBid (envGetList env eArgs))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTermG A envCtx cfg onJump onRet (.condBr c tBid tArgs eBid eArgs)
        env allocas allocaBase onTailRet) :=
  wpTermG_condBr ht hf

theorem wpTermG_switch_step {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {Δp Δs : Env Prop_}
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (@wpSwitchG Prop_ A.logic onJump env (envGet env scrut).as64 cases)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTermG A envCtx cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet) :=
  @EnvsEntails.conseq_goal Prop_ A.logic _ _ _ _ (wpTermG_switch A.logic.entails_rfl) h

theorem wpSwitchG_cons_ipm {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {Δp Δs : Env Prop_}
    (heq : v = k → EnvsEntails Δp Δs (onJump tgt (envGetList env args)))
    (hne : v ≠ k → EnvsEntails Δp Δs (wpSwitchG onJump env v rest)) :
    EnvsEntails Δp Δs (wpSwitchG onJump env v ((k, tgt, args) :: rest)) :=
  wpSwitchG_cons heq hne

theorem wpSwitchG_nil_ipm {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v : BitVec 64} {Δp Δs : Env Prop_}
    (hfalse : False) :
    EnvsEntails Δp Δs (wpSwitchG onJump env v []) :=
  L.pure_intro hfalse

/-! ### Backwards-Compatible AArch64 Helper Aliases -/

theorem ipm_step_spatial (name : String) {Δp Δs Δs' : Env SepProp} {P R Q G : SepProp}
    (hpull : Δs.interp = P ∗ Δs'.interp) (hstep : (P ∗ (R -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp (.mkNode Δs' (.leaf name R)) Q) : EnvsEntails Δp Δs G :=
  ipm_step_spatialG name hpull hstep hnext

theorem ipm_step_pers {Δp Δp' Δs : Env SepProp} {P Q G : SepProp}
    (hpull : Δp.interp = P ∗ Δp'.interp) (hstep : (P ∗ (P -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs G :=
  ipm_step_persG hpull hstep hnext

theorem ipm_step_spatial_pair (n1 n2 : String) {Δp Δs Δs1 Δs2 : Env SepProp}
    {P1 P2 R1 R2 Q G : SepProp}
    (hpull1 : Δs.interp = P1 ∗ Δs1.interp) (hpull2 : Δs1.interp = P2 ∗ Δs2.interp)
    (hstep : (P1 ∗ P2 ∗ (R1 ∗ R2 -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    EnvsEntails Δp Δs G :=
  ipm_step_spatial_pairG n1 n2 hpull1 hpull2 hstep hnext

theorem ipm_step_pers_pair {Δp Δp1 Δp2 Δs : Env SepProp} {P1 P2 Q G : SepProp}
    (hpull1 : Δp.interp = P1 ∗ Δp1.interp) (hpull2 : Δp.interp = P2 ∗ Δp2.interp)
    (hstep : (P1 ∗ P2 ∗ (P1 ∗ P2 -∗ Q)) ⊢ G) (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  ipm_step_pers_pairG hpull1 hpull2 hstep hnext

theorem ipm_step_stxr (n1 n2 : String) {Δp Δs Δs1 Δs2 : Env SepProp}
    {P1 P2 R1 R2 Q1 Q2 G : SepProp} {φ : Prop}
    (hpull1 : Δs.interp = P1 ∗ Δs1.interp)
    (hpull2 : Δs1.interp = P2 ∗ Δs2.interp)
    (hstep : (P1 ∗ P2 ∗ ((R1 ∗ P2 -∗ Q1) ∧ₛ (⌜φ⌝ -∗ P1 ∗ R2 -∗ Q2))) ⊢ G)
    (hsucc : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 P2)) Q1)
    (hfail : φ → EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 P1)) (.leaf n2 R2)) Q2) :
    EnvsEntails Δp Δs G :=
  ipm_step_stxrG n1 n2 hpull1 hpull2 hstep hsucc hfail

theorem ptsToUninit_split3 {base : BitVec 64} {off len total : Nat} (hbound : off + len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit base off ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + len)) (total - (off + len))) :=
  ptsToUninit_split3G (L := instIpmLogicAtomSep) hbound

theorem ptsToUninit_split2_zero {base : BitVec 64} {len total : Nat} (hbound : len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit base len ∗ ptsToUninit (base + BitVec.ofNat 64 len) (total - len) :=
  ptsToUninit_split2_zeroG (L := instIpmLogicAtomSep) hbound

theorem wpOps_call_0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (spec.post (abiValsOfVals (envGetList env argIdxs)) [] -∗
       wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 0 :: rest) env K :=
  wpOpsG_call_0 (A := arm64V2Arch) spec hchk

theorem wpOps_call_1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] -∗
       wpOps onExit cfg allocaBase rest (.i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 1 0 :: rest) env K :=
  wpOpsG_call_1 (A := arm64V2Arch) spec hchk

theorem wpOps_call_2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 2 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 r1 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1] -∗
       wpOps onExit cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 2 0 :: rest) env K :=
  wpOpsG_call_2 (A := arm64V2Arch) spec hchk

theorem wpOps_call_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 1 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 1 :: rest) env K :=
  wpOpsG_call_v1 (A := arm64V2Arch) spec hchk

theorem wpOps_call_v2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 2 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 v1 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1] -∗
       wpOps onExit cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 2 :: rest) env K :=
  wpOpsG_call_v2 (A := arm64V2Arch) spec hchk

theorem wpOps_call_1_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 1 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ (r0 : BitVec 64) (v0 : BitVec 128),
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 1 1 :: rest) env K :=
  wpOpsG_call_1_v1 (A := arm64V2Arch) spec hchk

theorem wpOps_callIndirect_0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (spec.post (abiValsOfVals (envGetList env argIdxs)) [] -∗
       wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_0 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 1 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] -∗
       wpOps onExit cfg allocaBase rest (.i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_1 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 2 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 r1 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1] -∗
       wpOps onExit cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 2 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_2 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 1 :: rest) env K :=
  wpOpsG_callIndirect_v1 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_v2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 2 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 v1 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1] -∗
       wpOps onExit cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 2 :: rest) env K :=
  wpOpsG_callIndirect_v2 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_1_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 1 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ (r0 : BitVec 64) (v0 : BitVec 128),
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 1 :: rest) env K :=
  wpOpsG_callIndirect_1_v1 (A := arm64V2Arch) spec hchk hvargs

theorem wpTerm_condBr_ipm {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {c : Cond} {tBid : BlockId} {tArgs : List Nat} {eBid : BlockId} {eArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} {Δp Δs : Env SepProp}
    (ht : evalCond env c = true → EnvsEntails Δp Δs (onJump tBid (envGetList env tArgs)))
    (hf : evalCond env c = false → EnvsEntails Δp Δs (onJump eBid (envGetList env eArgs))) :
    EnvsEntails Δp Δs
      (wpTerm onExit cfg onJump onRet (.condBr c tBid tArgs eBid eArgs)
        env allocas allocaBase onTailRet) :=
  wpTermG_condBr_ipm (A := arm64V2Arch) ht hf

theorem wpTerm_switch_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    {Δp Δs : Env SepProp}
    (h : EnvsEntails Δp Δs (wpSwitch onJump env (envGet env scrut).as64 cases)) :
    EnvsEntails Δp Δs
      (wpTerm onExit cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet) :=
  wpTermG_switch_step (A := arm64V2Arch) h

theorem wpSwitch_cons_ipm {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {Δp Δs : Env SepProp}
    (heq : v = k → EnvsEntails Δp Δs (onJump tgt (envGetList env args)))
    (hne : v ≠ k → EnvsEntails Δp Δs (wpSwitch onJump env v rest)) :
    EnvsEntails Δp Δs (wpSwitch onJump env v ((k, tgt, args) :: rest)) :=
  wpSwitchG_cons_ipm heq hne

theorem wpSwitch_nil_ipm {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {Δp Δs : Env SepProp}
    (hfalse : False) :
    EnvsEntails Δp Δs (wpSwitch onJump env v []) :=
  wpSwitchG_nil_ipm hfalse

/-! ### Bit-Vector Normalization Simp Lemmas -/

theorem bv_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl

theorem bv_ofInt_zero :
    BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := rfl

theorem bv_ofInt_one :
    BitVec.ofInt 64 1 = BitVec.ofNat 64 1 := rfl

theorem bv_ofInt_ofNatLit (n : Nat) :
    BitVec.ofInt 64 (OfNat.ofNat (α := Int) n) = BitVec.ofNat 64 n := rfl

theorem bv_add_ofInt_zero (x : BitVec 64) :
    x + BitVec.ofInt 64 0 = x := by simp

theorem bv_add_ofNat_zero (x : BitVec 64) :
    x + BitVec.ofNat 64 0 = x := by simp

theorem bv_add_ofNat_ofNat (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv_trunc8_zext32 (b : BitVec 8) :
    (b.zeroExtend 32).truncate 8 = b := by
  bv_omega

theorem bv_trunc8_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  bv_omega

theorem bv_trunc8_trunc32 (x : BitVec 64) :
    (x.truncate 32).truncate 8 = x.truncate 8 := by
  bv_omega

end VDec.V2

end

public meta section

set_option autoImplicit false

namespace VDec.V2.Tactics

open Lean Meta Elab Tactic
open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.IPM.Engine VDec.IR VDec.V2

/-! ## 2. Multi-Architecture VDec V2 Registry (`V2ArchOps`) -/

/-- Constant-name descriptor registering a `V2Arch` backend (e.g. AArch64 or another ISA) with the
    shared VDec V2 tactic suite (`v2_start`, `wp_steps`, `wp_call`, `wp_tail_call`, ...). -/
structure V2ArchOps where
  archConst           : Name
  propTy              : Name
  fnSpecAtConst       : Name
  callSpecType        : Name
  symAddrConst        : Name
  argsMatchLocsConst  : Name
  matchesValConst     : Name
  allocasUninitConst  : Name
  exclFuelConst       : Name := ``AtomSep.exclFuel
  wpBlockConst?       : Option Name := none
  extraIrSimpConsts   : Array Name
  checkCallSimpConsts : Array Name
  deriving Inhabited

/-- Built-in AArch64 `V2ArchOps` descriptor. -/
def arm64V2ArchOps : V2ArchOps where
  archConst           := ``VDec.V2.arm64V2Arch
  propTy              := ``AtomSep.SepProp
  fnSpecAtConst       := ``AtomSep.ABI.V2.FnSpecAt
  callSpecType        := ``AtomSep.ABI.V2.CallSpec
  symAddrConst        := ``VDec.V2.CallCfg.symAddr
  argsMatchLocsConst  := ``VDec.V2.ArgsMatchLocs
  matchesValConst     := ``AtomSep.ABI.V2.RegLoc.matchesVal
  allocasUninitConst  := ``VDec.IR.allocasUninit
  exclFuelConst       := ``AtomSep.exclFuel
  wpBlockConst?       := some ``VDec.V2.wpBlock
  extraIrSimpConsts   := #[
    ``AtomSep.ABI.V2.CallSig.c, ``AtomSep.ABI.V2.CallSig.sret, ``AtomSep.ABI.V2.CallSig.mixed,
    ``AtomSep.ABI.V2.CallSig.regsOfVals, ``AtomSep.ABI.V2.RegLoc.gprs, ``AtomSep.ABI.V2.RegLoc.simds,
    ``AtomSep.ABI.V2.RegLoc.write, ``AtomSep.ABI.V2.writeGpr8, ``AtomSep.ABI.V2.writeSimd8,
    ``AtomSep.ABI.V2.CallSpec.ofAbiSpec,
    ``AtomSep.ABI.V2.CallSpec.fn0, ``AtomSep.ABI.V2.CallSpec.fn0_void, ``AtomSep.ABI.V2.CallSpec.fn0_pair,
    ``AtomSep.ABI.V2.CallSpec.fn1, ``AtomSep.ABI.V2.CallSpec.fn1_void, ``AtomSep.ABI.V2.CallSpec.fn1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn2, ``AtomSep.ABI.V2.CallSpec.fn2_void, ``AtomSep.ABI.V2.CallSpec.fn2_pair,
    ``AtomSep.ABI.V2.CallSpec.fn3, ``AtomSep.ABI.V2.CallSpec.fn3_void, ``AtomSep.ABI.V2.CallSpec.fn3_pair,
    ``AtomSep.ABI.V2.CallSpec.fn4, ``AtomSep.ABI.V2.CallSpec.fn4_void, ``AtomSep.ABI.V2.CallSpec.fn4_pair,
    ``AtomSep.ABI.V2.CallSpec.fn5, ``AtomSep.ABI.V2.CallSpec.fn5_void,
    ``AtomSep.ABI.V2.CallSpec.fn6, ``AtomSep.ABI.V2.CallSpec.fn6_void,
    ``AtomSep.ABI.V2.CallSpec.fn7, ``AtomSep.ABI.V2.CallSpec.fn7_void,
    ``AtomSep.ABI.V2.CallSpec.fn8, ``AtomSep.ABI.V2.CallSpec.fn8_void,
    ``AtomSep.ABI.V2.CallSpec.sret0, ``AtomSep.ABI.V2.CallSpec.sret1,
    ``AtomSep.ABI.V2.CallSpec.sret2, ``AtomSep.ABI.V2.CallSpec.sret3, ``AtomSep.ABI.V2.CallSpec.sret4,
    ``AtomSep.ABI.V2.CallSpec.fn_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1, ``AtomSep.ABI.V2.CallSpec.fn_x2_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_ret_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_void, ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_void,
    `VDec.V2.CallCfg.ofFn, `VDec.V2.symAddrOfSigs, `VDec.V2.symSigOfSigs,
    `VDec.Lift.symSimdSigOf, `AtomSep.ObjLink.LinkPlacement.targetBase
  ]
  checkCallSimpConsts := #[
    ``VDec.V2.arm64V2Arch, ``VDec.V2.V2Arch.checkCall, ``VDec.V2.V2Arch.checkTailCall,
    ``VDec.V2.V2Arch.symRetCount,
    ``VDec.V2.V2Arch.sigRetCount, ``VDec.V2.V2Arch.retCount,
    ``VDec.V2.V2Arch.vretCount, ``VDec.V2.V2Arch.symSimdSig,
    `VDec.V2.CallCfg.ofFn, `VDec.V2.symSigOfSigs, `VDec.Lift.symSimdSigOf,
    ``VDec.V2.CallCfg.checkCall, ``VDec.V2.CallCfg.checkTailCall, ``VDec.V2.CallCfg.symRetCount,
    ``VDec.V2.CallCfg.vretCount, ``VDec.V2.CallCfg.symSimdSig,
    ``VDec.V2.symSigMatches, ``AtomSep.ABI.V2.CallSig.fitsCall, ``AtomSep.ABI.V2.CallSig.c,
    ``AtomSep.ABI.V2.CallSig.sret, ``AtomSep.ABI.V2.CallSig.mixed,
    ``AtomSep.ABI.V2.RegLoc.gprs, ``AtomSep.ABI.V2.RegLoc.simds,
    ``AtomSep.ABI.V2.GenericCallSpec.sig, ``AtomSep.ABI.V2.CallSpec.ofAbiSpec,
    ``AtomSep.ABI.V2.CallSpec.fn0, ``AtomSep.ABI.V2.CallSpec.fn1,
    ``AtomSep.ABI.V2.CallSpec.fn2, ``AtomSep.ABI.V2.CallSpec.fn3, ``AtomSep.ABI.V2.CallSpec.fn4,
    ``AtomSep.ABI.V2.CallSpec.fn5, ``AtomSep.ABI.V2.CallSpec.fn6, ``AtomSep.ABI.V2.CallSpec.fn7,
    ``AtomSep.ABI.V2.CallSpec.fn8,
    ``AtomSep.ABI.V2.CallSpec.fn0_void, ``AtomSep.ABI.V2.CallSpec.fn1_void,
    ``AtomSep.ABI.V2.CallSpec.fn2_void, ``AtomSep.ABI.V2.CallSpec.fn3_void, ``AtomSep.ABI.V2.CallSpec.fn4_void,
    ``AtomSep.ABI.V2.CallSpec.fn5_void, ``AtomSep.ABI.V2.CallSpec.fn6_void,
    ``AtomSep.ABI.V2.CallSpec.fn7_void, ``AtomSep.ABI.V2.CallSpec.fn8_void,
    ``AtomSep.ABI.V2.CallSpec.fn0_pair, ``AtomSep.ABI.V2.CallSpec.fn1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn2_pair, ``AtomSep.ABI.V2.CallSpec.fn3_pair,
    ``AtomSep.ABI.V2.CallSpec.fn4_pair,
    ``AtomSep.ABI.V2.CallSpec.sret0, ``AtomSep.ABI.V2.CallSpec.sret1,
    ``AtomSep.ABI.V2.CallSpec.sret2, ``AtomSep.ABI.V2.CallSpec.sret3, ``AtomSep.ABI.V2.CallSpec.sret4,
    ``AtomSep.ABI.V2.CallSpec.fn_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1, ``AtomSep.ABI.V2.CallSpec.fn_x2_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_ret_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_void, ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_void
  ]

initialize v2ArchOpsExt : SimplePersistentEnvExtension V2ArchOps (Array V2ArchOps) ←
  registerSimplePersistentEnvExtension {
    name := `v2ArchOpsExt
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[]
    addEntryFn := fun s e => s.push e
  }

/-- Register an additional architecture backend with the shared VDec V2 tactics. -/
def registerV2ArchOps (ops : V2ArchOps) : CoreM Unit :=
  modifyEnv fun env => v2ArchOpsExt.addEntry env ops

/-- Return all registered `V2ArchOps` descriptors (built-in AArch64 first). -/
def getAllV2ArchOps : CoreM (Array V2ArchOps) := do
  let env ← getEnv
  return #[arm64V2ArchOps] ++ v2ArchOpsExt.getState env

/-- Find the `V2ArchOps` descriptor matching `archExpr` or `propTy`. -/
def findV2ArchOps? (archExpr? : Option Expr) (propTy? : Option Expr := none) : MetaM V2ArchOps := do
  let all ← getAllV2ArchOps
  if let some a := archExpr? then
    let a0 := (← instantiateMVars a).cleanupAnnotations
    if let some nm := a0.getAppFn.constName? then
      for ops in all do
        if ops.archConst == nm then return ops
    let aR ← whnfR a0
    if let some nm := aR.getAppFn.constName? then
      for ops in all do
        if ops.archConst == nm then return ops
  if let some p := propTy? then
    let p0 := (← instantiateMVars p).cleanupAnnotations
    if let some nm := p0.getAppFn.constName? then
      for ops in all do
        if ops.propTy == nm then return ops
    let pR ← whnfR p0
    if let some nm := pR.getAppFn.constName? then
      for ops in all do
        if ops.propTy == nm then return ops
  return arm64V2ArchOps

private def archExprFromGoalQ? (Q : Expr) : MetaM (Option Expr) := do
  let Q ← whnfR (← instantiateMVars Q)
  match Q.getAppFnArgs with
  | (``VDec.V2.wpOpsG, args) => return args[1]?
  | (``VDec.V2.wpTermG, args) => return args[1]?
  | (``VDec.V2.wpBlockG, args) => return args[1]?
  | (``VDec.V2.wpOpG, args) => return args[1]?
  | _ => return none

/-! ## 3. Definitional IR State & `Env` Normalization -/

private def irSimpConsts : Array Name := #[
  ``VDec.IR.envGet,
  ``VDec.IR.envGetList,
  ``VDec.IR.evalPureOp,
  ``VDec.IR.evalCond,
  ``VDec.IR.Val.as64,
  ``VDec.IR.Val.as32,
  ``VDec.IR.Val.as128,
  ``VDec.IR.Val.asFlags,
  ``VDec.IR.decodeLoadVal,
  ``VDec.IR.encodeStoreVal,
  ``VDec.IR.decodeUnsigned64,
  ``VDec.IR.encodeAtomicRmwBytes,
  ``VDec.IR.casExpectedVal,
  ``VDec.IR.encodeCasBytes,
  ``Arm64.MemWidth.bytes,
  ``VDec.V2.abiValOfVal,
  ``VDec.V2.abiValsOfVals,
  ``VDec.V2.V2Arch.symAddr,
  ``VDec.V2.V2Arch.retCount,
  ``VDec.V2.V2Arch.vretCount,
  ``VDec.V2.V2Arch.sigRetCount,
  ``VDec.V2.V2Arch.symRetCount,
  ``VDec.V2.V2Arch.symSimdSig,
  ``VDec.V2.V2Arch.checkCall,
  ``AtomSep.ABI.V2.AbiVal.as64,
  ``AtomSep.ABI.V2.AbiVal.as128,
  ``AtomSep.ABI.V2.GenericCallSpec.sig,
  ``AtomSep.ABI.V2.GenericCallSpec.pre,
  ``AtomSep.ABI.V2.GenericCallSpec.post,
  ``AtomSep.ABI.V2.CallSpec.listGetD,
  ``AtomSep.ABI.V2.CallSpec.a64,
  ``AtomSep.ABI.V2.CallSpec.a128,
  ``List.getD,
  ``List.reverse,
  ``List.reverseAux,
  ``List.map
]

private partial def evalNatExpr? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => return some n
  | _ => match e.getAppFnArgs with
    | (``Nat.zero, #[]) => return some 0
    | (``Nat.succ, #[x]) => return (← evalNatExpr? x).map (· + 1)
    | (``OfNat.ofNat, #[_, n, _]) => evalNatExpr? n
    | _ => return none

/-- Reduce `symAddrOfSigs pl symSigs sym` (even when `symSigs` is `myCfg.symSigs` for a concrete
    `FnMachCFG` constant) directly to `pl.symAddr name` / `pl.atomAddr id + off`. -/
private def reduceSymAddr? (e : Expr) : MetaM (Option Expr) := do
  let (pl, symSigs, sym) ← match e.getAppFnArgs with
    | (``VDec.V2.V2Arch.symAddr, #[_, _, cfg, sym])
    | (``VDec.V2.CallCfg.symAddr, #[cfg, sym]) =>
      let cfg ← whnfR cfg
      match cfg.getAppFnArgs with
      | (`VDec.V2.CallCfg.ofFn, #[pl, m, _, _, _]) =>
        Pure.pure (pl, ← mkAppM `VDec.Lift.FnMachCFG.symSigs #[m], sym)
      | (``VDec.V2.CallCfg.mk, args) =>
        if h : 0 < args.size then
          match args[0].getAppFnArgs with
          | (`VDec.V2.symAddrOfSigs, #[pl, symSigs]) => Pure.pure (pl, symSigs, sym)
          | _ => return none
        else
          return none
      | _ => return none
    | (`VDec.V2.symAddrOfSigs, #[pl, symSigs, sym]) =>
      Pure.pure (pl, symSigs, sym)
    | _ => return none
  let some idx ← evalNatExpr? sym | return none
  let mut cur ← whnf symSigs
  for _ in [:idx] do
    match cur.getAppFnArgs with
    | (``List.cons, #[_, _, tail]) => cur ← whnf tail
    | _ => return none
  match cur.getAppFnArgs with
  | (``List.cons, #[_, hd, _]) =>
    let hd ← whnf hd
    match hd.getAppFnArgs with
    | (``Prod.mk, #[_, _, tgt, _]) =>
      let tgt ← whnf tgt
      match tgt.getAppFnArgs with
      | (`AtomSep.ObjLink.TargetRef.sym, #[name, _]) =>
        return some (← mkAppM `AtomSep.ObjLink.LinkPlacement.symAddr #[pl, name])
      | (`AtomSep.ObjLink.TargetRef.atom, #[id, secOff]) =>
        let base ← mkAppM `AtomSep.ObjLink.LinkPlacement.atomAddr #[pl, id]
        let offBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) secOff
        return some (← mkAppM ``HAdd.hAdd #[base, offBv])
      | _ => return none
    | _ => return none
  | _ => return none

/-- Definitionally reduce IR evaluators and list indexing in `e` without unfolding sealed `SepProp`. -/
private partial def dsimpIrExpr (ctx : IpmCtx) (v2Ops : V2ArchOps) (e : Expr) : MetaM Expr := do
  if let some reduced ← reduceSymAddr? e then
    return reduced
  if let some (a, b) := ctx.isSepConj? e then
    return mkApp2 (mkConst ctx.ops.sepConj) (← dsimpIrExpr ctx v2Ops a) (← dsimpIrExpr ctx v2Ops b)
  if let some (a, b) := ctx.isSepAnd? e then
    return mkApp2 (mkConst ctx.ops.sepAnd) (← dsimpIrExpr ctx v2Ops a) (← dsimpIrExpr ctx v2Ops b)
  if let some (a, b) := ctx.isSepOr? e then
    return mkApp2 (mkConst ctx.ops.sepOr) (← dsimpIrExpr ctx v2Ops a) (← dsimpIrExpr ctx v2Ops b)
  if let some (a, b) := ctx.isSepImp? e then
    return mkApp2 (mkConst ctx.ops.sepImp) (← dsimpIrExpr ctx v2Ops a) (← dsimpIrExpr ctx v2Ops b)
  if let some a := ctx.isPers? e then
    return mkApp (mkConst ctx.ops.pers) (← dsimpIrExpr ctx v2Ops a)
  if let some a := ctx.isBupd? e then
    return mkApp (mkConst ctx.ops.bupd) (← dsimpIrExpr ctx v2Ops a)
  if let some p := ctx.isPure? e then
    return mkApp (mkConst ctx.ops.pure) (← dsimpIrExpr ctx v2Ops p)
  if let some (a, dq, bs) := ctx.isPtsTo? e then
    return mkApp3 (mkConst ctx.ops.ptsTo) (← dsimpIrExpr ctx v2Ops a) dq (← dsimpIrExpr ctx v2Ops bs)
  if let some (a, len) := ctx.isPtsToUninit? e then
    return mkApp2 (mkConst ctx.ops.ptsToUninit) (← dsimpIrExpr ctx v2Ops a) (← dsimpIrExpr ctx v2Ops len)
  match e.getAppFnArgs with
  | (``VDec.V2.V2Arch.FnSpecAt, #[_, _, oe, entry, sp]) =>
    return mkApp3 (mkConst v2Ops.fnSpecAtConst) oe (← dsimpIrExpr ctx v2Ops entry) sp
  | (nm, #[oe, entry, sp]) =>
    if nm == v2Ops.fnSpecAtConst then
      return mkApp3 e.getAppFn oe (← dsimpIrExpr ctx v2Ops entry) sp
  | _ => Pure.pure ()
  let mut thms : SimpTheorems := {}
  let env ← getEnv
  for c in irSimpConsts do
    if env.contains c then
      thms ← thms.addDeclToUnfold c
  for c in v2Ops.extraIrSimpConsts do
    if env.contains c then
      thms ← thms.addDeclToUnfold c
  for c in #[``VDec.V2.V2Arch.logic, ``VDec.V2.V2Arch.FnSpecAt,
      ``IpmLogic.sepConj, ``IpmLogic.sepImp, ``IpmLogic.sepAnd, ``IpmLogic.sepOr,
      ``IpmLogic.pers, ``IpmLogic.bupd, ``IpmLogic.pure, ``IpmLogic.emp,
      ``IpmLogic.ptsTo, ``IpmLogic.ptsToUninit,
      ``IpmLogic.sepForallT, ``IpmLogic.sepExistsT, ctx.ops.ipmInst] do
    if env.contains c then
      thms ← thms.addDeclToUnfold c
  let sctx ← Simp.mkContext
    (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (e', _) ← dsimp e sctx
  return e'

/-- Unfold a `@[reducible]` `CallSpec` name `sn` inside `spec.pre`/`spec.post`, keeping `FnSpecAt`
    atoms intact so persistent `FnSpecAt` hypotheses continue matching syntactically. -/
private partial def dsimpWithSpecExpr (ctx : IpmCtx) (v2Ops : V2ArchOps) (sn : Name) (e : Expr) :
    MetaM Expr := do
  if let some (a, b) := ctx.isSepConj? e then
    return mkApp2 (mkConst ctx.ops.sepConj) (← dsimpWithSpecExpr ctx v2Ops sn a) (← dsimpWithSpecExpr ctx v2Ops sn b)
  if let some (a, b) := ctx.isSepImp? e then
    return mkApp2 (mkConst ctx.ops.sepImp) (← dsimpWithSpecExpr ctx v2Ops sn a) (← dsimpWithSpecExpr ctx v2Ops sn b)
  if e.isAppOf v2Ops.fnSpecAtConst || e.isAppOf ``VDec.V2.V2Arch.FnSpecAt then
    return e
  let mut thms : SimpTheorems := {}
  let env ← getEnv
  for c in irSimpConsts do
    if env.contains c then thms ← thms.addDeclToUnfold c
  for c in v2Ops.extraIrSimpConsts do
    if env.contains c then thms ← thms.addDeclToUnfold c
  thms ← thms.addDeclToUnfold sn
  let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
  let (e', _) ← dsimp e sctx
  return e'

/-- Normalize every leaf predicate in an `Env` expression via `dsimpIrExpr`, canonicalizing
    its proposition carrier to `ctx.propTy`. -/
private partial def dsimpIrEnv (ctx : IpmCtx) (v2Ops : V2ArchOps) (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return ctx.mkEnvEmpty
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let p' ← dsimpIrExpr ctx v2Ops p
    return ctx.mkEnvLeaf nameExpr p'
  | (``Env.node, #[_, l, r]) =>
    let l' ← dsimpIrEnv ctx v2Ops l
    let r' ← dsimpIrEnv ctx v2Ops r
    return ctx.mkEnvNode l' r'
  | (``Env.mkNode, #[_, l, r]) =>
    let l' ← dsimpIrEnv ctx v2Ops l
    let r' ← dsimpIrEnv ctx v2Ops r
    return mkApp3 (mkConst ``Env.mkNode) ctx.propTy l' r'
  | _ => dsimpIrExpr ctx v2Ops env

/-- Rewrite `wpBlockG <arch> ...` back to the architecture's concrete `wpBlock` abbreviation when
    registered on `v2Ops`, preserving definitional equality while keeping goals in concrete form. -/
private partial def foldWpBlock (v2Ops : V2ArchOps) (e : Expr) : Expr :=
  match v2Ops.wpBlockConst? with
  | none => e
  | some wpName =>
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (``VDec.V2.wpBlockG, #[_, arch, envCtx, cfg, fn, allocaBase, post, bid, args, tailPost]) =>
        if arch.isAppOf v2Ops.archConst then
          some (mkAppN (mkConst wpName)
            #[envCtx, cfg, fn, allocaBase,
              foldWpBlock v2Ops post, bid, args, foldWpBlock v2Ops tailPost])
        else none
      | _ => none

/-- Normalize the `Δp`, `Δs`, and `wpOpsG`/`wpTermG`/`wpBlockG` goal expression via definitional
    reduction and trivial `+ 0` / `BitVec.ofInt (Int.ofNat _)` normalization. -/
private def dsimpIrGoal (g : MVarId) : TacticM MVarId := do
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return g
    let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
    let Δp' ← dsimpIrEnv ctx v2Ops Δp
    let Δs' ← dsimpIrEnv ctx v2Ops Δs
    let Q' := foldWpBlock v2Ops (unfoldIpmProj ctx (← dsimpIrExpr ctx v2Ops Q))
    let Δp'' ← normEnvExprCtx ctx Δp'
    let Δs'' ← normEnvExprCtx ctx Δs'
    let newTy := ctx.mkEnvsEntails Δp'' Δs'' Q'
    if newTy == ty then
      return g
    g.replaceTargetDefEq newTy
  let gs ← evalTacticAt (← `(tactic|
    try simp only [VDec.V2.bv_ofInt_ofNat, VDec.V2.bv_ofInt_zero, VDec.V2.bv_ofInt_one,
      VDec.V2.bv_ofInt_ofNatLit, VDec.V2.bv_add_ofInt_zero,
      VDec.V2.bv_add_ofNat_zero, VDec.V2.bv_add_ofNat_ofNat,
      VDec.V2.bv_trunc8_zext32, VDec.V2.bv_trunc8_zext64, VDec.V2.bv_trunc8_trunc32,
      AtomSep.word16OfBytesLE_leBytes16, AtomSep.word32OfBytesLE_leBytes32,
      AtomSep.word64OfBytesLE_leBytes64,
      List.headD_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
      VDec.IR.decodeVecN, VDec.IR.decodeVecNAux, VDec.IR.encodeVecN,
      VDec.IR.Val.as128, VDec.IR.Val.as64, VDec.IR.Val.as32,
      Nat.reduceMod, BitVec.zero_or, BitVec.or_zero, BitVec.reduceOfInt])) g
  return gs.headD g

/-- Unpack `args` against concrete `spec.sig.argLocs` and `v2Ops.argsMatchLocsConst` at entry. -/
private def unpackEntryArgs (v2Ops : V2ArchOps) (g : MVarId) (argsName hmatchName : Name) :
    TacticM MVarId := do
  let mut g := g
  let mut curArgsName := argsName
  let mut curHmName := hmatchName
  let argsMatchId := mkIdent v2Ops.argsMatchLocsConst
  let matchesValId := mkIdent v2Ops.matchesValConst
  for idx in [:16] do
    let lookup? ← g.withContext do
      let lctx ← getLCtx
      let some aDecl := lctx.findFromUserName? curArgsName | return none
      let some mDecl := lctx.findFromUserName? curHmName | return none
      return some (aDecl.fvarId, mDecl.fvarId, (← whnf mDecl.type))
    let some (argsFVar, _hmFVar, mTy) := lookup? | break
    let done ← g.withContext do
      match mTy.getAppFnArgs with
      | (nm, #[locs, _]) =>
        if nm != v2Ops.argsMatchLocsConst then return none
        let locs ← whnf locs
        match locs.getAppFnArgs with
        | (``List.nil, _) => return some true
        | (``List.cons, _) => return some false
        | _ => return none
      | _ => return none
    match done with
    | none => break
    | some true =>
      let subs ← g.cases argsFVar #[{ varNames := [] }, { varNames := [] }]
      let #[sNil, sCons] := subs | break
      let gNil ← sNil.mvarId.withContext do
        if let some mDecl := (← getLCtx).findFromUserName? curHmName then
          sNil.mvarId.tryClear mDecl.fvarId
        else
          return sNil.mvarId
      let _ ← evalTacticAt (← `(tactic| contradiction)) sCons.mvarId
      g := gNil
      break
    | some false =>
      let argName := Name.mkSimple s!"a{idx}"
      let restName := Name.mkSimple s!"args{idx}"
      let hm0Name := Name.mkSimple s!"_hm0_{idx}"
      let hmRestName := Name.mkSimple s!"_hmRest{idx}"
      let subs ← g.cases argsFVar
        #[{ varNames := [] }, { varNames := [`_v_tmp, restName] }]
      let #[sNil, sCons] := subs | break
      let _ ← evalTacticAt (← `(tactic| contradiction)) sNil.mvarId
      let vSubs ← sCons.mvarId.withContext do
        let some vDecl := (← getLCtx).findFromUserName? `_v_tmp
          | throwError "unpackEntryArgs: missing `_v_tmp`"
        sCons.mvarId.cases vDecl.fvarId
          #[{ varNames := [argName] }, { varNames := [argName] },
            { varNames := [argName] }, { varNames := [argName] }]
      let mut nextGoal? : Option MVarId := none
      for vs in vSubs do
        let hmSubs ← vs.mvarId.withContext do
          let some mDecl := (← getLCtx).findFromUserName? curHmName
            | throwError "unpackEntryArgs: missing `{curHmName}`"
          vs.mvarId.cases mDecl.fvarId #[{ varNames := [hm0Name, hmRestName] }]
        let #[sAnd] := hmSubs
          | throwError "unpackEntryArgs: unexpected `ArgsMatchLocs` cases result"
        let gsSimp ← evalTacticAt (← `(tactic|
          try dsimp only [$argsMatchId:ident, $matchesValId:ident] at *)) sAnd.mvarId
        let [gSimp] := gsSimp | continue
        let saved ← saveState
        let closed ← try
          let rem ← evalTacticAt (← `(tactic| contradiction)) gSimp
          if rem.isEmpty then
            Pure.pure true
          else
            restoreState saved
            Pure.pure false
        catch _ =>
          restoreState saved
          Pure.pure false
        if closed then
          continue
        let gClean ← gSimp.withContext do
          if let some hm0Decl := (← getLCtx).findFromUserName? hm0Name then
            gSimp.tryClear hm0Decl.fvarId
          else
            return gSimp
        if nextGoal?.isSome then
          throwError "unpackEntryArgs: multiple non-contradictory `Val` branches remained"
        nextGoal? := some gClean
      let some gNext := nextGoal? | break
      g := gNext
      curArgsName := restName
      curHmName := hmRestName
  return g

/-- Solve a `checkCall ... = true` side goal for any registered `V2ArchOps`. -/
private def solveCheckCallGoal (v2Ops : V2ArchOps) (hchkMv : MVarId) : TacticM (List MVarId) := do
  -- First try cheap deterministic tactics.
  let saved ← saveState
  try
    let rem ← evalTacticAt (← `(tactic|
      first
      | assumption
      | (apply VDec.V2.V2Arch.checkCall_to_tail; assumption)
      | (refine VDec.V2.CallCfg.checkTailCall_of_checkCall ?_; assumption)
      | decide
      | rfl
      | (simp [*]; decide))) hchkMv
    if rem.isEmpty then return []
    restoreState saved
  catch _ =>
    restoreState saved
  -- Build simp context with standard `@[simp]` lemmas + registered `checkCallSimpConsts` + local hyps.
  let g1 ← hchkMv.withContext do
    let env ← getEnv
    let mut thms : SimpTheorems ← getSimpTheorems
    for c in v2Ops.checkCallSimpConsts do
      if env.contains c then
        thms ← thms.addDeclToUnfold c
    for c in #[``Bool.and_eq_true, ``Bool.or_eq_true, ``decide_eq_true_eq, ``beq_iff_eq,
        ``List.append_nil, ``List.nil_append] do
      if env.contains c then
        thms ← thms.addConst c
    for ldecl in ← getLCtx do
      if !ldecl.isImplementationDetail then
        if let some _ := ldecl.value? then
          Pure.pure ()
        else
          try thms ← thms.add (.fvar ldecl.fvarId) #[] (mkFVar ldecl.fvarId) catch _ => Pure.pure ()
    let sctx ← Simp.mkContext
      (config := { zetaDelta := true, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (res, _) ← simpGoal hchkMv sctx (simplifyTarget := true)
    match res with
    | none => return none
    | some (_, g') => return some g'
  match g1 with
  | none => return []
  | some g' =>
    evalTacticAt (← `(tactic|
      repeat' (first | apply And.intro | decide | omega | rfl | (left; decide) | (right; omega)))) g'

/-! ## 4. Entry & Basic-Block / Pure Stepping Tactics -/

/-- Core implementation of `v2_start` and `v2_start as pat`. -/
private def v2StartCore (patOpt : Option (TSyntax `ipat)) : TacticM Unit := do
  let g0 ← getMainGoal
  let mut g := g0
  let fnInfo? ← g.withContext do
    let ty := (← whnfR (← instantiateMVars (← g.getType))).consumeMData
    match ty.getAppFnArgs with
    | (``VDec.V2.FnV2Ok, #[_, _, _, fnExpr, specExpr]) =>
      return some (mkConst ``VDec.V2.arm64V2Arch, arm64V2ArchOps, fnExpr, specExpr)
    | (``VDec.V2.FnV2OkG, #[propTy, archExpr, _, _, _, fnExpr, specExpr]) =>
      let v2Ops ← findV2ArchOps? (some archExpr) (some propTy)
      return some (archExpr, v2Ops, fnExpr, specExpr)
    | _ => return none
  let mut v2Ops := arm64V2ArchOps
  let mut specUnfold? : Option Name := none
  if let some (_archExpr, ops, fnExpr, specExpr) := fnInfo? then
    v2Ops := ops
    specUnfold? ← g.withContext do
      match specExpr.getAppFn.constName? with
      | some sn => if (← isReducible sn) then return some sn else return none
      | none => return none
    let (_, g1) ← g.intro `allocaBase
    let (_, g2) ← g1.intro `args
    let (_, g3) ← g2.intro `hab
    let (_, g4) ← g3.intro `hmatch
    let g5 ← unpackEntryArgs v2Ops g4 `args `hmatch
    g ← g5.withContext do
      let proj ← mkAppM ``VDec.IR.IRFn.allocas #[fnExpr]
      let allocasVal ← whnf proj
      let ty5 ← instantiateMVars (← g5.getType)
      let ty5' := ty5.replace fun e => if e == proj then some allocasVal else none
      if ty5' != ty5 then
        g5.replaceTargetDefEq ty5'
      else
        return g5
    if let some sn := specUnfold? then
      g ← g.withContext do
        let mut thms : SimpTheorems := {}
        thms ← thms.addDeclToUnfold sn
        let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
          (simpTheorems := #[thms])
        let ty ← instantiateMVars (← g.getType)
        let (ty', _) ← dsimp ty sctx
        if ty' != ty then g.replaceTargetDefEq ty' else return g
  else
    -- Non-`FnV2OkG` goal (already `P ⊢ wpBlockG ...` or `EnvsEntails ...`): infer `v2Ops` from goal.
    v2Ops ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      if let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? ty then
        findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
      else
        let all ← getAllV2ArchOps
        for ops in all do
          let ipmOps? ← findIpmOpsForProp? (mkConst ops.propTy)
          if let some ipmOps := ipmOps? then
            if ty.isAppOf ipmOps.entails then
              return ops
        return arm64V2ArchOps
  -- Definitionally expand `allocasUninit` / `CallSpec.fn*` / `abiValsOfVals` without unfolding sealed `SepProp`.
  g ← g.withContext do
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    for c in #[v2Ops.allocasUninitConst, ``VDec.IR.allocasUninit, ``VDec.IR.allocasUninitW,
        ``VDec.V2.V2Arch.allocasUninit, ``VDec.V2.V2Arch.logic,
        ``IpmLogic.Entails, ``IpmLogic.sepConj, ``IpmLogic.emp, ``IpmLogic.ptsToUninit,
        ``VDecWorld.sepConj, ``VDecWorld.emp, ``VDecWorld.ptsToUninit,
        ``AtomSep.ABI.V2.GenericCallSpec.pre, ``AtomSep.ABI.V2.GenericCallSpec.post,
        ``AtomSep.ABI.V2.CallSpec.a64, ``AtomSep.ABI.V2.CallSpec.a128, ``AtomSep.ABI.V2.CallSpec.listGetD,
        ``AtomSep.ABI.V2.AbiVal.as64, ``AtomSep.ABI.V2.AbiVal.as128,
        ``VDec.IR.envGetList, ``VDec.IR.envGet, ``VDec.V2.abiValsOfVals, ``VDec.V2.abiValOfVal,
        ``List.map] ++ v2Ops.extraIrSimpConsts do
      if env.contains c then
        thms ← thms.addDeclToUnfold c
    if let some ipmOps ← findIpmOpsForProp? (mkConst v2Ops.propTy) then
      if env.contains ipmOps.ipmInst then
        thms ← thms.addDeclToUnfold ipmOps.ipmInst
    let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms])
    let ty ← instantiateMVars (← g.getType)
    let (ty', _) ← dsimp ty sctx
    if ty' != ty then g.replaceTargetDefEq ty' else return g
  let ipmOps := (← findIpmOpsForProp? (mkConst v2Ops.propTy)).getD atomSepIpmOps
  let sSepEmp := mkIdent ipmOps.sepConjEmpSimp
  let sEmpSep := mkIdent ipmOps.empSepConjSimp
  let gs1 ← evalTacticAt (← `(tactic| try simp only [$sSepEmp:ident, $sEmpSep:ident])) g
  let [g2] := gs1 | replaceMainGoal gs1; return
  let gs2 ← match patOpt with
    | none => evalTacticAt (← `(tactic| iStart)) g2
    | some pat => evalTacticAt (← `(tactic| iStart as $pat:ipat)) g2
  let gs3 ← gs2.mapM dsimpIrGoal
  replaceMainGoal gs3

/-- Enter a `FnV2Ok` / `FnV2OkG` or `P ⊢ wpBlock` goal in IPM mode:
    introduces `allocaBase args hab hmatch`, unpacks entry `args` against `spec.sig.argLocs`,
    expands concrete `allocasUninit`, enters `iStart`, and reduces IR expressions. -/
elab "v2_start" : tactic => v2StartCore none

/-- Enter a `FnV2Ok` / `FnV2OkG` or `P ⊢ wpBlock` goal in IPM mode with explicit `iStart as pat`
    hypothesis naming (e.g., `v2_start as [#hctx [h1 h2]]`). -/
elab "v2_start" " as " pat:ipat : tactic => v2StartCore (some pat)

/-- Resolve the `V2ArchOps` (and its `archConst` identifier) for an IPM or plain `Entails` goal. -/
private def goalV2ArchOps (g : MVarId) : MetaM V2ArchOps := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? ty then
    findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
  else
    let all ← getAllV2ArchOps
    for ops in all do
      if let some ipmOps ← findIpmOpsForProp? (mkConst ops.propTy) then
        if ty.isAppOf ipmOps.entails then
          return ops
    return arm64V2ArchOps

/-- Unfold one `wpBlockG` goal into `wpOpsG` for its current block `bid` via `wpBlockG_step`. -/
elab "wp_block" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpBlockG_step (A := $archId) rfl) ?_)) g
  let [g'] := gs | throwError "wp_block: `fn.blocks[bid]?` did not reduce by `rfl`"
  let g' ← dsimpIrGoal g'
  replaceMainGoal [g']

/-- Step a single `.pure` instruction in `wpOpsG` (unfolding `wpBlockG` first if needed). -/
elab "wp_pure" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let g ← g.withContext do
    let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "wp_pure: expected `EnvsEntails` goal"
    if (← whnfR Q).isAppOf ``VDec.V2.wpBlockG then
      let [g'] ← evalTacticAt (← `(tactic| wp_block)) g | return g
      return g'
    return g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpOpsG_pure (A := $archId)) ?_)) g
  let [g'] := gs | throwError "wp_pure: head op is not `Op.pure`"
  let g' ← dsimpIrGoal g'
  replaceMainGoal [g']

/-- Step `.undef64` by introducing an arbitrary `BitVec 64`. -/
elab "wp_undef" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpOpsG_undef64 (A := $archId)) ?_;
    iIntros _)) g
  let gs' ← gs.mapM dsimpIrGoal
  replaceMainGoal gs'

/-! ## 5. Memory & Pure Step Automation (`wp_step` / `wp_steps`) -/

private def parseEnvAndHeadOp? (Q : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let Q ← whnfR (← instantiateMVars Q)
  match Q.getAppFnArgs with
  | (``VDec.V2.wpOpsG, #[_, arch, envCtx, cfg, allocaBase, ops, env, K]) =>
    let ops ← whnf ops
    match ops.getAppFnArgs with
    | (``List.cons, #[_, op, rest]) =>
      return some (arch, envCtx, cfg, allocaBase, op, rest, env, K)
    | _ => return none
  | _ => return none

/-- Safe address equality check for memory ops: stays at `.reducible` transparency and catches
    recursion-depth / kernel blowups on unrewritten symbolic or negative two's-complement addresses
    so `wp_steps` stops cleanly instead of aborting. -/
private def addrMatches (a b : Expr) : MetaM Bool := do
  try
    if ← atomsMatch a b then return true
    withTransparency .reducible (isDefEq a b)
  catch _ =>
    return false

private def isPtsToUninitMatching? (ctx : IpmCtx) (addr target : Expr) : MetaM (Option Expr) := do
  match ctx.isPtsToUninit? target with
  | some (a, len) =>
    if ← addrMatches a addr then return some len else return none
  | none => return none

private def isPtsToMatching? (ctx : IpmCtx) (addr target : Expr) : MetaM (Option (Expr × Expr)) := do
  match ctx.isPtsTo? target with
  | some (a, dq, bs) =>
    if ← addrMatches a addr then return some (dq, bs) else return none
  | none => return none

private def isExclFuel? (v2Ops : V2ArchOps) (target : Expr) : MetaM (Option Expr) := do
  match target.getAppFnArgs with
  | (nm, #[fuel]) =>
    if nm == v2Ops.exclFuelConst then return some fuel else return none
  | _ => return none

/-- Construct a standard `OfNat.ofNat Nat n` literal (understood by `omega` and `simp`). -/
private def mkOfNat (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) (mkNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkNatLit n))

/-- Solve pure equality/inequality/alignment side goals (`bs.length = w.bytes`, `off + len ≤ total`,
    `((bs.drop off).take len).length = len`, `w.isAligned addr = true`). -/
private def solvePureSideGoal (goalTy : Expr) : TacticM (Option Expr) := do
  let mvar ← mkFreshExprMVar goalTy .syntheticOpaque `hpure
  let saved ← saveState
  try
    let rest ← evalTacticAt (← `(tactic|
      first
      | (with_reducible assumption)
      | (simp only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal, VDec.IR.length_encodeVecN,
          AtomSep.length_leBytes16, AtomSep.length_leBytes32,
          AtomSep.length_leBytes64, AtomSep.length_leBytes128,
          List.length_replicate, List.length_take, List.length_drop, List.length_append,
          List.length_set, List.length_map, List.length_cons, List.length_nil,
          Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false] <;> omega)
      | omega
      | (with_reducible rfl)
      | (simp only [Arm64.MemWidth.isAligned, beq_iff_eq] <;> first | assumption | decide | bv_omega)
      | decide
      | assumption
      | (simp_all only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal, VDec.IR.length_encodeVecN,
          AtomSep.length_leBytes16, AtomSep.length_leBytes32,
          AtomSep.length_leBytes64, AtomSep.length_leBytes128,
          List.length_replicate, List.length_take, List.length_drop, List.length_append,
          List.length_set, List.length_map, List.length_cons, List.length_nil,
          Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false] <;> omega))) mvar.mvarId!
    if rest.isEmpty then
      return some mvar
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

/-- `TacticM` variant of `pullEnvCtxBy?` allowing pure side-goal tactical predicates. -/
private partial def pullEnvTacticCtxBy? (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → TacticM Bool) :
    TacticM (Option (String × Expr × Expr × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if ← pred name p then
      let empEnv := ctx.mkEnvEmpty
      let prf := ctx.mkApp ``Env.pull_leaf #[nameExpr, p]
      return some (name, p, empEnv, prf)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', hl) ← pullEnvTacticCtxBy? ctx l pred then
      if ← isEnvEmpty l' then
        let prf := ctx.mkApp ``Env.pull_node_left_empty #[l, r, p, hl]
        return some (name, p, r, prf)
      else
        let env' := ctx.mkEnvNode l' r
        let prf := ctx.mkApp ``Env.pull_node_left #[l, l', r, p, hl]
        return some (name, p, env', prf)
    else if let some (name, p, r', hr) ← pullEnvTacticCtxBy? ctx r pred then
      if ← isEnvEmpty r' then
        let prf := ctx.mkApp ``Env.pull_node_right_empty #[l, r, p, hr]
        return some (name, p, l, prf)
      else
        let env' := ctx.mkEnvNode l r'
        let prf := ctx.mkApp ``Env.pull_node_right #[l, r, r', p, hr]
        return some (name, p, env', prf)
    else
      return none
  | _ => return none

/-- Try carving `ptsToUninit base total` covering `addr = base + off` when `off` is explicit or `0`. -/
private def tryCarveUninit? (g : MVarId) (addr : Expr) (needBytes : Nat) :
    TacticM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let (base, offNat) : Expr × Nat :=
    match addr.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, b, offExpr]) =>
      match offExpr.getAppFnArgs with
      | (``BitVec.ofNat, #[_, nExpr]) =>
        match nExpr.nat? with
        | some o => (b, o)
        | none => (addr, 0)
      | (``BitVec.ofInt, #[_, iExpr]) =>
        match iExpr.getAppFnArgs with
        | (``Int.ofNat, #[nExpr]) =>
          match nExpr.nat? with
          | some o => (b, o)
          | none => (addr, 0)
        | _ => (addr, 0)
      | _ => (addr, 0)
    | _ => (addr, 0)
  let offExpr := mkOfNat offNat
  let lenExpr := mkOfNat needBytes
  let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
      let some (a, totalExpr) := ctx.isPtsToUninit? p | return false
      if !(← addrMatches a base) then return false
      if offNat == 0 && (← isDefEq (mkOfNat needBytes) totalExpr) then return false
      let boundTy ← mkAppM ``LE.le #[mkOfNat (offNat + needBytes), totalExpr]
      return (← solvePureSideGoal boundTy).isSome) | return none
  let some (a, totalExpr) := ctx.isPtsToUninit? p | return none
  let boundTy ← mkAppM ``LE.le #[mkOfNat (offNat + needBytes), totalExpr]
  let some hbound ← solvePureSideGoal boundTy | return none
  let splitPrf :=
    if offNat == 0 then
      ctx.mkApp ``VDec.V2.ptsToUninit_split2_zeroG #[a, lenExpr, totalExpr, hbound]
    else
      ctx.mkApp ``VDec.V2.ptsToUninit_split3G #[a, offExpr, lenExpr, totalExpr, hbound]
  let splitTy ← inferType splitPrf
  let pDst := splitTy.appArg!
  let tmp ← freshName Δp rem "__carve"
  let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
    #[mkStrLit tmp, Δp, Δs, rem, p, pDst, Q, hpull, splitPrf]
  let [g1] ← g.apply prf | return none
  let sufName ← freshName Δp rem s!"{hName}_suf"
  let gs2 ←
    if offNat == 0 then
      destructSpatialHyp g1 tmp (.conj [.ident (Name.mkSimple hName), .ident (Name.mkSimple sufName)])
    else
      let preName ← freshName Δp rem s!"{hName}_pre"
      destructSpatialHyp g1 tmp (.conj [.ident (Name.mkSimple hName),
        .conj [.ident (Name.mkSimple preName), .ident (Name.mkSimple sufName)]])
  let [g2] := gs2 | return none
  let g2 ← normIpmGoal g2
  return some (← dsimpIrGoal g2)

/-- Pull one `ptsTo addr dq bs` with `bs.length = expectedLen` from `Δs` or `Δp`. -/
private def findPtsToHyp? (ctx : IpmCtx) (Δp Δs addr expectedLen : Expr) :
    TacticM (Option (Bool × String × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
      let some (_, bs) ← isPtsToMatching? ctx addr p | return false
      return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (false, hName, p, rem, hpull, dq, bs, hlen)
  if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δp (fun _ p => do
      let some (_, bs) ← isPtsToMatching? ctx addr p | return false
      return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (true, hName, p, rem, hpull, dq, bs, hlen)
  return none

/-- Extract `(rNew, nextQ)` from a single-resource step lemma type `Entails (P ∗ (rNew -∗ nextQ)) G`. -/
private def extractSingleStepCont (ctx : IpmCtx) (pFallback hstepTy : Expr) : Expr × Expr :=
  match ctx.isEntails? hstepTy with
  | some (lhs, _) =>
    match ctx.isSepConj? lhs with
    | some (_, imp) =>
      match ctx.isSepImp? imp with
      | some (r, nextQ) => (r, nextQ)
      | none => (pFallback, ctx.mkEmp)
    | none => (pFallback, ctx.mkEmp)
  | none => (pFallback, ctx.mkEmp)

/-- Extract `nextQ` from a pair-resource step lemma type `Entails (P1 ∗ P2 ∗ (R1 ∗ R2 -∗ nextQ)) G`. -/
private def extractPairStepNextQ (ctx : IpmCtx) (hstepTy : Expr) : Expr :=
  match ctx.isEntails? hstepTy with
  | some (lhs, _) =>
    match ctx.isSepConj? lhs with
    | some (_, rest) =>
      match ctx.isSepConj? rest with
      | some (_, imp) =>
        match ctx.isSepImp? imp with
        | some (_, nextQ) => nextQ
        | none => ctx.mkEmp
      | none => ctx.mkEmp
    | none => ctx.mkEmp
  | none => ctx.mkEmp

/-- Execute one single-resource read step (`load`, `loadD`, `loadQ`) via `ipm_step_spatialG`/`persG`. -/
private def applySingleLoadStep (g : MVarId) (isPers : Bool) (hName : String)
    (p rem hpull hstep : Expr) : TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let (_, newK) := extractSingleStepCont ctx p (← inferType hstep)
  let prf :=
    if isPers then
      ctx.mkApp ``VDec.V2.ipm_step_persG #[Δp, rem, Δs, p, newK, Q, hpull, hstep]
    else
      ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[mkStrLit hName, Δp, Δs, rem, p, p, newK, Q, hpull, hstep]
  let [g'] ← g.apply prf | return none
  return some [← dsimpIrGoal (← normIpmGoal g')]

/-- Execute one single-resource store step (`store`, `storeQ`) updating `ptsTo` in place. -/
private def applySingleStoreStep (g : MVarId) (hName : String)
    (p rem hpull hstep : Expr) : TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let (rNew, newK) := extractSingleStepCont ctx p (← inferType hstep)
  let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
    #[mkStrLit hName, Δp, Δs, rem, p, rNew, newK, Q, hpull, hstep]
  let [g'] ← g.apply prf | return none
  return some [← dsimpIrGoal (← normIpmGoal g')]

/-- Execute one non-call memory step (`load`, `loadPair64`, `loadD`, `loadQ`,
    `store`, `storePair64`, `storeQ`). Returns `none` if head op is not a supported memory op. -/
private partial def stepMemOp? (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let some (arch, envCtx, cfg, allocaBase, op, rest, env, K) ← parseEnvAndHeadOp? Q | return none
  let v2Ops ← findV2ArchOps? (some arch) (some ctx.propTy)
  let op ← whnf op
  match op.getAppFnArgs with
  | (``VDec.IR.Op.load, #[w, signed, out64, addrIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let some (isPers, hName, p, rem, hpull, dq, bs, hlen) ←
      findPtsToHyp? ctx Δp Δs addr expectedLen | return none
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_load)
      #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, signed, out64, addrIdx, rest, env, K, dq, bs, hlen]
    applySingleLoadStep g isPers hName p rem hpull hstep

  | (``VDec.IR.Op.loadD, #[addrIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let some (isPers, hName, p, rem, hpull, dq, bs, hlen) ←
      findPtsToHyp? ctx Δp Δs addr (mkOfNat 8) | return none
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadD)
      #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq, bs, hlen]
    applySingleLoadStep g isPers hName p rem hpull hstep

  | (``VDec.IR.Op.loadQ, #[addrIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let some (isPers, hName, p, rem, hpull, dq, bs, hlen) ←
      findPtsToHyp? ctx Δp Δs addr (mkOfNat 16) | return none
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadQ)
      #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq, bs, hlen]
    applySingleLoadStep g isPers hName p rem hpull hstep

  | (``VDec.IR.Op.loadPair64, #[addrIdx]) =>
    let addr1 ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let addr2 ← dsimpIrExpr ctx v2Ops
      (← mkAppM ``HAdd.hAdd #[addr1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 8)])
    let len8 := mkOfNat 8
    if let some (n1, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p | return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8)).isSome) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx rem1 (fun _ p => do
          let some (_, bs2) ← isPtsToMatching? ctx addr2 p | return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8)).isSome) then
        let some (dq1, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (dq2, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        if !(← isDefEq dq1 dq2) then return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadPair64)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq1, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, p1, p2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (_, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δp (fun _ p => do
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p | return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8)).isSome) then
      if let some (_, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx Δp (fun _ p => do
          let some (_, bs2) ← isPtsToMatching? ctx addr2 p | return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8)).isSome) then
        let some (dq1, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (dq2, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        if !(← isDefEq dq1 dq2) then return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadPair64)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq1, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_pers_pairG
          #[Δp, rem1, rem2, Δs, p1, p2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    return none

  | (``VDec.IR.Op.loadPairQ, #[addrIdx]) =>
    let addr1 ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let addr2 ← dsimpIrExpr ctx v2Ops
      (← mkAppM ``HAdd.hAdd #[addr1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)])
    let len16 := mkOfNat 16
    if let some (n1, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p | return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16)).isSome) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx rem1 (fun _ p => do
          let some (_, bs2) ← isPtsToMatching? ctx addr2 p | return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16)).isSome) then
        let some (dq1, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (dq2, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        if !(← isDefEq dq1 dq2) then return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadPairQ)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq1, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, p1, p2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (_, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δp (fun _ p => do
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p | return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16)).isSome) then
      if let some (_, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx Δp (fun _ p => do
          let some (_, bs2) ← isPtsToMatching? ctx addr2 p | return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16)).isSome) then
        let some (dq1, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (dq2, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        if !(← isDefEq dq1 dq2) then return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadPairQ)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, rest, env, K, dq1, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_pers_pairG
          #[Δp, rem1, rem2, Δs, p1, p2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    return none

  | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr p | return false
        return (← solvePureSideGoal (← mkEq len expectedLen)).isSome) then
      let p' := mkApp2 (mkConst ctx.ops.ptsToUninit) addr expectedLen
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_store_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, addrIdx, valIdx, rest, env, K]
      if ← isDefEq p p' then
        return ← applySingleStoreStep g hName p rem hpull hstep
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_store_full)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, addrIdx, valIdx, rest, env, K, bs, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some wBytes := expectedLen.nat? then
      if let some gCarved ← tryCarveUninit? g addr wBytes then
        return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let len16 := mkOfNat 16
    if let some (hName, p, rem, hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr p | return false
        isDefEq len len16) then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeQ_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, valIdx, rest, env, K]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) len16)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) len16)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeQ_full)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, valIdx, rest, env, K, bs, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some gCarved ← tryCarveUninit? g addr 16 then
      return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.storePair64, #[addrIdx, val1Idx, val2Idx]) =>
    let addr1 ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let addr2 ← dsimpIrExpr ctx v2Ops
      (← mkAppM ``HAdd.hAdd #[addr1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 8)])
    let len8 := mkOfNat 8
    let len16 := mkOfNat 16
    let mkR12 := do
      let r1 := mkApp3 (mkConst ctx.ops.ptsTo) addr1 (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes64) (mkApp (mkConst ``VDec.IR.Val.as64)
          (mkApp2 (mkConst ``VDec.IR.envGet) env val1Idx)))
      let r2 := mkApp3 (mkConst ctx.ops.ptsTo) addr2 (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes64) (mkApp (mkConst ``VDec.IR.Val.as64)
          (mkApp2 (mkConst ``VDec.IR.envGet) env val2Idx)))
      return (r1, r2)
    if let some (n1, p1, rem1, hpull1) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr1 p | return false
        isDefEq len len8) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvCtxBy? ctx rem1 (fun _ p => do
          let some len ← isPtsToUninitMatching? ctx addr2 p | return false
          isDefEq len len8) then
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePair64_split_uninit)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let (r1, r2) ← mkR12
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (n1, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs1) ← isPtsToMatching? ctx addr1 p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8)).isSome) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx rem1 (fun _ p => do
          let some (dq, bs2) ← isPtsToMatching? ctx addr2 p | return false
          if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8)).isSome) then
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (_, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len8) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len8) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePair64_full)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let (r1, r2) ← mkR12
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (hName, _, _, _) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr1 p | return false
        isDefEq len len16) then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePair64_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K]
      let some (stepLhs, _) := ctx.isEntails? (← inferType hstep) | return none
      let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, stepLhs, hstep]
      let [g1] ← g.apply prf | return none
      let [g2] ← evalTacticAt (← `(tactic| iFrame [$(mkIdent (Name.mkSimple hName))])) g1
        | return none
      let [g3] ← evalTacticAt (← `(tactic| iIntros [h_sp0 h_sp1])) g2
        | return none
      return some [← dsimpIrGoal (← normIpmGoal g3)]
    if let some gCarved ← tryCarveUninit? g addr1 16 then
      return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.storePairQ, #[addrIdx, val1Idx, val2Idx]) =>
    let addr1 ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let addr2 ← dsimpIrExpr ctx v2Ops
      (← mkAppM ``HAdd.hAdd #[addr1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)])
    let len16 := mkOfNat 16
    let len32 := mkOfNat 32
    let mkR12 := do
      let r1 := mkApp3 (mkConst ctx.ops.ptsTo) addr1 (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) (mkApp (mkConst ``VDec.IR.Val.as128)
          (mkApp2 (mkConst ``VDec.IR.envGet) env val1Idx)))
      let r2 := mkApp3 (mkConst ctx.ops.ptsTo) addr2 (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) (mkApp (mkConst ``VDec.IR.Val.as128)
          (mkApp2 (mkConst ``VDec.IR.envGet) env val2Idx)))
      return (r1, r2)
    if let some (n1, p1, rem1, hpull1) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr1 p | return false
        isDefEq len len16) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvCtxBy? ctx rem1 (fun _ p => do
          let some len ← isPtsToUninitMatching? ctx addr2 p | return false
          isDefEq len len16) then
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePairQ_split_uninit)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let (r1, r2) ← mkR12
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (n1, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs1) ← isPtsToMatching? ctx addr1 p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16)).isSome) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvTacticCtxBy? ctx rem1 (fun _ p => do
          let some (dq, bs2) ← isPtsToMatching? ctx addr2 p | return false
          if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
          return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16)).isSome) then
        let some (_, bs1) ← isPtsToMatching? ctx addr1 p1 | return none
        let some (_, bs2) ← isPtsToMatching? ctx addr2 p2 | return none
        let some h1 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs1]) len16) | return none
        let some h2 ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs2]) len16) | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePairQ_full)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, bs1, bs2, h1, h2]
        let newK := extractPairStepNextQ ctx (← inferType hstep)
        let (r1, r2) ← mkR12
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep]
        let [g'] ← g.apply prf | return none
        return some [← dsimpIrGoal (← normIpmGoal g')]
    if let some (hName, _, _, _) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr1 p | return false
        isDefEq len len32) then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storePairQ_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K]
      let some (stepLhs, _) := ctx.isEntails? (← inferType hstep) | return none
      let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, stepLhs, hstep]
      let [g1] ← g.apply prf | return none
      let [g2] ← evalTacticAt (← `(tactic| iFrame [$(mkIdent (Name.mkSimple hName))])) g1
        | return none
      let [g3] ← evalTacticAt (← `(tactic| iIntros [h_spq0 h_spq1])) g2
        | return none
      return some [← dsimpIrGoal (← normIpmGoal g3)]
    if let some gCarved ← tryCarveUninit? g addr1 32 then
      return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.storeD, #[addrIdx, valIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let len8 := mkOfNat 8
    if let some (hName, p, rem, hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr p | return false
        isDefEq len len8) then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeD_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, valIdx, rest, env, K]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) len8)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) len8)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeD_full)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, addrIdx, valIdx, rest, env, K, bs, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some gCarved ← tryCarveUninit? g addr 8 then
      return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.loadVecN, #[q, n, addrIdx]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let elemSize ← mkAppM ``ite #[← mkEq q (mkConst ``Bool.true), mkOfNat 16, mkOfNat 8]
    let totalRaw ← mkAppM ``HMul.hMul #[n, elemSize]
    let expectedLen ← whnf totalRaw
    let some (isPers, hName, p, rem, hpull, dq, bs, hlen) ←
      findPtsToHyp? ctx Δp Δs addr expectedLen | return none
    let hlenTy ← mkEq (← mkAppM ``List.length #[bs]) totalRaw
    let some hlenExact ← solvePureSideGoal hlenTy | return none
    let _ := hlen
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadVecN)
      #[ctx.propTy, arch, envCtx, cfg, allocaBase, q, n, addrIdx, rest, env, K, dq, bs, hlenExact]
    let some gs1 ← applySingleLoadStep g isPers hName p rem hpull hstep | return none
    let gs' ← gs1.mapM fun g1 => do
      let gs ← evalTacticAt (← `(tactic|
        try simp only [VDec.IR.decodeVecN, VDec.IR.decodeVecNAux, List.reverse, List.reverseAux,
          List.cons_append, List.nil_append, ite_true, ite_false, Bool.true_eq_false,
          Nat.zero_add, Nat.add_zero])) g1
      return gs.headD g1
    return some gs'

  | (``VDec.IR.Op.storeVecN, #[q, addrIdx, valIdxs]) =>
    let addr ← dsimpIrExpr ctx v2Ops
      (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
    let nExpr ← mkAppM ``List.length #[valIdxs]
    let elemSize ← mkAppM ``ite #[← mkEq q (mkConst ``Bool.true), mkOfNat 16, mkOfNat 8]
    let totalRaw ← mkAppM ``HMul.hMul #[nExpr, elemSize]
    let expectedLen ← whnf totalRaw
    if let some (hName, p, rem, hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr p | return false
        isDefEq len expectedLen) then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeVecN_uninit)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, q, addrIdx, valIdxs, rest, env, K]
      let some gs1 ← applySingleStoreStep g hName p rem hpull hstep | return none
      let gs' ← gs1.mapM fun g1 => do
        let gs ← evalTacticAt (← `(tactic|
          try simp only [VDec.IR.encodeVecN, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.append_nil, ite_true, ite_false, Bool.true_eq_false])) g1
        return gs.headD g1
      return some gs'
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) totalRaw)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) totalRaw)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeVecN_full)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, q, addrIdx, valIdxs, rest, env, K, bs, hlen]
      let some gs1 ← applySingleStoreStep g hName p rem hpull hstep | return none
      let gs' ← gs1.mapM fun g1 => do
        let gs ← evalTacticAt (← `(tactic|
          try simp only [VDec.IR.encodeVecN, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.append_nil, ite_true, ite_false, Bool.true_eq_false])) g1
        return gs.headD g1
      return some gs'
    if let some totalNat ← evalNatExpr? expectedLen then
      if let some gCarved ← tryCarveUninit? g addr totalNat then
        return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.loadAtomic, #[w, out64, addrIdx]) =>
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let addr ← dsimpIrExpr ctx v2Ops rawAddr
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let alignTy ← mkEq (mkApp2 (mkConst ``Arm64.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
    let some halign ← solvePureSideGoal alignTy | return none
    let some (isPers, hName, p, rem, hpull, dq, bs, hlen) ←
      findPtsToHyp? ctx Δp Δs addr expectedLen | return none
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadAtomic)
      #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, out64, addrIdx, rest, env, K, dq, bs, halign, hlen]
    applySingleLoadStep g isPers hName p rem hpull hstep

  | (``VDec.IR.Op.storeAtomic, #[w, addrIdx, valIdx]) =>
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let addr ← dsimpIrExpr ctx v2Ops rawAddr
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let alignTy ← mkEq (mkApp2 (mkConst ``Arm64.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
    let some halign ← solvePureSideGoal alignTy | return none
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some len ← isPtsToUninitMatching? ctx addr p | return false
        return (← solvePureSideGoal (← mkEq len expectedLen)).isSome) then
      let p' := mkApp2 (mkConst ctx.ops.ptsToUninit) addr expectedLen
      if ← isDefEq p p' then
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeAtomic_uninit)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, addrIdx, valIdx, rest, env, K, halign]
        return ← applySingleStoreStep g hName p rem hpull hstep
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeAtomic_full)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, addrIdx, valIdx, rest, env, K, bs, halign, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    if let some wBytes := expectedLen.nat? then
      if let some gCarved ← tryCarveUninit? g addr wBytes then
        return ← stepMemOp? gCarved
    return none

  | (``VDec.IR.Op.atomicRmw, #[aop, w, out64, addrIdx, valIdx]) =>
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let addr ← dsimpIrExpr ctx v2Ops rawAddr
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let alignTy ← mkEq (mkApp2 (mkConst ``Arm64.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
    let some halign ← solvePureSideGoal alignTy | return none
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_atomicRmw)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, aop, w, out64, addrIdx, valIdx, rest, env, K, bs, halign, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    return none

  | (``VDec.IR.Op.cas, #[w, out64, addrIdx, cmpIdx, newValIdx]) =>
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let addr ← dsimpIrExpr ctx v2Ops rawAddr
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let alignTy ← mkEq (mkApp2 (mkConst ``Arm64.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
    let some halign ← solvePureSideGoal alignTy | return none
    if let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
      let some (_, bs) ← isPtsToMatching? ctx addr p | return none
      let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
        | return none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_cas)
        #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, out64, addrIdx, cmpIdx, newValIdx, rest, env, K, bs, halign, hlen]
      return ← applySingleStoreStep g hName p rem hpull hstep
    return none

  | (``VDec.IR.Op.stxr, #[w, addrIdx, valIdx]) =>
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let addr ← dsimpIrExpr ctx v2Ops rawAddr
    let expectedLen ← dsimpIrExpr ctx v2Ops (mkApp (mkConst ``Arm64.MemWidth.bytes) w)
    let alignTy ← mkEq (mkApp2 (mkConst ``Arm64.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
    let some halign ← solvePureSideGoal alignTy | return none
    if let some (n1, p1, rem1, hpull1) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
        let some (dq, bs) ← isPtsToMatching? ctx addr p | return false
        if !(← isDefEq dq (mkConst ``Dfrac.full)) then return false
        return (← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)).isSome) then
      if let some (n2, p2, rem2, hpull2) ← pullEnvCtxBy? ctx rem1 (fun _ p => do
          return (← isExclFuel? v2Ops p).isSome) then
        let some (_, bs) ← isPtsToMatching? ctx addr p1 | return none
        let some fuel ← isExclFuel? v2Ops p2 | return none
        let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
          | return none
        let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_stxr)
          #[ctx.propTy, arch, envCtx, cfg, allocaBase, w, addrIdx, valIdx, rest, env, K, fuel, bs, halign, hlen]
        let hstepTy ← inferType hstep
        let some (lhs, _) := ctx.isEntails? hstepTy | return none
        let some (_, rhs1) := ctx.isSepConj? lhs | return none
        let some (_, branches) := ctx.isSepConj? rhs1 | return none
        let some (brSucc, brFail) := ctx.isSepAnd? branches | return none
        let some (succPre, qSucc) := ctx.isSepImp? brSucc | return none
        let some (r1, _) := ctx.isSepConj? succPre | return none
        let some (pureGuard, failBody) := ctx.isSepImp? brFail | return none
        let some phi := ctx.isPure? pureGuard | return none
        let some (failPre, qFail) := ctx.isSepImp? failBody | return none
        let some (_, r2) := ctx.isSepConj? failPre | return none
        let r1 ← dsimpIrExpr ctx v2Ops r1
        let prf := ctx.mkApp ``VDec.V2.ipm_step_stxrG
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, qSucc, qFail, Q, phi,
            hpull1, hpull2, hstep]
        let [gSucc, gFail] ← g.apply prf | return none
        let gSucc' ← dsimpIrGoal (← normIpmGoal gSucc)
        return some [gSucc', gFail]
    return none

  | _ => return none

/-- Single deterministic non-call step: unfolds `wpBlockG`, transitions `wpOpsG [] -> wpTermG`,
    evaluates `.pure` / `.undef64`, or steps any matching memory instruction (`load*` / `store*`). -/
elab "wp_step" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let Q ← g.withContext do
    let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "wp_step: expected `EnvsEntails` goal"
    whnfR Q
  if Q.isAppOf ``VDec.V2.wpBlockG then
    evalTactic (← `(tactic| wp_block))
    return
  match Q.getAppFnArgs with
  | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
    let ops ← g.withContext do whnf ops
    match ops.getAppFnArgs with
    | (``List.nil, _) =>
      let archId := mkIdent (← goalV2ArchOps g).archConst
      let gs ← evalTacticAt (← `(tactic|
        refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
          (VDec.V2.wpOpsG_nil (A := $archId)) ?_)) g
      replaceMainGoal (← gs.mapM dsimpIrGoal)
    | (``List.cons, #[_, op, _]) =>
      let op ← g.withContext do whnf op
      match op.getAppFnArgs with
      | (``VDec.IR.Op.pure, _) =>
        evalTactic (← `(tactic| wp_pure))
      | (``VDec.IR.Op.undef64, _) =>
        evalTactic (← `(tactic| wp_undef))
      | _ =>
        if let some gs ← stepMemOp? g then
          replaceMainGoal gs
        else
          throwError "wp_step: could not step operation `{op}` (check ownership in context)"
    | _ => throwError "wp_step: `ops` list in `wpOpsG` is not concrete"
  | _ => throwError "wp_step: expected `wpBlock` or `wpOps` goal, got `{Q}`"

/-- Repeat `wp_step` until reaching a call (`.call` / `.callIndirect`) or `wpTerm` terminator. -/
elab "wp_steps" : tactic => do
  evalTactic (← `(tactic| repeat wp_step))

/-! ## 6. Call, Branch, Switch, Tail-Call, Return, & Loop Tactics -/

/-- Scan `Δp` then `Δs` for `v2Ops.fnSpecAtConst _ tgt spec` where `tgt` matches `targetExpr`. -/
private def findFnSpecInCtx? (ctx : IpmCtx) (v2Ops : V2ArchOps) (Δp Δs targetExpr : Expr) :
    MetaM (Option Expr) := do
  let pred (_ : String) (p : Expr) : MetaM Bool := do
    match p.getAppFnArgs with
    | (nm, #[_, tgt, _]) =>
      if nm == v2Ops.fnSpecAtConst then atomsMatch tgt targetExpr else return false
    | _ => return false
  if let some (_, p, _, _) ← pullEnvCtxBy? ctx Δp pred then
    return p.getAppArgs[2]?
  if let some (_, p, _, _) ← pullEnvCtxBy? ctx Δs pred then
    return p.getAppArgs[2]?
  return none

private def wpCallCore (specOpt : Option (TSyntax `term)) : TacticM Unit := do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let (v2Ops, specExpr, retCount?, vretCount?) ← g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "wp_call: expected `EnvsEntails` goal"
    let some (arch, _, cfg, _, op, _, env, _) ← parseEnvAndHeadOp? Q
      | throwError "wp_call: expected `wpOps` with head operation"
    let v2Ops ← findV2ArchOps? (some arch) (some ctx.propTy)
    let op ← whnf op
    let (targetExpr, retCountExpr, vretCountExpr) ← match op.getAppFnArgs with
      | (``VDec.IR.Op.call, #[sym, _, rc, vrc]) =>
        Pure.pure (← dsimpIrExpr ctx v2Ops (mkApp2 (mkConst v2Ops.symAddrConst) cfg sym), rc, vrc)
      | (``VDec.IR.Op.callIndirect, #[tgtIdx, _, rc, _, _, vrc]) =>
        Pure.pure (← dsimpIrExpr ctx v2Ops
          (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx)), rc, vrc)
      | _ => throwError "wp_call: head op is neither `Op.call` nor `Op.callIndirect`"
    let specVal ← match specOpt with
      | some stx => elabTerm stx (some (mkConst v2Ops.callSpecType))
      | none =>
        let some sp ← findFnSpecInCtx? ctx v2Ops Δp Δs targetExpr
          | throwError "wp_call: no matching `FnSpecAt` found for `{targetExpr}`; pass `wp_call <spec>`"
        Pure.pure sp
    return (v2Ops, specVal, ← evalNatExpr? retCountExpr, ← evalNatExpr? vretCountExpr)
  let gs ← g.withContext do
    let some (ctx, Δp, Δs, goalQ) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "wp_call: lost goal"
    let some (arch, _, _, _, op, _, _, _) ← parseEnvAndHeadOp? goalQ
      | throwError "wp_call: lost op"
    let op ← whnf op
    let isInd := op.isAppOf ``VDec.IR.Op.callIndirect
    let hstepLem := match isInd, retCount?, vretCount? with
      | false, some 0, some 0 => ``VDec.V2.wpOpsG_call_0
      | false, some 1, some 0 => ``VDec.V2.wpOpsG_call_1
      | false, some 2, some 0 => ``VDec.V2.wpOpsG_call_2
      | false, some 0, some 1 => ``VDec.V2.wpOpsG_call_v1
      | false, some 0, some 2 => ``VDec.V2.wpOpsG_call_v2
      | false, some 1, some 1 => ``VDec.V2.wpOpsG_call_1_v1
      | false, _,      _      => ``VDec.V2.wpOpsG_call
      | true,  some 0, some 0 => ``VDec.V2.wpOpsG_callIndirect_0
      | true,  some 1, some 0 => ``VDec.V2.wpOpsG_callIndirect_1
      | true,  some 2, some 0 => ``VDec.V2.wpOpsG_callIndirect_2
      | true,  some 0, some 1 => ``VDec.V2.wpOpsG_callIndirect_v1
      | true,  some 0, some 2 => ``VDec.V2.wpOpsG_callIndirect_v2
      | true,  some 1, some 1 => ``VDec.V2.wpOpsG_callIndirect_1_v1
      | true,  _,      _      => ``VDec.V2.wpOpsG_callIndirect
    let lemExpr ← mkConstWithFreshMVarLevels hstepLem
    let (mvs, _, _) ← forallMetaTelescope (← inferType lemExpr)
    let tailCount := if isInd then 3 else 2
    if mvs.size < 2 + tailCount then
      throwError "wp_call: unexpected arity of `{hstepLem}`"
    let _ ← isDefEq mvs[0]! ctx.propTy
    let _ ← isDefEq mvs[1]! arch
    let specMv := mvs[mvs.size - tailCount]!
    if !(← isDefEq specExpr specMv) then
      throwError "wp_call: specification `{specExpr}` has wrong type"
    let hchkMv := mvs[mvs.size - (if isInd then 2 else 1)]!.mvarId!
    let hvargsMv? := if isInd then some mvs[mvs.size - 1]!.mvarId! else none
    let stepApp ← instantiateMVars (mkAppN lemExpr mvs)
    let stepTy ← inferType stepApp
    let some (stepQ', stepGoalQ) := ctx.isEntails? stepTy
      | throwError "wp_call: unexpected step lemma type `{stepTy}`"
    if !(← isDefEq stepGoalQ goalQ) then
      throwError "wp_call: step lemma `{hstepLem}` conclusion `{stepGoalQ}` does not match goal `{goalQ}`"
    let stepApp ← instantiateMVars stepApp
    let stepQ' ← instantiateMVars stepQ'
    let hgTy := ctx.mkEnvsEntails Δp Δs stepQ'
    let hgMv ← mkFreshExprMVar hgTy
    let conseqPrf := ctx.mkApp ``AtomSep.IPM.EnvsEntails.conseq_goal
      #[Δp, Δs, goalQ, stepQ', stepApp, hgMv]
    let _ ← g.apply conseqPrf
    let remChk ← solveCheckCallGoal v2Ops hchkMv
    let remVargs ← match hvargsMv? with
      | none => Pure.pure []
      | some mv =>
        evalTacticAt (← `(tactic|
          first
          | trivial
          | simp [VDec.V2.callVArgsValid, VDec.IR.envGetList, VDec.IR.envGet])) mv
    return remChk ++ remVargs ++ [hgMv.mvarId!]
  let specReduce? ← match specExpr.getAppFn.constName? with
    | some sn => if (← isReducible sn) then Pure.pure (some sn) else Pure.pure none
    | none => Pure.pure none
  let dsimpWithSpec (sg : MVarId) : TacticM MVarId := do
    let sg ← dsimpIrGoal sg
    if let some sn := specReduce? then
      sg.withContext do
        let ty ← instantiateMVars (← sg.getType)
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return sg
        let Q' ← dsimpWithSpecExpr ctx v2Ops sn Q
        if Q' == Q then return sg
        sg.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q')
    else
      return sg
  let mut outGoals : List MVarId := []
  let frameIfClosed (sg : MVarId) : TacticM (List MVarId) := do
    let sg0 ← dsimpIrGoal sg
    let gs1 ← evalTacticAt (← `(tactic| try iFrame!)) sg0
    let mut res : List MVarId := []
    for g1 in gs1 do
      let g1' ← dsimpWithSpec g1
      let gs2 ← evalTacticAt (← `(tactic| try iFrame!)) g1'
      res := res ++ gs2
    return res
  let introCont (cg : MVarId) : TacticM (List MVarId) := do
    let pats : List AtomSep.IPM.IPat := match retCount?, vretCount? with
      | some 0, some 0 => [.ident `hCallPost]
      | some 1, some 0 => [.ident `r0, .ident `hCallPost]
      | some 2, some 0 => [.ident `r0, .ident `r1, .ident `hCallPost]
      | some 0, some 1 => [.ident `v0, .ident `hCallPost]
      | some 0, some 2 => [.ident `v0, .ident `v1, .ident `hCallPost]
      | some 1, some 1 => [.ident `r0, .ident `v0, .ident `hCallPost]
      | _,      _      => [.ident `retVals, .pure `hRetShape, .ident `hCallPost]
    let mut gs := [cg]
    for pat in pats do
      gs ← gs.flatMapM fun s => AtomSep.IPM.introOnePat s pat
    gs.mapM dsimpWithSpec
  for sub in gs do
    let framed ← frameIfClosed sub
    for s in framed do
      let s ← dsimpIrGoal s
      let isCont ← s.withContext do
        let some (ctx, _, _, fq) ← parseEnvsEntailsCtx? (← s.getType) | return false
        let fq ← whnfR fq
        return (ctx.isSepImp? fq).isSome || (ctx.isSepForall? fq).isSome
      if isCont then
        outGoals := outGoals ++ (← introCont s)
      else
        outGoals := outGoals ++ [s]
  replaceMainGoal outGoals

/-- Step `.call` or `.callIndirect` using an explicit `spec`. -/
syntax (name := wpCallSpecStx) "wp_call " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_call $spec:term) => wpCallCore (some spec)

/-- Step `.call` or `.callIndirect`, automatically finding `FnSpecAt` in the IPM context. -/
elab "wp_call" : tactic => wpCallCore none

private def ensureWpTerm : TacticM Unit := do
  for _ in [:2] do
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let Q ← g.withContext do
      let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType) | return mkConst `Unit
      whnfR Q
    if Q.isAppOf ``VDec.V2.wpBlockG then
      evalTactic (← `(tactic| wp_block))
    else
      match Q.getAppFnArgs with
      | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
        let ops ← g.withContext do whnf ops
        if ops.isAppOf ``List.nil then
          evalTactic (← `(tactic| wp_step))
        else
          break
      | _ => break

/-- Step `Term.jump` into its target block `wpBlockG`. -/
elab "wp_jump" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_jump (A := $archId)) ?_)) g
  replaceMainGoal (← gs.mapM dsimpIrGoal)

/-- Step `Term.condBr` into two branches with explicit pure condition hypotheses (`intro heq`). -/
elab "wp_branch" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← dsimpIrGoal (← normIpmGoal g)
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine VDec.V2.wpTermG_condBr_ipm (A := $archId) ?_ ?_)) g
  replaceMainGoal (← gs.mapM dsimpIrGoal)

/-- Step `Term.condBr` into two branches, automatically introducing `hbr`, simplifying
    `evalCond` / `Val.as*` in `hbr`, and running `dsimpIrGoal` on the resulting `EnvsEntails`
    target (reducing `envGetList` / `envGet` in branch arguments). -/
elab "wp_branch" hbr:ident : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← dsimpIrGoal (← normIpmGoal g)
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine VDec.V2.wpTermG_condBr_ipm (A := $archId) ?_ ?_)) g
  let mut out : List MVarId := []
  for sub in gs do
    let (_, sub1) ← sub.intro hbr.getId
    let hbrStx := mkIdent hbr.getId
    let res ← evalTacticAt (← `(tactic|
      try simp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as32,
        VDec.IR.Val.as128, VDec.IR.Val.asFlags] at $hbrStx:ident)) sub1
    for s in res do
      out := out ++ [← dsimpIrGoal s]
  replaceMainGoal out

private partial def expandSwitchArms (g : MVarId) : TacticM (List MVarId) := do
  let isForall ← g.withContext do
    return (← whnf (← g.getType)).isForall
  if isForall then
    let (fv, gBody) ← g.intro `hSwCond
    let gs ← expandSwitchArms gBody
    gs.mapM fun sg => do
      let (_, sg') ← sg.revert #[fv]
      return sg'
  else
    let g ← dsimpIrGoal (← normIpmGoal g)
    let saved ← saveState
    try
      let archId := mkIdent (← goalV2ArchOps g).archConst
      let [armEq, armNe] ← evalTacticAt
          (← `(tactic| refine VDec.V2.wpSwitchG_cons_ipm (L := ($archId).logic) ?_ ?_)) g
        | restoreState saved; return [g]
      let restArms ← expandSwitchArms armNe
      return armEq :: restArms
    catch _ =>
      restoreState saved
      let closedPrf? ← g.withContext do
        try
          let falseMv ← mkFreshExprMVar (mkConst ``False)
          falseMv.mvarId!.contradiction
          let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
          let Q ← whnfR Q
          let (``VDec.V2.wpSwitchG, #[_, _, onJump, env, v, cases]) := Q.getAppFnArgs | return none
          if !((← whnf cases).isAppOf ``List.nil) then return none
          return some (ctx.mkApp ``VDec.V2.wpSwitchG_nil_ipm
            #[onJump, env, v, Δp, Δs, falseMv])
        catch _ =>
          return none
      if let some prf := closedPrf? then
        g.assign prf
        return []
      restoreState saved
      return [g]

/-- Step `Term.switch` across all jump-table arms (`wpSwitchG_cons_ipm` + `wpSwitchG_nil_ipm`). -/
elab "wp_switch" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← dsimpIrGoal (← normIpmGoal g)
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs1 ← evalTacticAt (← `(tactic| refine VDec.V2.wpTermG_switch_step (A := $archId) ?_)) g
  let gs2 ← gs1.flatMapM expandSwitchArms
  replaceMainGoal (← gs2.mapM dsimpIrGoal)

/-- Step `Term.ret` into the postcondition without running `iFrame!`. -/
elab "wp_ret_raw" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_ret (A := $archId)) ?_)) g
  replaceMainGoal (← gs.mapM dsimpIrGoal)

/-- Step `Term.ret` into the postcondition and attempt automatic `iFrame!`. -/
elab "wp_ret" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_ret (A := $archId)) ?_)) g
  let mut out : List MVarId := []
  for sub in gs do
    let sub ← dsimpIrGoal sub
    let res ← evalTacticAt (← `(tactic| try iFrame!)) sub
    out := out ++ res
  replaceMainGoal out

/-- Step `Term.tailCall` or `Term.tailCallIndirect` using an explicit `spec`. -/
syntax (name := wpTailCallStx) "wp_tail_call " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_tail_call $spec:term) => do
    ensureWpTerm
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let g ← normIpmGoal g
    let (ctx, v2Ops, isIndirect) ← g.withContext do
      let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "wp_tail_call: expected `EnvsEntails` goal"
      let Q ← whnfR Q
      let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
      let isInd ← match Q.getAppFnArgs with
        | (``VDec.V2.wpTermG, args) =>
          if h : 6 < args.size then
            let t ← whnf args[6]
            Pure.pure (t.isAppOf ``VDec.IR.Term.tailCallIndirect)
          else Pure.pure false
        | _ => Pure.pure false
      return (ctx, v2Ops, isInd)
    let archId := mkIdent v2Ops.archConst
    let gs0 ←
      if isIndirect then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpTermG_tailCallIndirect (A := $archId) $spec ?_
              (by first | rfl | decide | omega)
              (by first | trivial | simp [VDec.V2.callVArgsValid, VDec.IR.envGetList, VDec.IR.envGet]))
            ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpTermG_tailCall (A := $archId) $spec ?_) ?_)) g
    let [hchkMv, mainMv] := gs0 | replaceMainGoal gs0; return
    let remChk ← solveCheckCallGoal v2Ops hchkMv
    let sSepEmp := mkIdent ctx.ops.sepConjEmpSimp
    let sEmpSep := mkIdent ctx.ops.empSepConjSimp
    let mut out : List MVarId := remChk
    let sub ← dsimpIrGoal mainMv
    let subA ← evalTacticAt (← `(tactic| try dsimp only [VDec.IR.IRFn.allocas])) sub
    let subB ← subA.flatMapM fun s => do
      evalTacticAt (← `(tactic| try simp only [$sSepEmp:ident, $sEmpSep:ident])) s
    for s0 in subB do
      let res ← evalTacticAt (← `(tactic| try iFrame!)) s0
      out := out ++ res
    replaceMainGoal out

/-- Step `Term.callNoRet` using `spec`. -/
syntax (name := wpCallNoRetStx) "wp_call_noret " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_call_noret $spec:term) => do
    ensureWpTerm
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let g ← normIpmGoal g
    let v2Ops ← g.withContext do
      let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "wp_call_noret: expected `EnvsEntails` goal"
      findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
    let archId := mkIdent v2Ops.archConst
    let gs0 ← evalTacticAt (← `(tactic|
      refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
        (VDec.V2.wpTermG_callNoRet (A := $archId) $spec ?_ ?_) ?_)) g
    let [hchkMv, habsMv, mainMv] := gs0 | replaceMainGoal gs0; return
    let remChk ← solveCheckCallGoal v2Ops hchkMv
    replaceMainGoal (remChk ++ [habsMv, ← dsimpIrGoal mainMv])

/-- Step `Term.unreachable` into `False` (auto-discharging via `assumption` / `omega` / `decide`). -/
elab "wp_unreachable" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_unreachable (A := $archId)) ?_;
    iPureIntro;
    try (first | assumption | omega | decide))) g >>= replaceMainGoal

/-- Prove a `wpBlockG` invariant `Inv : Nat → BlockId → List Val → Prop_` by well-founded `Nat.lt`
    induction (`wpBlockG_nat_loop`). Works in IPM mode and on plain `⊢` goals across all `V2Arch`s. -/
syntax (name := wpNatLoopStx) "wp_nat_loop " colGt term (" with " colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_nat_loop $inv:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ _ _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ _ _ _))) g
    replaceMainGoal gs
  | `(tactic| wp_nat_loop $inv:term with $n:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ $n _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ $n _ _))) g
    replaceMainGoal gs

/-- Prove a general well-founded `wpBlockG` loop invariant (`wpBlockG_wf_loop r hr Inv`).
    Works directly in IPM mode (preserving `Δp`/`Δs` leaves via `EnvsEntails.conseq_goal`)
    as well as on plain `⊢` goals across all `V2Arch`s; pass an optional `with measure`
    to pin the initial measure. -/
syntax (name := wpLoopStx) "wp_loop " colGt term:max colGt term:max colGt term (" with " colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_loop $r:term $hr:term $inv:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ _ _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ _ _ _))) g
    replaceMainGoal gs
  | `(tactic| wp_loop $r:term $hr:term $inv:term with $x:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ $x _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ $x _ _))) g
    replaceMainGoal gs

end VDec.V2.Tactics

end
