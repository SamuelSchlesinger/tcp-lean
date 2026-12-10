/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.High.LoopCtx
import ProofLib.VDec.Transfer.CallLoop
import ProofLib.VDec.Transfer.MonoReuse

/-!
# Context-Factored Loops & Parametric Monomorphization Reuse Tests (`ProofLib.Testing.VDec.MonoReuseTests`)

- **Layer / Role**: Untrusted regression tests (`ProofLib:Testing`).
- **Purpose**: Exercises `whileStepMCtx`, `whileStepFuelCtx_of_param_model`, `whileFuelCtx_param_sim`,
  and `MProgOk.whileStepMCtx_of_param_model` across multiple parameterized instantiations sharing
  one parametric functional specification, verifying strict standard axioms.
-/

set_option autoImplicit false

namespace ProofLib.Testing.VDec.MonoReuseTests

open Arm64 AtomSep VDec.IR VDec.Extract VDec.High VDec.Transfer

/-! ## 1. Parametric Family Config & Functional Model -/

/-- Compile-time parameters for a generic affine-stride accumulation family. -/
structure FamilyCfg where
  stride : Nat
  shift  : Nat
  xorKey : BitVec 64
  deriving Repr, DecidableEq

def modelAccum (cfg : FamilyCfg) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc =>
      let step := (BitVec.ofNat 64 (n * cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey
      modelAccum cfg n (acc + step)

def modelAccumSt (cfg : FamilyCfg) (s : Nat × BitVec 64) : BitVec 64 :=
  modelAccum cfg s.1 s.2

structure LoopCtxData where
  stride : BitVec 64
  shift  : Nat
  xorKey : BitVec 64

structure LoopSt where
  rem : Nat
  acc : BitVec 64

/-! ## 2. Parametric Pure `whileStepFuelCtx` Reuse Across 3 Instantiations -/

def implStep (ctx : LoopCtxData) (st : LoopSt) :
    Option (LoopStep LoopSt (BitVec 64)) :=
  match st.rem with
  | 0 => some (.done st.acc)
  | n + 1 =>
      let delta := ((BitVec.ofNat 64 n * ctx.stride) <<< ctx.shift) ^^^ ctx.xorKey
      some (.cont ⟨n, st.acc + delta⟩)

theorem implLoop_matches_model (cfg : FamilyCfg) (n : Nat) (acc : BitVec 64)
    {fuel : Nat} (hfuel : n < fuel) :
    ∃ r,
      whileStepFuelCtx ⟨BitVec.ofNat 64 cfg.stride, cfg.shift, cfg.xorKey⟩
        implStep fuel ⟨n, acc⟩ = some r ∧
      r = modelAccum cfg n acc := by
  have hrun := whileStepFuelCtx_of_param_model
    (Cfg := FamilyCfg) (Ctx := LoopCtxData)
    (SpecSt := Nat × BitVec 64) (ImplSt := LoopSt)
    (SpecOut := BitVec 64) (ImplOut := BitVec 64)
    cfg ⟨BitVec.ofNat 64 cfg.stride, cfg.shift, cfg.xorKey⟩
    modelAccumSt Prod.fst implStep
    (fun sS sI => sI = ⟨sS.1, sS.2⟩)
    (fun rS rI => rI = rS)
    (by
      intro ⟨rem, cur⟩ sI hR
      subst hR
      cases rem with
      | zero =>
          right
          exact ⟨cur, rfl, rfl⟩
      | succ k =>
          left
          refine ⟨(k, cur + ((BitVec.ofNat 64 (k * cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)),
            ⟨k, cur + (((BitVec.ofNat 64 k * BitVec.ofNat 64 cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)⟩,
            rfl, ?_, rfl, Nat.lt_succ_self k⟩
          congr 1
          simp only [BitVec.ofNat_mul])
    (fuel := fuel) (sS := (n, acc)) (sI := ⟨n, acc⟩) rfl hfuel
  exact hrun

def cfgAlpha : FamilyCfg := ⟨2, 1, 0x11#64⟩
def cfgBeta  : FamilyCfg := ⟨4, 3, 0x22#64⟩
def cfgGamma : FamilyCfg := ⟨8, 5, 0x33#64⟩

/-- Three distinct compile-time instantiations share the single parametric proof. -/
theorem inst_alpha_ok (n : Nat) (acc : BitVec 64) :
    ∃ r, whileStepFuelCtx ⟨2#64, 1, 0x11#64⟩ implStep (n + 1) ⟨n, acc⟩ = some r ∧
      r = modelAccum cfgAlpha n acc :=
  implLoop_matches_model cfgAlpha n acc (Nat.lt_succ_self n)

theorem inst_beta_ok (n : Nat) (acc : BitVec 64) :
    ∃ r, whileStepFuelCtx ⟨4#64, 3, 0x22#64⟩ implStep (n + 1) ⟨n, acc⟩ = some r ∧
      r = modelAccum cfgBeta n acc :=
  implLoop_matches_model cfgBeta n acc (Nat.lt_succ_self n)

theorem inst_gamma_ok (n : Nat) (acc : BitVec 64) :
    ∃ r, whileStepFuelCtx ⟨8#64, 5, 0x33#64⟩ implStep (n + 1) ⟨n, acc⟩ = some r ∧
      r = modelAccum cfgGamma n acc :=
  implLoop_matches_model cfgGamma n acc (Nat.lt_succ_self n)

/-! ## 3. Context-Factored Monadic `whileStepMCtx` & Parametric `MProgOk` Reuse -/

def implStepM (ctx : LoopCtxData) (st : LoopSt) :
    MProg (LoopStep LoopSt (BitVec 64)) :=
  match st.rem with
  | 0 => .ret (.done st.acc)
  | n + 1 =>
      let delta := ((BitVec.ofNat 64 n * ctx.stride) <<< ctx.shift) ^^^ ctx.xorKey
      .ret (.cont ⟨n, st.acc + delta⟩)

theorem implLoopM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp}
    (cfg : FamilyCfg) (n : Nat) (acc : BitVec 64) (rw : List RWRegion)
    {fuel : Nat} (hfuel : n < fuel) :
    MProgOk callees ro tailPost
      (whileStepMCtx ⟨BitVec.ofNat 64 cfg.stride, cfg.shift, cfg.xorKey⟩ implStepM fuel ⟨n, acc⟩)
      rw emp
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ (⌜r = modelAccum cfg n acc ∧ rw' = rw⌝ ∗ emp)) := by
  have h := MProgOk.whileStepMCtx_of_param_model
    (callees := callees) (ro := ro) (tailPost := tailPost)
    cfg ⟨BitVec.ofNat 64 cfg.stride, cfg.shift, cfg.xorKey⟩
    modelAccumSt Prod.fst implStepM
    (fun sS sI rw0 => ⌜sI = ⟨sS.1, sS.2⟩ ∧ rw0 = rw⌝ ∗ emp)
    (fun rS rI rw0 => ⌜rI = rS ∧ rw0 = rw⌝ ∗ emp)
    (by
      intro ⟨rem, cur⟩ sI rw0
      refine .pure_left fun ⟨hI, hrw⟩ => ?_
      subst hI; subst hrw
      cases rem with
      | zero =>
          exact .ret (Entails.trans
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (pure_sepConj_intro_left (And.intro rfl rfl) Entails.rfl)))
            (bupd_intro _))
      | succ k =>
          refine .ret (Entails.trans ?_ (bupd_intro _))
          have heq :
              LoopSt.mk k (cur + (((BitVec.ofNat 64 k * BitVec.ofNat 64 cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)) =
              LoopSt.mk k (cur + ((BitVec.ofNat 64 (k * cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)) := by
            congr 1; simp only [BitVec.ofNat_mul]
          let nextS : Nat × BitVec 64 :=
            (k, cur + ((BitVec.ofNat 64 (k * cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey))
          have hmod : modelAccumSt cfg nextS = modelAccumSt cfg (k + 1, cur) := rfl
          have hlt : nextS.1 < (k + 1, cur).1 := Nat.lt_succ_self k
          have hp1 :
              emp ⊢ ⌜LoopSt.mk k (cur + (((BitVec.ofNat 64 k * BitVec.ofNat 64 cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)) =
                  ⟨nextS.1, nextS.2⟩ ∧ rw0 = rw0⌝ ∗ emp :=
            pure_sepConj_intro_left (And.intro heq rfl) Entails.rfl
          have hp2 :
              emp ⊢ ⌜modelAccumSt cfg nextS = modelAccumSt cfg (k + 1, cur) ∧ nextS.1 < (k + 1, cur).1⌝ ∗
                (⌜LoopSt.mk k (cur + (((BitVec.ofNat 64 k * BitVec.ofNat 64 cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)) =
                    ⟨nextS.1, nextS.2⟩ ∧ rw0 = rw0⌝ ∗ emp) :=
            pure_sepConj_intro_left (And.intro hmod hlt) hp1
          have hinner := Entails.trans hp2
            (sepExists_intro (fun sS' : Nat × BitVec 64 =>
              ⌜modelAccumSt cfg sS' = modelAccumSt cfg (k + 1, cur) ∧ sS'.1 < (k + 1, cur).1⌝ ∗
              (⌜LoopSt.mk k (cur + (((BitVec.ofNat 64 k * BitVec.ofNat 64 cfg.stride) <<< cfg.shift) ^^^ cfg.xorKey)) =
                  ⟨sS'.1, sS'.2⟩ ∧ rw0 = rw0⌝ ∗ emp)) nextS)
          exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hinner))
    (fuel := fuel) (sS := (n, acc)) (sI := ⟨n, acc⟩) (rw := rw) hfuel
  exact h.conseq_pre (pure_sepConj_intro_left (And.intro rfl rfl) Entails.rfl)

/--
info: '_private.ProofLib.Testing.VDec.MonoReuseTests.0.ProofLib.Testing.VDec.MonoReuseTests.inst_alpha_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inst_alpha_ok

/--
info: '_private.ProofLib.Testing.VDec.MonoReuseTests.0.ProofLib.Testing.VDec.MonoReuseTests.implLoopM_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms implLoopM_ok

end ProofLib.Testing.VDec.MonoReuseTests
