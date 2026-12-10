/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# Algebraic Theory of Execution Effect Traces (`ProofLib.Effects.Theory`)

- **Layer / Role**: Untrusted effect-trace theory (`ProofLib:Effects`, importing only
  `Arm64.Trusted.Process` — zero separation-logic or `Iris` dependency).
- **Purpose**: Reusable foundational lemmas over `Arm64.Trusted.{Linux,Process}.Effects`:
  1. `StepsTrace` erasure/existence/transitivity, `ProcessTerminatedOutcome` uniqueness,
     `processExitsWith_iff_exists_trace`, `processRunsTo_mono`, `processRunsTo_exitsWithTrace_spec`,
     and `processRunsTo_exitsWith_spec`.
  2. Append homomorphisms for `ctTrace?`, `syscallTrace`, and `memAccessBytes`, PER laws for
     `ctTraceEquiv`, and the soundness equivalence between `ctTraceEquiv` and demonic hardware
     realizations of `.varTime`.
  3. Instruction-level effect classification (`isCtPureNoEff`, `isZeroMemNoSvc`)
     giving one-line discharge of `instEffects`, `ctTrace?`, `syscallTrace`, and `memAccessBytes`
     on pure/branching/SIMD/crypto instructions.
  4. Whole-binary reduction theorems (`elfConstantTime_of_exists_ctTrace`,
     `elfConstantTime_of_ctTrace_fn`, `elfSyscallEquiv_of_runsTo`, `loadState_public_eq`)
     turning single-run `ProcessRunsTo` proofs into relational `ElfConstantTime` and
     `ElfSyscallEquiv` theorems.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process

/-! ## 1. `StepsTrace` & `ProcessRunsTo` Foundations -/

/-- Only `.Running` states can take a `Step`. -/
theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

/-- Trace erasure: any `StepsTrace` derivation projects to `Arm64.Steps`. -/
theorem stepsTrace_to_steps {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step h1 ih

/-- Trace existence: any `Arm64.Steps` derivation lifts to some `StepsTrace`. -/
theorem steps_to_stepsTrace {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ tr, StepsTrace prog s1 s2 tr := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, .step h1 htr⟩

/-- Transitivity of `StepsTrace`, concatenating effect traces. -/
theorem stepsTrace_trans {prog : Program} {s1 s2 s3 : State} {tr1 tr2 : List Effect}
    (h1 : StepsTrace prog s1 s2 tr1) (h2 : StepsTrace prog s2 s3 tr2) :
    StepsTrace prog s1 s3 (tr1 ++ tr2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact .step hs (ih h2)

/-- A single `Step` lifts to a one-step `StepsTrace`. -/
theorem stepsTrace_single {prog : Program} {s1 s2 : State} (h : Step prog s1 s2) :
    StepsTrace prog s1 s2 (stepEffects prog s1 s2) := by
  simpa using StepsTrace.step h (.refl s2)

/-- Any `StepsTrace` starting from a non-`.Running` state is reflexive with an empty trace. -/
theorem stepsTrace_of_not_running {prog : Program} {s s' : State} {tr : List Effect}
    (h : StepsTrace prog s s' tr) (hnr : s.status ≠ .Running) :
    s' = s ∧ tr = [] := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step h1 _ => exact absurd (step_status_running h1) hnr

/-- A terminated state (`ProcessTerminatedOutcome`) is not `.Running`. -/
theorem terminated_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp [hst]

/-- `ProcessTerminatedOutcome` uniquely determines `out`. -/
theorem terminated_outcome_unique {sf : State} {out1 out2 : ProcessOutcome}
    (h1 : ProcessTerminatedOutcome sf out1) (h2 : ProcessTerminatedOutcome sf out2) :
    out1 = out2 := by
  rcases h1 with ⟨_, hs1, ho1⟩ | ⟨_, hs1, ho1⟩
  · rcases h2 with ⟨_, hs2, ho2⟩ | ⟨_, hs2, _⟩
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]
    · rw [hs1] at hs2; cases hs2
  · rcases h2 with ⟨_, hs2, _⟩ | ⟨_, hs2, ho2⟩
    · rw [hs1] at hs2; cases hs2
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]

/-- Monotonicity of `StepReachesTrace` in its terminal predicate. -/
theorem stepReachesTrace_mono {prog : Program} {done1 done2 : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace prog done1 s tr)
    (himp : ∀ sf trf, done1 sf trf → done2 sf trf) :
    StepReachesTrace prog done2 s tr := by
  induction h with
  | here hdone => exact .here (himp _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Monotonicity of `ProcessRunsTo` in its outcome, OOM, and trace postconditions. -/
theorem processRunsTo_mono {prog : Program} {s0 : State}
    {post1 post2 : ProcessOutcome → Prop}
    {oom1 oom2 : State → Prop}
    {tracePost1 tracePost2 : ProcessOutcome → List Effect → Prop}
    (h : ProcessRunsTo prog s0 post1 oom1 tracePost1)
    (hpost : ∀ out, post1 out → post2 out)
    (hoom : ∀ s, oom1 s → oom2 s)
    (htr : ∀ out tr, post1 out → tracePost1 out tr → tracePost2 out tr) :
    ProcessRunsTo prog s0 post2 oom2 tracePost2 :=
  stepReachesTrace_mono h fun sf tr hd => by
    rcases hd with ⟨out, hterm, hp, ht⟩ | ⟨hst, ho⟩
    · exact Or.inl ⟨out, hterm, hpost out hp, htr out tr hp ht⟩
    · exact Or.inr ⟨hst, hoom sf ho⟩

private theorem stepReachesTrace_exitsWith_spec {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 sf : State} {pfx tr : List Effect} {out : ProcessOutcome}
    (hreach : StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ False)) s0 pfx)
    (hsteps : StepsTrace prog s0 sf tr)
    (hterm : ProcessTerminatedOutcome sf out) :
    post out ∧ tracePost out (pfx ++ tr) := by
  induction hreach generalizing tr with
  | @here s pfx hdone =>
    rcases hdone with ⟨out', hterm', hp', ht'⟩ | ⟨_, hf⟩
    · have ⟨heq, htr_nil⟩ := stepsTrace_of_not_running hsteps (terminated_not_running hterm')
      subst heq; subst htr_nil
      have hout := terminated_outcome_unique hterm hterm'
      subst hout
      simpa using And.intro hp' ht'
    · exact False.elim hf
  | @step s pfx hrun _ _ ih =>
    cases hsteps with
    | refl _ =>
      exact absurd hrun (terminated_not_running hterm)
    | @step _ s2 _ trRest h1 hrest =>
      have hres := ih s2 h1 hrest
      simpa [List.append_assoc] using hres

/-- `ProcessExitsWith` is equivalent to `∃ tr, ProcessExitsWithTrace`. -/
theorem processExitsWith_iff_exists_trace {prog : Program} {s0 : State} {out : ProcessOutcome} :
    ProcessExitsWith prog s0 out ↔ ∃ tr, ProcessExitsWithTrace prog s0 out tr := by
  constructor
  · rintro ⟨sf, hsteps, hterm⟩
    obtain ⟨tr, htr⟩ := steps_to_stepsTrace hsteps
    exact ⟨tr, sf, htr, hterm⟩
  · rintro ⟨tr, sf, htr, hterm⟩
    exact ⟨sf, stepsTrace_to_steps htr, hterm⟩

/-- Every exiting trace `(out, tr)` of a process satisfying
    `ProcessRunsTo prog s0 post (fun _ => False) tracePost` satisfies `post out ∧ tracePost out tr`. -/
theorem processRunsTo_exitsWithTrace_spec {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {out : ProcessOutcome} {tr : List Effect}
    (hrun : ProcessRunsTo prog s0 post (fun _ => False) tracePost)
    (hex : ProcessExitsWithTrace prog s0 out tr) :
    post out ∧ tracePost out tr := by
  obtain ⟨sf, hsteps, hterm⟩ := hex
  simpa using stepReachesTrace_exitsWith_spec hrun hsteps hterm

/-- Every exiting outcome `out` of a process satisfying
    `ProcessRunsTo prog s0 post (fun _ => False) tracePost` satisfies `post out`. -/
theorem processRunsTo_exitsWith_spec {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {out : ProcessOutcome}
    (hrun : ProcessRunsTo prog s0 post (fun _ => False) tracePost)
    (hex : ProcessExitsWith prog s0 out) :
    post out := by
  obtain ⟨tr, hexTr⟩ := processExitsWith_iff_exists_trace.mp hex
  exact (processRunsTo_exitsWithTrace_spec hrun hexTr).1

/-! ## 2. Trace Projection Homomorphisms & PER Laws -/

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_add_append {α : Type} (f : α → Nat) (xs ys : List α) :
    (xs ++ ys).foldl (fun acc x => acc + f x) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + ys.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

@[simp] theorem ctTrace?_nil : ctTrace? [] = some [] := rfl

theorem ctTrace?_cons (e : Effect) (t : List Effect) :
    ctTrace? (e :: t) =
      match ctEffect? e, ctTrace? t with
      | some e', some t' => some (e' :: t')
      | _, _ => none := by
  unfold ctTrace?
  simp only [List.mapM_cons]
  cases h1 : ctEffect? e <;> cases h2 : List.mapM ctEffect? t <;> rfl

theorem ctTrace?_append (t1 t2 : List Effect) :
    ctTrace? (t1 ++ t2) =
      match ctTrace? t1, ctTrace? t2 with
      | some r1, some r2 => some (r1 ++ r2)
      | _, _ => none := by
  induction t1 with
  | nil =>
    simp only [List.nil_append, ctTrace?_nil]
    cases ctTrace? t2 <;> rfl
  | cons e es ih =>
    simp only [List.cons_append, ctTrace?_cons, ih]
    cases ctEffect? e <;> cases ctTrace? es <;> cases ctTrace? t2 <;> rfl

theorem ctTrace?_append_some {t1 t2 r1 r2 : List Effect}
    (h1 : ctTrace? t1 = some r1) (h2 : ctTrace? t2 = some r2) :
    ctTrace? (t1 ++ t2) = some (r1 ++ r2) := by
  rw [ctTrace?_append, h1, h2]

theorem ctTrace?_isSome_iff (tr : List Effect) :
    (∃ t, ctTrace? tr = some t) ↔ ∀ e ∈ tr, e ≠ .varTime := by
  induction tr with
  | nil => simp [ctTrace?_nil]
  | cons e es ih =>
    constructor
    · rintro ⟨t, ht⟩ x hx
      rw [ctTrace?_cons] at ht
      cases he : ctEffect? e with
      | none => simp [he] at ht
      | some e' =>
        cases hes : ctTrace? es with
        | none => simp [he, hes] at ht
        | some es' =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro h_vt; rw [h_vt] at he; cases he
          · exact ih.mp ⟨es', hes⟩ x hx'
    · intro h
      have he_ne : e ≠ .varTime := h e (List.mem_cons_self ..)
      have he_some : ∃ e', ctEffect? e = some e' := by
        cases e with
        | varTime => exact absurd rfl he_ne
        | syscall ev =>
          cases ev with
          | write fd data ret => cases data <;> exact ⟨_, rfl⟩
          | _ => exact ⟨_, rfl⟩
        | _ => exact ⟨_, rfl⟩
      obtain ⟨e', he'⟩ := he_some
      obtain ⟨es', hes'⟩ := ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨e' :: es', ?_⟩
      rw [ctTrace?_cons, he', hes']

theorem ctTraceEquiv_symm {tr₁ tr₂ : List Effect} (h : ctTraceEquiv tr₁ tr₂) :
    ctTraceEquiv tr₂ tr₁ := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h2, h1⟩

theorem ctTraceEquiv_trans {tr₁ tr₂ tr₃ : List Effect}
    (h12 : ctTraceEquiv tr₁ tr₂) (h23 : ctTraceEquiv tr₂ tr₃) :
    ctTraceEquiv tr₁ tr₃ := by
  obtain ⟨t, h1, h2⟩ := h12
  obtain ⟨t', h2', h3⟩ := h23
  rw [h2] at h2'
  injection h2' with ht
  exact ⟨t, h1, ht ▸ h3⟩

theorem ctTraceEquiv_append {a₁ a₂ b₁ b₂ : List Effect}
    (ha : ctTraceEquiv a₁ a₂) (hb : ctTraceEquiv b₁ b₂) :
    ctTraceEquiv (a₁ ++ b₁) (a₂ ++ b₂) := by
  obtain ⟨ta, ha1, ha2⟩ := ha
  obtain ⟨tb, hb1, hb2⟩ := hb
  refine ⟨ta ++ tb, ?_, ?_⟩
  · rw [ctTrace?_append, ha1, hb1]
  · rw [ctTrace?_append, ha2, hb2]

theorem ctTraceEquiv_self_iff (tr : List Effect) :
    ctTraceEquiv tr tr ↔ ∀ e ∈ tr, e ≠ .varTime := by
  constructor
  · rintro ⟨t, ht, _⟩
    exact (ctTrace?_isSome_iff tr).mp ⟨t, ht⟩
  · intro h
    obtain ⟨t, ht⟩ := (ctTrace?_isSome_iff tr).mpr h
    exact ⟨t, ht, ht⟩

/-- Pointwise lifting of a binary relation `R` to equal-length lists. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ctTraceEquiv_iff_listRel (tr₁ tr₂ : List Effect) :
    ctTraceEquiv tr₁ tr₂ ↔ ListRel ctEffectEquiv tr₁ tr₂ := by
  induction tr₁ generalizing tr₂ with
  | nil =>
    cases tr₂ with
    | nil => exact ⟨fun _ => .nil, fun _ => ⟨[], rfl, rfl⟩⟩
    | cons e₂ t₂ =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_nil] at h1
        injection h1 with ht
        subst ht
        rw [ctTrace?_cons] at h2
        cases he : ctEffect? e₂ <;> cases htr : ctTrace? t₂ <;> simp [he, htr] at h2
      · intro h; cases h
  | cons e₁ t₁ ih =>
    cases tr₂ with
    | nil =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_nil] at h2
        injection h2 with ht
        subst ht
        rw [ctTrace?_cons] at h1
        cases he : ctEffect? e₁ <;> cases htr : ctTrace? t₁ <;> simp [he, htr] at h1
      · intro h; cases h
    | cons e₂ t₂ =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_cons] at h1 h2
        cases he1 : ctEffect? e₁ with
        | none => simp [he1] at h1
        | some e1' =>
          cases ht1 : ctTrace? t₁ with
          | none => simp [he1, ht1] at h1
          | some t1' =>
            cases he2 : ctEffect? e₂ with
            | none => simp [he2] at h2
            | some e2' =>
              cases ht2 : ctTrace? t₂ with
              | none => simp [he2, ht2] at h2
              | some t2' =>
                simp only [he1, ht1, Option.some.injEq] at h1
                simp only [he2, ht2, Option.some.injEq] at h2
                subst h1
                injection h2 with heq hteq
                exact .cons ⟨e1', he1, heq ▸ he2⟩ ((ih t₂).mp ⟨t1', ht1, hteq ▸ ht2⟩)
      · intro h
        cases h with
        | cons he ht =>
          obtain ⟨e', he1, he2⟩ := he
          obtain ⟨t', ht1, ht2⟩ := (ih t₂).mpr ht
          refine ⟨e' :: t', ?_, ?_⟩
          · rw [ctTrace?_cons, he1, ht1]
          · rw [ctTrace?_cons, he2, ht2]

/-- Concrete hardware observation realizing one `Effect` under demonic under-specification:
    known effects have a unique observation, while `.varTime` can realize any `Bool`. -/
inductive CtRealizedObs where
  | known (e : Effect)
  | arbitrary (b : Bool)
  deriving DecidableEq, Repr

/-- Relational realization of one `Effect`: known effects realize uniquely their `ctEffect?`,
    while `.varTime` realizes every `.arbitrary b`. -/
@[expose] def RealizesEffect (e : Effect) (o : CtRealizedObs) : Prop :=
  match ctEffect? e with
  | some e' => o = .known e'
  | none => ∃ b, o = .arbitrary b

/-- Pointwise trace realization under demonic under-specified leakage. -/
abbrev RealizesTrace (tr : List Effect) (os : List CtRealizedObs) : Prop :=
  ListRel RealizesEffect tr os

private theorem realizesTrace_exists (tr : List Effect) : ∃ os, RealizesTrace tr os := by
  induction tr with
  | nil => exact ⟨[], .nil⟩
  | cons e es ih =>
    obtain ⟨os, hos⟩ := ih
    cases he : ctEffect? e with
    | some e' => exact ⟨.known e' :: os, .cons (by simp [RealizesEffect, he]) hos⟩
    | none => exact ⟨.arbitrary false :: os, .cons (by simp [RealizesEffect, he]) hos⟩

private theorem realizesTrace_unique_of_some {tr t : List Effect} {os : List CtRealizedObs}
    (ht : ctTrace? tr = some t) (hr : RealizesTrace tr os) :
    os = t.map CtRealizedObs.known := by
  induction tr generalizing t os with
  | nil =>
    cases hr
    rw [ctTrace?_nil] at ht
    injection ht with h; subst h; rfl
  | cons e es ih =>
    cases hr with
    | cons h1 hrest =>
      rw [ctTrace?_cons] at ht
      cases he : ctEffect? e with
      | none => simp [he] at ht
      | some e' =>
        cases hes : ctTrace? es with
        | none => simp [he, hes] at ht
        | some es' =>
          simp only [he, hes, Option.some.injEq] at ht
          subst ht
          simp only [RealizesEffect, he] at h1
          rw [h1, ih hes hrest]
          rfl

private theorem realizesTrace_two_of_none {tr : List Effect} (hnone : ctTrace? tr = none) :
    ∃ o₁ o₂, RealizesTrace tr o₁ ∧ RealizesTrace tr o₂ ∧ o₁ ≠ o₂ := by
  induction tr with
  | nil => simp [ctTrace?_nil] at hnone
  | cons e es ih =>
    rw [ctTrace?_cons] at hnone
    cases he : ctEffect? e with
    | none =>
      obtain ⟨os, hos⟩ := realizesTrace_exists es
      refine ⟨.arbitrary false :: os, .arbitrary true :: os,
        .cons (by simp [RealizesEffect, he]) hos,
        .cons (by simp [RealizesEffect, he]) hos, ?_⟩
      intro h; cases h
    | some e' =>
      cases hes : ctTrace? es with
      | some es' => simp [he, hes] at hnone
      | none =>
        obtain ⟨o₁, o₂, hr1, hr2, hne⟩ := ih hes
        refine ⟨.known e' :: o₁, .known e' :: o₂,
          .cons (by simp [RealizesEffect, he]) hr1,
          .cons (by simp [RealizesEffect, he]) hr2, ?_⟩
        intro h; injection h with _ htl; exact hne htl

/-- **Soundness equivalence**: the PER `ctTraceEquiv tr₁ tr₂` is logically equivalent to
    requiring equality across *all* demonic hardware realizations of `.varTime` execution. -/
theorem ctTraceEquiv_iff_demonic_realizations (tr₁ tr₂ : List Effect) :
    ctTraceEquiv tr₁ tr₂ ↔
      ∀ o₁ o₂, RealizesTrace tr₁ o₁ → RealizesTrace tr₂ o₂ → o₁ = o₂ := by
  constructor
  · rintro ⟨t, h1, h2⟩ o₁ o₂ hr1 hr2
    rw [realizesTrace_unique_of_some h1 hr1, realizesTrace_unique_of_some h2 hr2]
  · intro hall
    cases h1 : ctTrace? tr₁ with
    | none =>
      obtain ⟨o₁, o₁', hr1, hr1', hne⟩ := realizesTrace_two_of_none h1
      obtain ⟨o₂, hr2⟩ := realizesTrace_exists tr₂
      exact absurd ((hall o₁ o₂ hr1 hr2).trans (hall o₁' o₂ hr1' hr2).symm) hne
    | some t₁ =>
      cases h2 : ctTrace? tr₂ with
      | none =>
        obtain ⟨o₂, o₂', hr2, hr2', hne⟩ := realizesTrace_two_of_none h2
        obtain ⟨o₁, hr1⟩ := realizesTrace_exists tr₁
        exact absurd ((hall o₁ o₂ hr1 hr2).symm.trans (hall o₁ o₂' hr1 hr2')) hne
      | some t₂ =>
        obtain ⟨o₁, hr1⟩ := realizesTrace_exists tr₁
        obtain ⟨o₂, hr2⟩ := realizesTrace_exists tr₂
        have ho1 := realizesTrace_unique_of_some h1 hr1
        have ho2 := realizesTrace_unique_of_some h2 hr2
        have hmap : t₁.map CtRealizedObs.known = t₂.map CtRealizedObs.known :=
          ho1.symm.trans ((hall o₁ o₂ hr1 hr2).trans ho2)
        have hteq : t₁ = t₂ := by
          clear h1 h2 hr1 hr2 ho1 ho2 hall o₁ o₂ tr₁ tr₂
          induction t₁ generalizing t₂ with
          | nil =>
            cases t₂ with
            | nil => rfl
            | cons _ _ => cases hmap
          | cons x xs ih =>
            cases t₂ with
            | nil => cases hmap
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq, CtRealizedObs.known.injEq] at hmap
              rw [hmap.1, ih ys hmap.2]
        exact ⟨t₁, h1, hteq ▸ h2⟩

@[simp] theorem syscallTrace_nil : syscallTrace [] = [] := rfl

theorem syscallTrace_append (t1 t2 : List Effect) :
    syscallTrace (t1 ++ t2) = syscallTrace t1 ++ syscallTrace t2 :=
  List.filterMap_append

@[simp] theorem memAccessBytes_nil : memAccessBytes [] = 0 := rfl

theorem memAccessBytes_append (t1 t2 : List Effect) :
    memAccessBytes (t1 ++ t2) = memAccessBytes t1 + memAccessBytes t2 := by
  let w : Effect → Nat := fun | .memRead _ n | .memWrite _ n => n | _ => 0
  have h : ∀ xs : List Effect, memAccessBytes xs = xs.foldl (fun acc e => acc + w e) 0 := by
    intro xs; unfold memAccessBytes; congr 1; funext acc e; cases e <;> rfl
  rw [h, h, h, foldl_add_append]

theorem memAccessBytes_cons (e : Effect) (t : List Effect) :
    memAccessBytes (e :: t) = memAccessBytes [e] + memAccessBytes t := by
  simpa using memAccessBytes_append [e] t

@[simp] theorem memAccessBytes_pc (pc : BitVec 64) : memAccessBytes [.pc pc] = 0 := rfl
@[simp] theorem memAccessBytes_memRead (ea : BitVec 64) (n : Nat) :
    memAccessBytes [.memRead ea n] = n := Nat.zero_add n
@[simp] theorem memAccessBytes_memWrite (ea : BitVec 64) (n : Nat) :
    memAccessBytes [.memWrite ea n] = n := Nat.zero_add n
@[simp] theorem memAccessBytes_divOp (w : RegWidth) (sg : Bool) (a b : BitVec 64) :
    memAccessBytes [.divOp w sg a b] = 0 := rfl
@[simp] theorem memAccessBytes_nonDit (vs : List (BitVec 64)) :
    memAccessBytes [.nonDit vs] = 0 := rfl
@[simp] theorem memAccessBytes_svcObs (nr : BitVec 64) (args : List (BitVec 64)) :
    memAccessBytes [.svcObs nr args] = 0 := rfl
@[simp] theorem memAccessBytes_syscall (ev : SyscallEvent) :
    memAccessBytes [.syscall ev] = 0 := rfl
@[simp] theorem memAccessBytes_varTime : memAccessBytes [.varTime] = 0 := rfl

/-! ## 3. Instruction-Level Effect Classification -/

/-- Decidable predicate characterizing instructions whose `instEffectsBase` is `[]` AND which are
    covered by Armv8.4-A `FEAT_DIT` (`isDitCovered inst = true`): no memory accesses, no syscalls,
    no variable-latency division or floating-point operations, and no non-DIT integer/SIMD ops.
    Under `PSTATE.DIT = 1`, these instructions emit only `[.pc pc]`. -/
@[expose] def isCtPureNoEff (inst : Instr) : Bool :=
  isDitCovered inst &&
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .msrDitImm .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 .. | .crc32 ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar .. => true
  | .dataProc2 _ .LSLV _ _ _ | .dataProc2 _ .LSRV _ _ _
  | .dataProc2 _ .ASRV _ _ _ | .dataProc2 _ .RORV _ _ _ => true
  | _ => false

/-- Decidable predicate characterizing non-`SVC`, zero-memory-byte instructions (includes all
    `isCtPureNoEff` instructions as well as `MRS`/`MSR`, integer division, non-DIT SIMD ops, and
    floating-point ops). Regardless of `PSTATE.DIT`, these emit `memAccessBytes = 0` and
    `syscallTrace = []`. -/
@[expose] def isZeroMemNoSvc (inst : Instr) : Bool :=
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .sysReg .. | .msrDitImm .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar ..
  | .simdElem .. | .simdScalar ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => true
  | _ => false

theorem isZeroMemNoSvc_of_isCtPureNoEff {inst : Instr} (h : isCtPureNoEff inst = true) :
    isZeroMemNoSvc inst = true := by
  unfold isCtPureNoEff at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst <;> first | rfl | cases h2

theorem isDitCovered_of_isCtPureNoEff {inst : Instr} (h : isCtPureNoEff inst = true) :
    isDitCovered inst = true := by
  unfold isCtPureNoEff at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem instEffectsBase_eq_nil_of_isCtPureNoEff {s s' : State} {inst : Instr}
    (h : isCtPureNoEff inst = true) :
    instEffectsBase s s' inst = [] := by
  have hdit := isDitCovered_of_isCtPureNoEff h
  unfold isCtPureNoEff at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> first | rfl | cases h2
  | simdImmShift q op immh immb opc rn rd =>
    simp only [isDitCovered] at hdit
    have hfp : simdImmShiftIsFp immh opc = false := by
      split at hdit <;> simp_all
    simp [instEffectsBase, hfp]
  | simdTwoRegMisc q u size opc rn rd =>
    simp only [isDitCovered] at hdit
    have hfp : simdTwoRegMiscIsFp size opc = false := by
      simp_all
    simp [instEffectsBase, hfp]
  | _ =>
    first | rfl | cases h2

theorem instEffects_dit_eq_nil_of_isCtPureNoEff {s s' : State} {inst : Instr}
    (hdit : s.dit = true) (h : isCtPureNoEff inst = true) :
    instEffects s s' inst = [] := by
  unfold instEffects
  rw [instEffectsBase_eq_nil_of_isCtPureNoEff h, hdit, isDitCovered_of_isCtPureNoEff h]
  rfl

private theorem memAccessBytes_instEffects_eq_base (s s' : State) (inst : Instr) :
    memAccessBytes (instEffects s s' inst) = memAccessBytes (instEffectsBase s s' inst) := by
  unfold instEffects
  cases (s.dit && isDitCovered inst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => rfl
    | cons v vs =>
      rw [memAccessBytes_append]
      simp [memAccessBytes]
  · simp only [↓reduceIte]

theorem memAccessBytes_instEffects_zero_of_isZeroMemNoSvc {s s' : State} {inst : Instr}
    (h : isZeroMemNoSvc inst = true) :
    memAccessBytes (instEffects s s' inst) = 0 := by
  rw [memAccessBytes_instEffects_eq_base]
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> rfl
  | simdImmShift _ _ immh _ opc _ _ =>
    simp only [instEffectsBase]; split <;> rfl
  | simdTwoRegMisc _ _ size opc _ _ =>
    simp only [instEffectsBase]; split <;> rfl
  | simdElem op =>
    cases op <;> rfl
  | simdScalar op =>
    simp only [instEffectsBase]; split <;> rfl
  | _ =>
    first | rfl | cases h

private theorem syscallTrace_instEffects_eq_base (s s' : State) (inst : Instr) :
    syscallTrace (instEffects s s' inst) = syscallTrace (instEffectsBase s s' inst) := by
  unfold instEffects
  cases (s.dit && isDitCovered inst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => rfl
    | cons v vs =>
      rw [syscallTrace_append]
      simp [syscallTrace]
  · simp only [↓reduceIte]

theorem syscallTrace_instEffects_nil_of_isZeroMemNoSvc {s s' : State} {inst : Instr}
    (h : isZeroMemNoSvc inst = true) :
    syscallTrace (instEffects s s' inst) = [] := by
  rw [syscallTrace_instEffects_eq_base]
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> rfl
  | simdImmShift _ _ immh _ opc _ _ =>
    simp only [instEffectsBase]; split <;> rfl
  | simdTwoRegMisc _ _ size opc _ _ =>
    simp only [instEffectsBase]; split <;> rfl
  | simdElem op =>
    cases op <;> rfl
  | simdScalar op =>
    simp only [instEffectsBase]; split <;> rfl
  | _ =>
    first | rfl | cases h

/-- `UDIV`/`SDIV` under `PSTATE.DIT = 1` emits `[.divOp w isSigned (s.readReg w rn) (s.readReg w rm)]`. -/
theorem instEffects_dit_divOp {s s' : State} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    (hdit : s.dit = true)
    (hdiv : op = .UDIV ∨ op = .SDIV) :
    instEffects s s' (.dataProc2 w op rd rn rm) =
      [.divOp w (op == .SDIV) (s.readReg w rn) (s.readReg w rm)] := by
  unfold instEffects
  rw [hdit]
  rcases hdiv with rfl | rfl <;> rfl

/-! ## 4. Whole-Binary Reduction Theorems (`ElfConstantTime`, `ElfSyscallEquiv`, & `loadState`) -/

/-- `buildInitialStack` depends only on `img` and `(argv, envp, execfn, init)` — never on secret
    `stdin`, `files`, or `dirs`. -/
theorem buildInitialStack_eq_of_public {img : ElfImage} {i₁ i₂ : ProcessInputs}
    (hargv : i₁.argv = i₂.argv) (henvp : i₁.envp = i₂.envp)
    (hexecfn : i₁.execfn = i₂.execfn) (hinit : i₁.init = i₂.init) :
    buildInitialStack img i₁ = buildInitialStack img i₂ := by
  unfold buildInitialStack
  simp only [hargv, henvp, hexecfn, hinit]

/-- Two `loadState` calls on `ProcessInputs` sharing `(argv, envp, execfn, init)` produce identical
    initial stack pointers `s0₁.sp = s0₂.sp` and identical initial memory `s0₁.mem = s0₂.mem`. -/
theorem loadState_public_eq {img : ElfImage} {i₁ i₂ : ProcessInputs} {s0₁ s0₂ : State}
    (hargv : i₁.argv = i₂.argv) (henvp : i₁.envp = i₂.envp)
    (hexecfn : i₁.execfn = i₂.execfn) (hinit : i₁.init = i₂.init)
    (h1 : img.loadState i₁ = .ok s0₁) (h2 : img.loadState i₂ = .ok s0₂) :
    s0₁.sp = s0₂.sp ∧ s0₁.mem = s0₂.mem ∧ s0₁.regs = s0₂.regs ∧ s0₁.pc = s0₂.pc := by
  have hstk := buildInitialStack_eq_of_public (img := img) hargv henvp hexecfn hinit
  unfold ElfImage.loadState at h1 h2
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h1 h2
  split at h1; · cases h1
  split at h1; · cases h1
  split at h1; · cases h1
  split at h2; · cases h2
  split at h2; · cases h2
  split at h2; · cases h2
  cases hbis : buildInitialStack img i₁ with
  | error e => rw [hbis] at h1; cases h1
  | ok p =>
    rcases p with ⟨sp, reg⟩
    rw [hbis] at h1
    rw [← hstk, hbis] at h2
    injection h1 with hs1
    injection h2 with hs2
    subst hs1; subst hs2
    simp [hinit]

/-- Whole-binary constant-time reduction: if `img` parses and loads every valid input, and for
    every public equivalence class `p : β` there exists a single projected constant-time trace `ct`
    such that every valid run in class `p` satisfies `ProcessRunsTo ... (fun _ tr => ctTrace? tr = some ct)`,
    then `ElfConstantTime` holds. -/
theorem elfConstantTime_of_exists_ctTrace {β : Type}
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ p : β, ∃ ct : List Effect,
      ∀ inputs s0, valid inputs → pubView inputs = p → img.loadState inputs = .ok s0 →
        ProcessRunsTo Program.pureMem s0 (fun _ => True) (fun _ => False)
          (fun _ tr => ctTrace? tr = some ct)) :
    ElfConstantTime elfBytes valid pubView := by
  refine ⟨img, hparse, ?_, ?_⟩
  · intro inputs hv
    obtain ⟨s0, hl⟩ := hload_ex inputs hv
    obtain ⟨ct, hct⟩ := hrun (pubView inputs)
    refine ⟨s0, hl, processRunsTo_mono (hct inputs s0 hv rfl hl)
      (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial)⟩
  · intro i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂ hv₁ hv₂ hpub hl₁ hex₁ hl₂ hex₂
    obtain ⟨ct, hct⟩ := hrun (pubView i₁)
    have h1 := (processRunsTo_exitsWithTrace_spec (hct i₁ s0₁ hv₁ rfl hl₁) hex₁).2
    have h2 := (processRunsTo_exitsWithTrace_spec (hct i₂ s0₂ hv₂ hpub.symm hl₂) hex₂).2
    exact ⟨ct, h1, h2⟩

/-- Convenience specialization of `elfConstantTime_of_exists_ctTrace` when the projected CT trace
    is given as an explicit function `ctOfPub : β → List Effect`. -/
theorem elfConstantTime_of_ctTrace_fn {β : Type}
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage} (ctOfPub : β → List Effect)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      ProcessRunsTo Program.pureMem s0 (fun _ => True) (fun _ => False)
        (fun _ tr => ctTrace? tr = some (ctOfPub (pubView inputs)))) :
    ElfConstantTime elfBytes valid pubView :=
  elfConstantTime_of_exists_ctTrace hparse hload_ex fun p =>
    ⟨ctOfPub p, fun inputs s0 hv hpub hl => hpub ▸ hrun inputs s0 hv hl⟩

/-- Whole-binary observational syscall-trace equivalence reduction: if two binaries both load and
    satisfy `ProcessRunsTo` producing the same logical `syscallTrace` (`syscOf inputs`) and
    identical observable outcomes (`outPost inputs`), then `ElfSyscallEquiv` holds. -/
theorem elfSyscallEquiv_of_runsTo
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    (hparse₁ : ElfImage.parse elf₁ = .ok img₁)
    (hparse₂ : ElfImage.parse elf₂ = .ok img₂)
    (hload₁ : ∀ inputs, valid inputs → ∃ s0, img₁.loadState inputs = .ok s0)
    (hload₂ : ∀ inputs, valid inputs → ∃ s0, img₂.loadState inputs = .ok s0)
    (hrun₁ : ∀ inputs s0, valid inputs → img₁.loadState inputs = .ok s0 →
      ProcessRunsTo Program.pureMem s0 (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace tr = syscOf inputs))
    (hrun₂ : ∀ inputs s0, valid inputs → img₂.loadState inputs = .ok s0 →
      ProcessRunsTo Program.pureMem s0 (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace tr = syscOf inputs))
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquiv elf₁ elf₂ valid := by
  refine ⟨img₁, img₂, hparse₁, hparse₂, fun inputs hv => ?_⟩
  obtain ⟨s0₁, hl₁⟩ := hload₁ inputs hv
  obtain ⟨s0₂, hl₂⟩ := hload₂ inputs hv
  have hr₁ := hrun₁ inputs s0₁ hv hl₁
  have hr₂ := hrun₂ inputs s0₂ hv hl₂
  refine ⟨s0₁, s0₂, hl₁, hl₂,
    processRunsTo_mono hr₁ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    processRunsTo_mono hr₂ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    fun out₁ tr₁ out₂ tr₂ hex₁ hex₂ => ?_⟩
  obtain ⟨ho₁, hs₁⟩ := processRunsTo_exitsWithTrace_spec hr₁ hex₁
  obtain ⟨ho₂, hs₂⟩ := processRunsTo_exitsWithTrace_spec hr₂ hex₂
  obtain ⟨he, hsig, hout, herr, hfs⟩ := hobs_eq inputs out₁ out₂ hv ho₁ ho₂
  exact ⟨hs₁.trans hs₂.symm, he, hsig, hout, herr, hfs⟩

end AtomSep.Effects

end
