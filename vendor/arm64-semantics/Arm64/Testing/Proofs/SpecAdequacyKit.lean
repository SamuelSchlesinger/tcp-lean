/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted
public import Specs.Dsl

/-!
# Supporting Adequacy Kit (`Arm64.Testing.Proofs.SpecAdequacyKit`)

- **Layer / Role**: Untrusted test infrastructure (`Lib::Arm64Testing`, `Role::Test`, outside the
  TCB). Depends solely on `Arm64.Trusted` and `Specs.Dsl` (zero `ProofLib` imports, zero
  `allowUnsafeReducibility`).
- **Purpose**: Proves determinism of `Arm64.Step`, first-return `StepsUntil` pinning under
  sentinel/unaligned `X30`, rest-of-the-world frame construction (`frameHeap`, `frameOf`,
  `SupportedIn`, `sat_with_frame`, `frame_preserved`), byte-heap materialization (`bytes_heap`,
  `memRegion_heap`, `readBytes_of_sat`, `read64_of_sat`), generic operational adequacy drivers
  (`subroutine_ok_adequacy`, `elfLib_subroutineOk_unfold_proof`), per-shape adequacy corollaries,
  and a concrete negative counterexample (`badRet_not_subroutine_ok_proof`) consumed by
  [`SpecAdequacyTour.lean`](../Tours/SpecAdequacyTour.lean).
-/

set_option autoImplicit false

public section

namespace Arm64.Testing.SpecAdequacyTour

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Small-Step Properties, Demonic `StepReaches`, & Pre-Outcome Safety -/

/-- Every constructor of `Arm64.Step` requires `s.status = .Running`, so non-`Running` states
    (`.Exception`, `.Halted`, `.Panicked`, `.Exited`, `.OutOfMemory`) are terminal. -/
theorem step_status_running_proof {prog : Program} {s s' : State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

/-- Whenever `prog.fetchMem s.mem s.pc = none`, any `Step` from `s` uniquely halts
    (`{ s with status := .Halted }`). -/
theorem step_eq_halted_of_fetch_none {prog : Program} {s s' : State}
    (h : Step prog s s') (hfetch : prog.fetchMem s.mem s.pc = none) :
    s' = { s with status := .Halted } := by
  cases h with
  | exec _ hf _ => rw [hfetch] at hf; cases hf
  | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
  | halt_unmapped _ _ => rfl

/-- Whenever `prog.fetchMem s.mem s.pc = some inst` with `inst ≠ .system false 0#16` (any non-`SVC #0`
    instruction), `Step prog s s'` uniquely yields `s' = execInstPure inst s`. -/
theorem step_eq_execInstPure_of_fetch {prog : Program} {s s' : State} {inst : Instr}
    (h : Step prog s s') (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hnot_svc : inst ≠ .system false 0#16) :
    s' = execInstPure inst s := by
  cases h with
  | exec _ hf _ => rw [hfetch] at hf; injection hf with heq; subst heq; rfl
  | exec_svc _ hf _ => rw [hfetch] at hf; injection hf with heq; exact absurd heq hnot_svc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

/-- Non-`SVC #0` small-step determinism: from any state `s` whose fetched instruction is not
    `SVC #0` (or at any unmapped PC), `Arm64.Step` has at most one successor. -/
theorem step_deterministic_non_svc_proof {prog : Program} {s s₁ s₂ : State}
    (hnot_svc : prog.fetchMem s.mem s.pc ≠ some (.system false 0#16))
    (h1 : Step prog s s₁) (h2 : Step prog s s₂) : s₁ = s₂ := by
  cases h1 with
  | exec _ hf1 hns1 =>
    exact (step_eq_execInstPure_of_fetch h2 hf1 hns1).symm
  | exec_svc _ hf1 _ =>
    exact absurd hf1 hnot_svc
  | halt_unmapped _ hf1 =>
    exact (step_eq_halted_of_fetch_none h2 hf1).symm

/-- Monotonicity of demonic reachability `StepReaches`. -/
theorem stepReaches_mono {prog : Program} {p q : State → Prop} {s : State}
    (hpq : ∀ s', p s' → q s') (h : StepReaches prog p s) :
    StepReaches prog q s := by
  induction h with
  | here hdone => exact .here (hpq _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Any demonic `StepReaches prog done s₀` proof witnesses at least one finite `Steps` trace
    reaching a state `sf` satisfying `done sf`. -/
theorem stepReaches_exists_proof {prog : Program} {done : State → Prop} {s₀ : State}
    (h : StepReaches prog done s₀) :
    ∃ sf : State, Steps prog s₀ sf ∧ done sf := by
  induction h with
  | here hdone => exact ⟨_, Steps.refl _, hdone⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hs'⟩ := hprog
    obtain ⟨sf, hsteps, hdone⟩ := ih s' hs'
    exact ⟨sf, Steps.step hs' hsteps, hdone⟩

/-- Because `StepReaches prog done s₀` requires every execution branch to remain `.Running` with at
    least one enabled `Step` until hitting `done`, every reachable state `t` either is still
    `.Running` (with a next step) or has already passed through a `done` state `sf` on its branch. -/
theorem stepReaches_no_fault_before_done_proof {prog : Program} {done : State → Prop} {s₀ : State}
    (h : StepReaches prog done s₀) :
    ∀ t : State, Steps prog s₀ t →
      (t.status = .Running ∧ ∃ t', Step prog t t') ∨
      ∃ sf : State, Steps prog s₀ sf ∧ done sf ∧ Steps prog sf t := by
  induction h with
  | @here s hdone =>
    intro t ht
    exact Or.inr ⟨s, Steps.refl s, hdone, ht⟩
  | @step s hrun hprog _ ih =>
    intro t ht
    cases ht with
    | refl _ => exact Or.inl ⟨hrun, hprog⟩
    | @step _ mid _ h1 hrest =>
      rcases ih mid h1 t hrest with hrun' | ⟨sf, hmsf, hdone, hsft⟩
      · exact Or.inl hrun'
      · exact Or.inr ⟨sf, Steps.step h1 hmsf, hdone, hsft⟩

/-- A non-`.Running` state cannot take any step, so `Steps prog s t` forces `t = s`. -/
theorem steps_eq_of_not_running {prog : Program} {s t : State}
    (hnot : s.status ≠ .Running) (h : Steps prog s t) : t = s := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact absurd (step_status_running_proof hs) hnot

/-- Helper transitivity for `Steps`. -/
theorem steps_trans {prog : Program} {a b c : State}
    (h1 : Steps prog a b) (h2 : Steps prog b c) : Steps prog a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- If `s₀.status = .Running` and `s₀.readReg64 .x30 = s₀.pc`, then `SubroutineStop s₀ s₀` holds
    immediately (in zero steps). -/
theorem stepsUntil_subroutineStop_eq_self_of_lr_eq_pc_proof {s₀ : State}
    (_h_run : s₀.status = .Running) (_h_lr : s₀.readReg64 .x30 = s₀.pc) :
    StepsUntil Program.pureMem (SubroutineStop s₀) s₀ s₀ :=
  StepsUntil.refl s₀

/-- Any `StepReaches Program.pureMem done s₀` reaching non-`.Halted` `SubroutineStop` outcomes yields
    a first-stop `StepsUntil Program.pureMem (SubroutineStop s₀) s₀ sf` trace whenever `X30` is a
    non-executable sentinel address along the run (`fetchMem u.mem lr = none` at every reached state
    with `u.pc = lr`). -/
theorem stepReaches_to_stepsUntil_sentinel {s₀ : State} {done : State → Prop}
    (h_done_not_halted : ∀ sf, done sf → sf.status ≠ .Halted)
    (h_sent : ∀ u : State, Steps Program.pureMem s₀ u →
      u.pc = s₀.readReg64 .x30 → Program.pureMem.fetchMem u.mem u.pc = none)
    (h_reach : StepReaches Program.pureMem done s₀) :
    ∃ sf : State,
      StepsUntil Program.pureMem (SubroutineStop s₀) s₀ sf ∧ done sf := by
  suffices ∀ {u : State}, Steps Program.pureMem s₀ u → StepReaches Program.pureMem done u →
      ∃ sf : State, StepsUntil Program.pureMem (SubroutineStop s₀) u sf ∧ done sf from
    this (Steps.refl s₀) h_reach
  intro u hsu hru
  induction hru with
  | @here a hdone =>
    exact ⟨a, StepsUntil.refl a, hdone⟩
  | @step a hrun hprog hnext ih =>
    obtain ⟨b, hab⟩ := hprog
    have hnot_stop : ¬ SubroutineStop s₀ a := by
      intro hstop_a
      rcases hstop_a with ⟨hpc_a, _, _⟩ | hpan | ⟨_, hex⟩ | hoom
      · have hfetch : Program.pureMem.fetchMem a.mem a.pc = none := h_sent a hsu hpc_a
        have hb_eq : b = { a with status := .Halted } :=
          step_eq_halted_of_fetch_none hab hfetch
        have hrb := hnext b hab
        rw [hb_eq] at hrb
        cases hrb with
        | here hdone_b => exact h_done_not_halted _ hdone_b rfl
        | step hrun_b _ _ => cases hrun_b
      · rw [hrun] at hpan; cases hpan
      · rw [hrun] at hex; cases hex
      · rw [hrun] at hoom; cases hoom
    obtain ⟨sf, huntil, hdone⟩ := ih b hab (steps_trans hsu (.step hab (.refl _)))
    exact ⟨sf, StepsUntil.step hnot_stop hab huntil, hdone⟩

/-- Any unaligned return address (`(s₀.readReg64 .x30).toNat % 4 ≠ 0`) is automatically a
    non-executable sentinel under `Program.pureMem.fetchMem`. -/
theorem unaligned_lr_is_sentinel {s₀ : State}
    (h_unalign : (s₀.readReg64 .x30).toNat % 4 ≠ 0) :
    ∀ u : State, Steps Program.pureMem s₀ u →
      u.pc = s₀.readReg64 .x30 → Program.pureMem.fetchMem u.mem u.pc = none := by
  intro u _ hpc
  unfold CpuProgram.fetchMem
  rw [hpc]
  simp [h_unalign]

/-! ## 2. Basic `Specs.Dsl.Heap` Algebra Helpers -/

private theorem heap_eq {h₁ h₂ : Heap}
    (hp : h₁.phys = h₂.phys) (ha : h₁.auth = h₂.auth) (hf : h₁.frag = h₂.frag) : h₁ = h₂ := by
  cases h₁; cases h₂; cases hp; cases ha; cases hf; rfl

private theorem heap_union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

private theorem heap_union_empty_right (h : Heap) : h.union Heap.empty = h := by
  cases h with | mk p au fr =>
    refine heap_eq ?_ ?_ ?_
    · funext a; dsimp only [Heap.union, Heap.empty]; cases p a <;> rfl
    · funext γ; dsimp only [Heap.union, Heap.empty]; cases au γ <;> rfl
    · funext γ; funext k; dsimp only [Heap.union, Heap.empty]; cases fr γ k <;> rfl

private theorem heap_union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  cases h₁ with | mk p1 a1 f1 =>
  cases h₂ with | mk p2 a2 f2 =>
  cases h₃ with | mk p3 a3 f3 =>
    refine heap_eq ?_ ?_ ?_
    · funext a; dsimp only [Heap.union]; cases p1 a <;> rfl
    · funext γ; dsimp only [Heap.union]; cases a1 γ <;> rfl
    · funext γ; funext k; dsimp only [Heap.union]; cases f1 γ k <;> rfl

private theorem heap_union_comm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  refine heap_eq ?_ ?_ ?_
  · funext x
    dsimp only [Heap.union]
    rcases hd.1 x with h1n | h2n | ⟨b, h1r, h2r⟩
    · rw [h1n]; cases h₂.phys x <;> rfl
    · rw [h2n]; cases h₁.phys x <;> rfl
    · rw [h1r, h2r]
  · funext γ
    dsimp only [Heap.union]
    rcases hd.2.1 γ with h1n | h2n
    · rw [h1n]; cases h₂.auth γ <;> rfl
    · rw [h2n]; cases h₁.auth γ <;> rfl
  · funext γ; funext k
    dsimp only [Heap.union]
    rcases hd.2.2.1 γ k with h1n | h2n
    · rw [h1n]; cases h₂.frag γ k <;> rfl
    · rw [h2n]; cases h₁.frag γ k <;> rfl

/-- Empty `Heap` matches every `Memory`. -/
theorem heap_matches_empty (m : Memory) : Heap.empty.Matches m :=
  ⟨(fun _ _ h => by cases h),
   ⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
   fun _ => ⟨0, fun _ _ => rfl⟩,
   (fun _ _ _ _ h _ => by cases h)⟩

private theorem heap_disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ h' => by
     rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
     · cases h1
     · cases h2⟩

/-! ## 3. Rest-of-the-World Frame & Footprint Support (`Specs.Dsl.Heap`) -/

/-- The "rest of the world" partial heap for footprint `fp` in memory `m`: every byte outside `fp`
    that is readable and non-`MADV_FREE` (`isLazyFree = false`) in `m`, holding its current value. -/
@[expose] def frameHeap (fp : BitVec 64 → Prop) [DecidablePred fp] (m : Memory) : Heap :=
  { phys := fun a =>
      if fp a ∨ m.isLazyFree a = true then none
      else if m.perm a = some Perm.rw then some (.rw (m.read8 a))
      else if (m.perm a).r then some (.ro (m.read8 a))
      else none }

/-- Singleton `SepProp` matching exactly `frameHeap fp m`. -/
@[expose] def frameOf (fp : BitVec 64 → Prop) [DecidablePred fp] (m : Memory) : SepProp :=
  ⟨fun h => h = frameHeap fp m⟩

/-- `P` only ever owns physical bytes inside `fp` and carries no ghost resources. -/
@[expose] def SupportedIn (P : SepProp) (fp : BitVec 64 → Prop) : Prop :=
  ∀ h : Heap, P.holds h →
    (∀ a, ¬ fp a → h.phys a = none) ∧
    h.auth = (fun _ => none) ∧
    h.frag = (fun _ _ => none)

private theorem metaReadable_of_isLazyFree_false {m : Memory} {a : BitVec 64}
    (h : m.isLazyFree a = false) : m.metaReadable a = true := by
  unfold Mem.isLazyFree at h
  unfold Mem.metaReadable
  cases hc : m.cells a with
  | none => rfl
  | some cell =>
    cases cell with
    | mk pm b =>
      cases pm with
      | none => rfl
      | some pv =>
        rw [hc] at h
        change !pv.2.lazyFree = true
        simp [h]

/-- If `P` holds on a heap matching `m` and supported in `fp`, then `m ⊨ P ∗ frameOf fp m`. -/
theorem sat_with_frame {P : SepProp} {fp : BitVec 64 → Prop} [DecidablePred fp] {m : Memory}
    (hP : ∃ h, P.holds h ∧ h.Matches m) (hs : SupportedIn P fp) : m ⊨ P ∗ frameOf fp m := by
  obtain ⟨h, hPh, hm⟩ := hP
  obtain ⟨hfp, hauth, hfrag⟩ := hs h hPh
  refine ⟨h.union (frameHeap fp m), ⟨h, frameHeap fp m, ?_, rfl, hPh, rfl⟩, ?_⟩
  · refine ⟨fun a => ?_, fun _ => Or.inr rfl, fun _ _ => Or.inr rfl, fun _ _ _ _ h' => ?_⟩
    · by_cases hfa : fp a
      · exact Or.inr (Or.inl (by simp [frameHeap, hfa]))
      · exact Or.inl (hfp a hfa)
    · rcases h' with ⟨_, hfv⟩ | ⟨ha, _⟩
      · cases hfv
      · cases ha
  · refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
    · dsimp only [Heap.union] at hc
      cases hha : h.phys a with
      | some c' =>
        rw [hha] at hc; injection hc with heq; subst heq
        exact hm.1 a c' hha
      | none =>
        rw [hha] at hc
        simp only [frameHeap] at hc
        split at hc
        · cases hc
        · rename_i hnot
          have hlf : m.isLazyFree a = false := by
            cases h0 : m.isLazyFree a <;> simp_all
          have hmr : m.metaReadable a = true := metaReadable_of_isLazyFree_false hlf
          split at hc
          · cases hc; exact ⟨rfl, by assumption, hmr⟩
          · split at hc
            · cases hc; exact ⟨rfl, by assumption, hmr⟩
            · cases hc
    · refine ⟨0, fun γ _ => ⟨?_, fun k => ?_⟩⟩
      · dsimp only [Heap.union]; rw [hauth]; rfl
      · dsimp only [Heap.union]; rw [hfrag]; rfl
    · intro γ; refine ⟨0, fun k _ => ?_⟩
      dsimp only [Heap.union]; rw [hfrag]; rfl
    · intro γ mm k v ha
      dsimp only [Heap.union] at ha; rw [hauth] at ha; cases ha

/-- If the final memory `mf` satisfies `Q ∗ frameOf fp m`, then every readable non-`MADV_FREE` byte
    of `m` outside `fp` retains its exact value in `mf`. -/
theorem frame_preserved {Q : SepProp} {fp : BitVec 64 → Prop} [DecidablePred fp] {m mf : Memory}
    (h : mf ⊨ Q ∗ frameOf fp m) :
    ∀ a, ¬ fp a → (m.perm a).r = true → m.isLazyFree a = false → mf.read8 a = m.read8 a := by
  obtain ⟨_, ⟨hq, hr, hd, rfl, _, hfr⟩, hm⟩ := h
  change hr = frameHeap fp m at hfr
  subst hfr
  intro a hfa hra hlf
  have hfr_cell : (frameHeap fp m).phys a =
      if m.perm a = some Perm.rw then some (.rw (m.read8 a)) else some (.ro (m.read8 a)) := by
    simp [frameHeap, hfa, hlf, hra]
  by_cases hrw : m.perm a = some Perm.rw
  · simp only [hrw, ↓reduceIte] at hfr_cell
    have hhq_none : hq.phys a = none := by
      rcases hd.1 a with h1 | h2 | ⟨_, _, h2⟩
      · exact h1
      · rw [hfr_cell] at h2; cases h2
      · rw [hfr_cell] at h2; cases h2
    have hu : (hq.union (frameHeap fp m)).phys a = some (.rw (m.read8 a)) := by
      dsimp only [Heap.union]; rw [hhq_none, hfr_cell]
    exact (hm.1 a (.rw (m.read8 a)) hu).1
  · simp only [hrw, ↓reduceIte] at hfr_cell
    cases hqa : hq.phys a with
    | none =>
      have hu : (hq.union (frameHeap fp m)).phys a = some (.ro (m.read8 a)) := by
        dsimp only [Heap.union]; rw [hqa, hfr_cell]
      exact (hm.1 a (.ro (m.read8 a)) hu).1
    | some c =>
      rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
      · rw [hqa] at h1; cases h1
      · rw [hfr_cell] at h2; cases h2
      · rw [hfr_cell] at h2; injection h2 with h2'; injection h2' with hb
        subst hb
        have hu : (hq.union (frameHeap fp m)).phys a = some (.ro (m.read8 a)) := by
          dsimp only [Heap.union]; rw [h1]
        exact (hm.1 a (.ro (m.read8 a)) hu).1

/-! ## 4. Footprint Support & Byte-Heap Lemmas -/

theorem supp_emp (fp : BitVec 64 → Prop) : SupportedIn emp fp := by
  intro h hh; change h = Heap.empty at hh; subst hh
  exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem supp_pointsTo8 (a : BitVec 64) (v : BitVec 8) : SupportedIn (a ↦₈ v) (· = a) := by
  intro h hh; change h = Heap.singleton a v at hh; subst hh
  exact ⟨fun x hx => by simp [Heap.singleton, hx], rfl, rfl⟩

theorem supp_sepConj {P Q : SepProp} {fp fq : BitVec 64 → Prop}
    (hp : SupportedIn P fp) (hq : SupportedIn Q fq) :
    SupportedIn (P ∗ Q) (fun x => fp x ∨ fq x) := by
  intro h hh
  obtain ⟨h₁, h₂, _, h_eq, hP, hQ⟩ := hh
  subst h_eq
  obtain ⟨hp1, ha1, hf1⟩ := hp h₁ hP
  obtain ⟨hq1, ha2, hf2⟩ := hq h₂ hQ
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · simp only [not_or] at hx
    dsimp only [Heap.union]; rw [hp1 x hx.1, hq1 x hx.2]
  · funext γ; dsimp only [Heap.union]; rw [ha1, ha2]
  · funext γ k; dsimp only [Heap.union]; rw [hf1, hf2]

theorem supp_mono {P : SepProp} {fp fq : BitVec 64 → Prop}
    (hp : SupportedIn P fp) (himp : ∀ x, fp x → fq x) : SupportedIn P fq :=
  fun h hP => ⟨fun x hx => (hp h hP).1 x (fun h' => hx (himp x h')), (hp h hP).2⟩

theorem supp_pure_sepConj {φ : Prop} {P : SepProp} {fp : BitVec 64 → Prop}
    (hp : SupportedIn P fp) : SupportedIn (⌜φ⌝ ∗ P) fp := by
  intro h hh
  obtain ⟨h₁, h₂, _, h_eq, ⟨h1e, _⟩, hP⟩ := hh
  subst h_eq; subst h1e
  obtain ⟨hp1, ha1, hf1⟩ := hp h₂ hP
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · dsimp only [Heap.union, Heap.empty]; exact hp1 x hx
  · funext γ; dsimp only [Heap.union, Heap.empty]; exact congrFun ha1 γ
  · funext γ k; dsimp only [Heap.union, Heap.empty]; exact congrFun (congrFun hf1 γ) k

theorem supp_memRegion (base : BitVec 64) (len : Nat) :
    SupportedIn (memRegion base len) (InRegion base len) := by
  intro h ⟨m, hm⟩
  change h = regionHeap base len m at hm; subst hm
  exact ⟨fun a ha => by simp [regionHeap, ha], rfl, rfl⟩

theorem supp_stackFrame (s0 : State) (len : Nat) :
    SupportedIn (stackFrame s0 len) (InRegion (s0.sp - BitVec.ofNat 64 len) len) :=
  supp_memRegion _ _

private theorem inRegion_succ_of_add_one {a x : BitVec 64} {n : Nat}
    (h : InRegion (a + 1#64) n x) : InRegion a (n + 1) x := by
  unfold InRegion at h ⊢
  have h1 : x - a = (x - (a + 1#64)) + 1#64 := by bv_omega
  rw [h1]
  have hlt : (x - (a + 1#64)).toNat < 2 ^ 64 := (x - (a + 1#64)).isLt
  have hne : (x - (a + 1#64)).toNat + 1 < 2 ^ 64 ∨ (x - (a + 1#64)).toNat + 1 = 2 ^ 64 := by omega
  rcases hne with hlt2 | heq2
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt2]
    omega
  · have hz : (x - (a + 1#64)) + 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), heq2]
      rfl
    rw [hz]; simp

theorem supp_pointsToBytes (a : BitVec 64) (bs : List (BitVec 8)) :
    SupportedIn (a ↦ₛ bs) (InRegion a bs.length) := by
  induction bs generalizing a with
  | nil => exact supp_emp _
  | cons b bs ih =>
    refine supp_mono (supp_sepConj (supp_pointsTo8 a b) (ih (a + 1#64))) ?_
    rintro x (rfl | hx)
    · simp [InRegion]
    · exact inRegion_succ_of_add_one hx

theorem supp_pointsTo64 (a v : BitVec 64) : SupportedIn (a ↦₆₄ v) (InRegion a 8) := by
  unfold pointsTo64
  refine supp_mono
    (supp_sepConj (supp_pointsTo8 _ _)
      (supp_sepConj (supp_pointsTo8 _ _)
        (supp_sepConj (supp_pointsTo8 _ _)
          (supp_sepConj (supp_pointsTo8 _ _)
            (supp_sepConj (supp_pointsTo8 _ _)
              (supp_sepConj (supp_pointsTo8 _ _)
                (supp_sepConj (supp_pointsTo8 _ _) (supp_pointsTo8 _ _)))))))) ?_
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold InRegion; bv_omega)

theorem Memory.readBytes_length (m : Memory) (a : BitVec 64) (n : Nat) :
    (m.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [Mem.readBytes, ih]

/-- Materialize `a ↦ₛ m.readBytes a n` from a writable, non-`MADV_FREE` region `[a, a + n)`. -/
theorem bytes_heap (m : Memory) (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    (hrw : ∀ x, InRegion a n x → m.perm x = some Perm.rw ∧ m.isLazyFree x = false) :
    ∃ h, (a ↦ₛ m.readBytes a n).holds h ∧ h.Matches m := by
  induction n generalizing a with
  | zero => exact ⟨Heap.empty, rfl, heap_matches_empty m⟩
  | succ n ih =>
    obtain ⟨h', hP, hm⟩ := ih (a + 1#64) (by omega) (fun x hx => hrw x (inRegion_succ_of_add_one hx))
    have hsupp := supp_pointsToBytes (a + 1#64) (m.readBytes (a + 1#64) n) h' hP
    have ha_not_in : ¬ InRegion (a + 1#64) (m.readBytes (a + 1#64) n).length a := by
      rw [Memory.readBytes_length]
      unfold InRegion
      have : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by bv_omega
      omega
    have hh'_a : h'.phys a = none := hsupp.1 a ha_not_in
    refine ⟨(Heap.singleton a (m.read8 a)).union h',
      ⟨Heap.singleton a (m.read8 a), h', ?_, rfl, rfl, hP⟩, ?_⟩
    · refine ⟨fun x => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h' => ?_⟩
      · by_cases hx : x = a
        · subst hx; exact Or.inr (Or.inl hh'_a)
        · exact Or.inl (by simp [Heap.singleton, hx])
      · rcases h' with ⟨h1, _⟩ | ⟨h2, _⟩
        · cases h1
        · rw [hsupp.2.1] at h2; cases h2
    · refine ⟨fun x c hc => ?_, ?_, ?_, ?_⟩
      · dsimp only [Heap.union] at hc
        cases h1 : (Heap.singleton a (m.read8 a)).phys x with
        | some c1 =>
          rw [h1] at hc; injection hc with heq; subst heq
          simp only [Heap.singleton] at h1
          split at h1
          · rename_i hxa
            have hxa' : x = a := by simpa using hxa
            subst hxa'; injection h1 with h1'; subst h1'
            have hrw0 := hrw x (by simp [InRegion])
            exact ⟨rfl, hrw0.1, metaReadable_of_isLazyFree_false hrw0.2⟩
          · cases h1
        | none => rw [h1] at hc; exact hm.1 x c hc
      · refine ⟨0, fun γ _ => ⟨?_, fun k => ?_⟩⟩
        · dsimp only [Heap.union, Heap.singleton]; rw [hsupp.2.1]
        · dsimp only [Heap.union, Heap.singleton]; rw [hsupp.2.2]
      · intro γ; refine ⟨0, fun k _ => ?_⟩
        dsimp only [Heap.union, Heap.singleton]; rw [hsupp.2.2]
      · intro γ mm k v ha
        dsimp only [Heap.union, Heap.singleton] at ha; rw [hsupp.2.1] at ha; cases ha

/-- Materialize `memRegion base len` from a writable, non-`MADV_FREE` region `[base, base + len)`. -/
theorem memRegion_heap (m : Memory) (base : BitVec 64) (len : Nat)
    (hrw : ∀ x, InRegion base len x → m.perm x = some Perm.rw ∧ m.isLazyFree x = false) :
    ∃ h, (memRegion base len).holds h ∧ h.Matches m := by
  let m0 : Mem Unit := ⟨fun a => some (none, m.read8 a)⟩
  refine ⟨regionHeap base len m0, ⟨m0, rfl⟩,
    fun a c hc => ?_,
    ⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
    fun _ => ⟨0, fun _ _ => rfl⟩,
    fun _ _ _ _ h _ => nomatch h⟩
  simp only [regionHeap] at hc
  split at hc
  · rename_i hin; injection hc with hc'; subst hc'
    exact ⟨rfl, (hrw a hin).1, metaReadable_of_isLazyFree_false (hrw a hin).2⟩
  · cases hc

theorem heap_pure_sepConj {φ : Prop} {P : SepProp} {m : Memory}
    (hφ : φ) (hP : ∃ h, P.holds h ∧ h.Matches m) :
    ∃ h, (⌜φ⌝ ∗ P).holds h ∧ h.Matches m := by
  obtain ⟨h, hh, hm⟩ := hP
  exact ⟨h, ⟨Heap.empty, h, heap_disjoint_empty_left h, (heap_union_empty_left h).symm, ⟨rfl, hφ⟩, hh⟩, hm⟩

theorem heap_sepConj {P Q : SepProp} {fp fq : BitVec 64 → Prop} {m : Memory}
    (hp : SupportedIn P fp) (hq : SupportedIn Q fq)
    (hdisj : ∀ x, fp x → ¬ fq x)
    (hP : ∃ h, P.holds h ∧ h.Matches m) (hQ : ∃ h, Q.holds h ∧ h.Matches m) :
    ∃ h, (P ∗ Q).holds h ∧ h.Matches m := by
  obtain ⟨h₁, hPh₁, hm₁⟩ := hP
  obtain ⟨h₂, hQh₂, hm₂⟩ := hQ
  obtain ⟨hp1, ha1, hf1⟩ := hp h₁ hPh₁
  obtain ⟨hq1, ha2, hf2⟩ := hq h₂ hQh₂
  have hd : h₁.Disjoint h₂ := by
    refine ⟨fun x => ?_, fun _ => by rw [ha1]; exact Or.inl rfl,
      fun _ _ => by rw [hf1]; exact Or.inl rfl, fun _ _ _ _ h' => ?_⟩
    · by_cases hfx : fp x
      · exact Or.inr (Or.inl (hq1 x (hdisj x hfx)))
      · exact Or.inl (hp1 x hfx)
    · rcases h' with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [ha1] at h1; cases h1
      · rw [ha2] at h2; cases h2
  refine ⟨h₁.union h₂, ⟨h₁, h₂, hd, rfl, hPh₁, hQh₂⟩, ?_⟩
  refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
  · dsimp only [Heap.union] at hc
    cases h1a : h₁.phys a with
    | some c1 => rw [h1a] at hc; injection hc with heq; subst heq; exact hm₁.1 a c1 h1a
    | none => rw [h1a] at hc; exact hm₂.1 a c hc
  · refine ⟨0, fun γ _ => ⟨?_, fun k => ?_⟩⟩
    · dsimp only [Heap.union]; rw [ha1, ha2]
    · dsimp only [Heap.union]; rw [hf1, hf2]
  · intro γ; refine ⟨0, fun k _ => ?_⟩
    dsimp only [Heap.union]; rw [hf1, hf2]
  · intro γ mm k v ha
    dsimp only [Heap.union] at ha; rw [ha1, ha2] at ha; cases ha

theorem sat_pure_sepConj {φ : Prop} {Q R : SepProp} {m : Memory}
    (h : m ⊨ (⌜φ⌝ ∗ Q) ∗ R) : φ ∧ (m ⊨ Q ∗ R) := by
  obtain ⟨_, ⟨_, hR, hd1, rfl, ⟨h1, hQ, _, rfl, ⟨rfl, hφ⟩, hQh⟩, hRh⟩, hm⟩ := h
  rw [heap_union_empty_left] at hd1 hm
  exact ⟨hφ, ⟨hQ.union hR, ⟨hQ, hR, hd1, rfl, hQh, hRh⟩, hm⟩⟩

theorem readBytes_of_sat {a : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {m : Memory}
    (h : m ⊨ (a ↦ₛ bs) ∗ R) : m.readBytes a bs.length = bs := by
  induction bs generalizing a R with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨_, ⟨_, hR, hd1, rfl, ⟨hb, hbs, hd2, rfl, hbh, hbsh⟩, hRh⟩, hm⟩ := h
    change hb = Heap.singleton a b at hbh; subst hbh
    have hb_read : m.read8 a = b :=
      (hm.1 a (.rw b) (by simp [Heap.union, Heap.singleton])).1
    have hd_bs_R : hbs.Disjoint hR := by
      refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ mm k v h' => hd1.2.2.2 γ mm k v h'⟩
      · rcases hd1.1 x with h1n | hRn | ⟨v', h1ro, hRro⟩
        · dsimp only [Heap.union] at h1n
          cases hba : (Heap.singleton a b).phys x with
          | some _ => rw [hba] at h1n; cases h1n
          | none => rw [hba] at h1n; exact Or.inl h1n
        · exact Or.inr (Or.inl hRn)
        · dsimp only [Heap.union] at h1ro
          cases hba : (Heap.singleton a b).phys x with
          | some _ =>
            rw [hba] at h1ro; injection h1ro with hce; subst hce
            simp [Heap.singleton] at hba
          | none => rw [hba] at h1ro; exact Or.inr (Or.inr ⟨v', h1ro, hRro⟩)
      · exact hd1.2.1 γ
      · exact hd1.2.2.1 γ k
    have hm_bs_R : (hbs.union hR).Matches m := by
      refine ⟨fun x c hc => ?_, hm.2.1, hm.2.2.1, hm.2.2.2⟩
      by_cases hx : x = a
      · subst hx
        have hbs_none : hbs.phys x = none := by
          rcases hd2.1 x with h1 | h2 | ⟨_, h1, _⟩
          · simp [Heap.singleton] at h1
          · exact h2
          · simp [Heap.singleton] at h1
        have hR_none : hR.phys x = none := by
          rcases hd1.1 x with h1 | h2 | ⟨_, h1, _⟩
          · simp [Heap.union, Heap.singleton] at h1
          · exact h2
          · simp [Heap.union, Heap.singleton] at h1
        dsimp only [Heap.union] at hc; rw [hbs_none, hR_none] at hc; cases hc
      · have hu : (((Heap.singleton a b).union hbs).union hR).phys x = some c := by
          dsimp only [Heap.union] at hc ⊢
          simp only [Heap.singleton, beq_iff_eq, hx, ↓reduceIte]
          exact hc
        exact hm.1 x c hu
    have hrest : m ⊨ ((a + 1#64) ↦ₛ bs) ∗ R :=
      ⟨hbs.union hR, ⟨hbs, hR, hd_bs_R, rfl, hbsh, hRh⟩, hm_bs_R⟩
    simp [Mem.readBytes, hb_read, ih hrest]

theorem readBytes8_eq (m : Memory) (a : BitVec 64) :
    m.readBytes a 8 = [(m.read64 a).extractLsb' 0 8, (m.read64 a).extractLsb' 8 8,
      (m.read64 a).extractLsb' 16 8, (m.read64 a).extractLsb' 24 8,
      (m.read64 a).extractLsb' 32 8, (m.read64 a).extractLsb' 40 8,
      (m.read64 a).extractLsb' 48 8, (m.read64 a).extractLsb' 56 8] := by
  simp only [Mem.readBytes, Mem.read64, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i hi
    simp only [BitVec.getElem_extractLsb']
    rw [← BitVec.getLsbD_eq_getElem]
    simp only [BitVec.getLsbD_append]
    repeat' split
    all_goals first | (exfalso; omega) | rfl | (congr 1 <;> omega)

theorem pointsTo64_of_bytes {a v : BitVec 64} {h : Heap}
    (hh : (a ↦ₛ [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8,
      v.extractLsb' 48 8, v.extractLsb' 56 8]).holds h) :
    (a ↦₆₄ v).holds h := by
  rcases hh with ⟨h0, _, hd0, rfl, hh0, h1, _, hd1, rfl, hh1, h2, _, hd2, rfl, hh2,
    h3, _, hd3, rfl, hh3, h4, _, hd4, rfl, hh4, h5, _, hd5, rfl, hh5,
    h6, _, hd6, rfl, hh6, h7, r7, _, rfl, hh7, hr7⟩
  change r7 = Heap.empty at hr7; subst hr7
  rw [heap_union_empty_right] at *
  unfold pointsTo64
  have e2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have e3 : a + 1#64 + 1#64 + 1#64 = a + 3#64 := by bv_omega
  have e4 : a + 1#64 + 1#64 + 1#64 + 1#64 = a + 4#64 := by bv_omega
  have e5 : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 5#64 := by bv_omega
  have e6 : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 6#64 := by bv_omega
  have e7 : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 7#64 := by bv_omega
  rw [e2] at hh2; rw [e3] at hh3; rw [e4] at hh4; rw [e5] at hh5; rw [e6] at hh6; rw [e7] at hh7
  simp only [BitVec.add_zero]
  exact ⟨h0, _, hd0, rfl, hh0, h1, _, hd1, rfl, hh1, h2, _, hd2, rfl, hh2,
    h3, _, hd3, rfl, hh3, h4, _, hd4, rfl, hh4, h5, _, hd5, rfl, hh5,
    h6, h7, hd6, rfl, hh6, hh7⟩

theorem read64_of_sat {a v : BitVec 64} {R : SepProp} {m : Memory}
    (h : m ⊨ (a ↦₆₄ v) ∗ R) : m.read64 a = v := by
  obtain ⟨_, ⟨_, hR, _, rfl,
    ⟨h0, _, _, rfl, hh0, h1, _, _, rfl, hh1, h2, _, _, rfl, hh2,
     h3, _, _, rfl, hh3, h4, _, _, rfl, hh4, h5, _, _, rfl, hh5,
     h6, h7, _, rfl, hh6, hh7⟩, _⟩, hm⟩ := h
  change h0 = Heap.singleton (a + 0#64) _ at hh0; subst hh0
  change h1 = Heap.singleton (a + 1#64) _ at hh1; subst hh1
  change h2 = Heap.singleton (a + 2#64) _ at hh2; subst hh2
  change h3 = Heap.singleton (a + 3#64) _ at hh3; subst hh3
  change h4 = Heap.singleton (a + 4#64) _ at hh4; subst hh4
  change h5 = Heap.singleton (a + 5#64) _ at hh5; subst hh5
  change h6 = Heap.singleton (a + 6#64) _ at hh6; subst hh6
  change h7 = Heap.singleton (a + 7#64) _ at hh7; subst hh7
  have hr : ∀ i : Nat, i < 8 → m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (i * 8) 8 := by
    intro i hi
    have hne : ∀ j k : Nat, j < 8 → k < 8 → j ≠ k →
        a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
      intro j k hj hk hjk heq
      have hjk' : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by bv_omega
      have : j = k := by
        have := congrArg BitVec.toNat hjk'
        simp only [BitVec.toNat_ofNat] at this
        omega
      exact hjk this
    have hcell :
        ((((Heap.singleton (a + 0#64) (v.extractLsb' 0 8)).union
          ((Heap.singleton (a + 1#64) (v.extractLsb' 8 8)).union
            ((Heap.singleton (a + 2#64) (v.extractLsb' 16 8)).union
              ((Heap.singleton (a + 3#64) (v.extractLsb' 24 8)).union
                ((Heap.singleton (a + 4#64) (v.extractLsb' 32 8)).union
                  ((Heap.singleton (a + 5#64) (v.extractLsb' 40 8)).union
                    ((Heap.singleton (a + 6#64) (v.extractLsb' 48 8)).union
                      (Heap.singleton (a + 7#64) (v.extractLsb' 56 8))))))))).union hR).phys
          (a + BitVec.ofNat 64 i)) = some (.rw (v.extractLsb' (i * 8) 8)) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Heap.union, Heap.singleton, hne]
    exact (hm.1 _ _ hcell).1
  dsimp only [Mem.read64]
  have hb0 := hr 0 (by omega)
  have hb1 := hr 1 (by omega)
  have hb2 := hr 2 (by omega)
  have hb3 := hr 3 (by omega)
  have hb4 := hr 4 (by omega)
  have hb5 := hr 5 (by omega)
  have hb6 := hr 6 (by omega)
  have hb7 := hr 7 (by omega)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

private theorem singleton_no_ro (a : BitVec 64) (v : BitVec 8) :
    ∀ x b, (Heap.singleton a v).phys x ≠ some (.ro b) := by
  intro x b h; simp [Heap.singleton] at h

private theorem union_no_ro {h₁ h₂ : Heap}
    (h1 : ∀ x b, h₁.phys x ≠ some (.ro b)) (h2 : ∀ x b, h₂.phys x ≠ some (.ro b)) :
    ∀ x b, (h₁.union h₂).phys x ≠ some (.ro b) := by
  intro x b hu; dsimp only [Heap.union] at hu
  cases hx : h₁.phys x with
  | some c => rw [hx] at hu; injection hu with hc; subst hc; exact h1 x b hx
  | none => rw [hx] at hu; exact h2 x b hu

private theorem pointsTo64_no_ro {a v : BitVec 64} {h : Heap} (hh : (a ↦₆₄ v).holds h) :
    ∀ x b, h.phys x ≠ some (.ro b) := by
  rcases hh with ⟨a0, _, _, rfl, e0, a1, _, _, rfl, e1, a2, _, _, rfl, e2,
    a3, _, _, rfl, e3, a4, _, _, rfl, e4, a5, _, _, rfl, e5,
    a6, a7, _, rfl, e6, e7⟩
  change a0 = Heap.singleton _ _ at e0; subst e0
  change a1 = Heap.singleton _ _ at e1; subst e1
  change a2 = Heap.singleton _ _ at e2; subst e2
  change a3 = Heap.singleton _ _ at e3; subst e3
  change a4 = Heap.singleton _ _ at e4; subst e4
  change a5 = Heap.singleton _ _ at e5; subst e5
  change a6 = Heap.singleton _ _ at e6; subst e6
  change a7 = Heap.singleton _ _ at e7; subst e7
  exact union_no_ro (singleton_no_ro _ _) (union_no_ro (singleton_no_ro _ _)
    (union_no_ro (singleton_no_ro _ _) (union_no_ro (singleton_no_ro _ _)
      (union_no_ro (singleton_no_ro _ _) (union_no_ro (singleton_no_ro _ _)
        (union_no_ro (singleton_no_ro _ _) (singleton_no_ro _ _)))))))

/-- Read `a ↦₆₄ v` from `m ⊨ ((a ↦₆₄ v) ∗ Q) ∗ R` when `Q` carries no ghost resources. -/
private theorem read64_of_sat_left {a v : BitVec 64} {Q R : SepProp} {m : Memory}
    (hQ_noGhost : ∀ h, Q.holds h → h.auth = (fun _ => none) ∧ h.frag = (fun _ _ => none))
    (h : m ⊨ ((a ↦₆₄ v) ∗ Q) ∗ R) : m.read64 a = v := by
  obtain ⟨_, ⟨_, hR, hdR, rfl, ⟨h1, h2, hd12, rfl, h1h, h2h⟩, hRh⟩, hm⟩ := h
  have h1g := (supp_pointsTo64 a v h1 h1h).2
  have h2g := hQ_noGhost h2 h2h
  have h1nro := pointsTo64_no_ro h1h
  have hd2R : h2.Disjoint hR := by
    refine ⟨fun x => ?_, fun _ => by rw [h2g.1]; exact Or.inl rfl,
      fun _ _ => by rw [h2g.2]; exact Or.inl rfl, fun _ _ _ _ h' => ?_⟩
    · rcases hdR.1 x with h12n | hRn | ⟨b, h12r, hRr⟩
      · dsimp only [Heap.union] at h12n
        cases h1x : h1.phys x with
        | some _ => rw [h1x] at h12n; cases h12n
        | none => rw [h1x] at h12n; exact Or.inl h12n
      · exact Or.inr (Or.inl hRn)
      · dsimp only [Heap.union] at h12r
        cases h1x : h1.phys x with
        | some _ => rw [h1x] at h12r; exact absurd (h1x.trans h12r) (h1nro x b)
        | none => rw [h1x] at h12r; exact Or.inr (Or.inr ⟨b, h12r, hRr⟩)
    · rcases h' with ⟨h2a, _⟩ | ⟨_, h2f⟩
      · rw [h2g.1] at h2a; cases h2a
      · rw [h2g.2] at h2f; cases h2f
  have hd1_2R : h1.Disjoint (h2.union hR) := by
    refine ⟨fun x => ?_, fun _ => by rw [h1g.1]; exact Or.inl rfl,
      fun _ _ => by rw [h1g.2]; exact Or.inl rfl, fun _ _ _ _ h' => ?_⟩
    · cases h1x : h1.phys x with
      | none => exact Or.inl rfl
      | some _ =>
        have h2x : h2.phys x = none := by
          rcases hd12.1 x with hn | hn | ⟨b, h1r, _⟩
          · rw [h1x] at hn; cases hn
          · exact hn
          · exact absurd h1r (h1nro x b)
        have hRx : hR.phys x = none := by
          rcases hdR.1 x with hn | hn | ⟨b, h12r, _⟩
          · dsimp only [Heap.union] at hn; rw [h1x] at hn; cases hn
          · exact hn
          · dsimp only [Heap.union] at h12r; rw [h1x] at h12r
            exact absurd (h1x.trans h12r) (h1nro x b)
        exact Or.inr (Or.inl (by dsimp only [Heap.union]; rw [h2x, hRx]))
    · rcases h' with ⟨h1a, _⟩ | ⟨_, h1f⟩
      · rw [h1g.1] at h1a; cases h1a
      · rw [h1g.2] at h1f; cases h1f
  rw [heap_union_assoc] at hm
  exact read64_of_sat (R := Q ∗ R)
    ⟨h1.union (h2.union hR), ⟨h1, h2.union hR, hd1_2R, rfl, h1h, ⟨h2, hR, hd2R, rfl, h2h, hRh⟩⟩, hm⟩

/-! ## 5. Generic Operational Adequacy Drivers -/

/-- Instantiates `subroutine_ok` with the rest-of-the-world frame `R := frameOf fp s₀.mem` when
    panic, exit, and OOM are ruled out (`⌜False⌝`), yielding demonic `StepReaches Program.pureMem`,
    calling-convention preservation, and framed postcondition along every branch. -/
theorem subroutine_ok_adequacy {α : Type} {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {spec : Spec α} (h_ok : subroutine_ok codeLoaded entry spec)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝)
    (x : α) (fp : BitVec 64 → Prop) [DecidablePred fp] (s₀ : State)
    (h_aapcs : AapcsEntry s₀ entry) (h_wf : WellFormedEntry s₀) (h_code : codeLoaded s₀.mem)
    (h_pre : ∃ h, (spec.pre x s₀).holds h ∧ h.Matches s₀.mem)
    (h_supp : SupportedIn (spec.pre x s₀) fp) :
    StepReaches Program.pureMem (fun s' =>
      s'.status = .Running ∧
      s'.pc = s₀.readReg64 .x30 ∧
      s'.sp = s₀.sp ∧
      CalleeSavedPreserved s₀ s' ∧
      (s'.mem ⊨ spec.post x s₀ s' ∗ frameOf fp s₀.mem)) s₀ := by
  have hreach := h_ok x (frameOf fp s₀.mem) s₀ h_aapcs h_wf h_code (sat_with_frame h_pre h_supp)
  refine stepReaches_mono (fun s' hout => ?_) hreach
  rcases hout with ⟨⟨hpc, hsp, hrun⟩, ⟨⟨_, hcs⟩, _⟩, hpost⟩ | ⟨_, hpan⟩ | ⟨c, _, hex⟩ | ⟨_, hoom⟩
  · exact ⟨hrun, hpc, hsp, hcs, hpost⟩
  · rw [h_noPanic] at hpan
    obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hpan; exact hf.elim
  · rw [h_noExit] at hex
    obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hex; exact hf.elim
  · rw [h_noOom] at hoom
    obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hoom; exact hf.elim

/-- Unpacks `ElfLib.subroutineOk lib fnName spec` into `ElfImage.parse`, `findSymbolAddr?`,
    demonic `StepReaches Program.pureMem`, and the 4-way outcome disjunction. -/
theorem elfLib_subroutineOk_unfold_proof {α : Type} (lib : ElfLib) (fnName : String)
    (spec : Spec α) (h_ok : ElfLib.subroutineOk lib fnName spec) :
    ∃ img entry,
      ElfImage.parse lib.bytes = .ok img ∧
      findSymbolAddr? img fnName = some entry ∧
      ∀ (x : α) (R : SepProp) (s₀ : State),
        s₀.pc = entry →
        s₀.status = .Running →
        s₀.spAligned = true →
        WellFormedEntry s₀ →
        ElfCodeLoaded img s₀.mem →
        (s₀.mem ⊨ spec.pre x s₀ ∗ R) →
        StepReaches Program.pureMem (fun sf =>
          (sf.status = .Running ∧
            sf.pc = s₀.readReg64 .x30 ∧
            sf.sp = s₀.sp ∧
            CalleeSavedPreserved s₀ sf ∧
            (sf.mem ⊨ spec.post x s₀ sf ∗ R)) ∨
          (sf.status = .Panicked ∧ (sf.mem ⊨ spec.onPanic x s₀ sf ∗ R)) ∨
          (∃ code, sf.status = .Exited code ∧ (sf.mem ⊨ spec.onExit x code s₀ sf ∗ R)) ∨
          (sf.status = .OutOfMemory ∧ (sf.mem ⊨ spec.onOom x s₀ sf ∗ R))) s₀ := by
  obtain ⟨img, entry, hparse, hsym, hsub⟩ := h_ok
  refine ⟨img, entry, hparse, hsym, fun x R s₀ hpc hrun hsp hwf hcode hpre => ?_⟩
  refine stepReaches_mono (fun sf hout => ?_) (hsub x R s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre)
  rcases hout with ⟨⟨hfpc, hfsp, hfrun⟩, ⟨⟨_, hfcs⟩, _⟩, hpost⟩ | hpan | hex | hoom
  · exact Or.inl ⟨hfrun, hfpc, hfsp, hfcs, hpost⟩
  · exact Or.inr (Or.inl hpan)
  · exact Or.inr (Or.inr (Or.inl hex))
  · exact Or.inr (Or.inr (Or.inr hoom))

/-- First-return `StepsUntil` pinning for any `subroutine_ok` contract under a sentinel `X30`. -/
theorem subroutine_ok_stepsUntil_of_sentinel_lr_proof {α : Type} {codeLoaded : Memory → Prop}
    {entry : BitVec 64} {spec : Spec α} (h_ok : subroutine_ok codeLoaded entry spec)
    (x : α) (R : SepProp) (s₀ : State)
    (h_aapcs : AapcsEntry s₀ entry) (h_wf : WellFormedEntry s₀) (h_code : codeLoaded s₀.mem)
    (h_pre : s₀.mem ⊨ spec.pre x s₀ ∗ R)
    (h_sent : ∀ u : State, Steps Program.pureMem s₀ u →
      u.pc = s₀.readReg64 .x30 → Program.pureMem.fetchMem u.mem u.pc = none) :
    ∃ sf : State,
      StepsUntil Program.pureMem (SubroutineStop s₀) s₀ sf ∧
      SubroutineOutcome spec x R s₀ sf := by
  refine stepReaches_to_stepsUntil_sentinel ?_ h_sent
    (h_ok x R s₀ h_aapcs h_wf h_code h_pre)
  intro sf hout hhalt
  rcases hout with ⟨⟨_, _, hst⟩, _, _⟩ | ⟨hst, _⟩ | ⟨_, hst, _⟩ | ⟨hst, _⟩ <;>
    rw [hhalt] at hst <;> cases hst

/-! ## 6. Per-Shape Operational Adequacy Corollaries -/

theorem memSwap_spec_adequacy {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)}
    (h_ok : subroutine_ok codeLoaded entry spec)
    (h_pre : ∀ ptrA ptrB vA vB s0, spec.pre (ptrA, ptrB, vA, vB) s0 =
      (⌜s0.readReg64 .x0 = ptrA ∧ s0.readReg64 .x1 = ptrB⌝ ∗
        ((ptrA ↦₆₄ vA) ∗ (ptrB ↦₆₄ vB))) := by intros; rfl)
    (h_post : ∀ ptrA ptrB vA vB s0 sf, spec.post (ptrA, ptrB, vA, vB) s0 sf =
      ((ptrA ↦₆₄ vB) ∗ (ptrB ↦₆₄ vA)) := by intros; rfl)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝ := by intros; rfl) :
    ∀ (s₀ : State) (ptrA ptrB : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = ptrA →
      s₀.readReg64 .x1 = ptrB →
      (∀ a : BitVec 64, (a - ptrA).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - ptrB).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - ptrA).toNat < 8 → 8 ≤ (a - ptrB).toNat) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.mem.read64 ptrA = s₀.mem.read64 ptrB ∧
        s'.mem.read64 ptrB = s₀.mem.read64 ptrA ∧
        (∀ a : BitVec 64, 8 ≤ (a - ptrA).toNat → 8 ≤ (a - ptrB).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  intro s₀ ptrA ptrB hrun hpc hsp hwf hcode hx0 hx1 hrwA hrwB hdisj
  let vA := s₀.mem.read64 ptrA
  let vB := s₀.mem.read64 ptrB
  have hA : ∃ h, (ptrA ↦₆₄ vA).holds h ∧ h.Matches s₀.mem := by
    obtain ⟨h, hh, hm⟩ := bytes_heap s₀.mem ptrA 8 (by decide) hrwA
    rw [readBytes8_eq] at hh
    exact ⟨h, pointsTo64_of_bytes hh, hm⟩
  have hB : ∃ h, (ptrB ↦₆₄ vB).holds h ∧ h.Matches s₀.mem := by
    obtain ⟨h, hh, hm⟩ := bytes_heap s₀.mem ptrB 8 (by decide) hrwB
    rw [readBytes8_eq] at hh
    exact ⟨h, pointsTo64_of_bytes hh, hm⟩
  have hAB : ∃ h, ((ptrA ↦₆₄ vA) ∗ (ptrB ↦₆₄ vB)).holds h ∧ h.Matches s₀.mem :=
    heap_sepConj (supp_pointsTo64 ptrA vA) (supp_pointsTo64 ptrB vB)
      (fun x hx => by unfold InRegion at hx ⊢; have := hdisj x hx; omega) hA hB
  have hpre : ∃ h, (spec.pre (ptrA, ptrB, vA, vB) s₀).holds h ∧ h.Matches s₀.mem := by
    rw [h_pre]; exact heap_pure_sepConj ⟨hx0, hx1⟩ hAB
  have hsupp : SupportedIn (spec.pre (ptrA, ptrB, vA, vB) s₀)
      (fun x => InRegion ptrA 8 x ∨ InRegion ptrB 8 x) := by
    rw [h_pre]; exact supp_pure_sepConj (supp_sepConj (supp_pointsTo64 _ _) (supp_pointsTo64 _ _))
  refine stepReaches_mono (fun s' ⟨hst, hpc', hsp', hcs, hpost⟩ => ?_)
    (subroutine_ok_adequacy h_ok h_noPanic h_noExit h_noOom (ptrA, ptrB, vA, vB)
      (fun x => InRegion ptrA 8 x ∨ InRegion ptrB 8 x) s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre hsupp)
  rw [h_post] at hpost
  have hrA : s'.mem.read64 ptrA = vB :=
    read64_of_sat_left (fun h hh => (supp_pointsTo64 ptrB vA h hh).2) hpost
  have hpost_comm :
      s'.mem ⊨ ((ptrB ↦₆₄ vA) ∗ (ptrA ↦₆₄ vB)) ∗
        frameOf (fun x => InRegion ptrA 8 x ∨ InRegion ptrB 8 x) s₀.mem := by
    obtain ⟨_, ⟨_, hR, hdR, rfl, ⟨h1, h2, hd12, rfl, h1h, h2h⟩, hRh⟩, hm⟩ := hpost
    have hd21 : h2.Disjoint h1 :=
      ⟨fun a => by rcases hd12.1 a with h | h | ⟨b, h1', h2'⟩; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr ⟨b, h2', h1'⟩),
       fun γ => (hd12.2.1 γ).symm, fun γ k => (hd12.2.2.1 γ k).symm,
       fun γ mm k v h' => hd12.2.2.2 γ mm k v h'.symm⟩
    rw [heap_union_comm hd12] at hdR hm
    exact ⟨(h2.union h1).union hR, ⟨h2.union h1, hR, hdR, rfl, ⟨h2, h1, hd21, rfl, h2h, h1h⟩, hRh⟩, hm⟩
  have hrB : s'.mem.read64 ptrB = vA :=
    read64_of_sat_left (fun h hh => (supp_pointsTo64 ptrA vB h hh).2) hpost_comm
  refine ⟨hst, hpc', hsp', hcs, hrA, hrB, ?_⟩
  intro a haA haB hr hlf
  exact frame_preserved hpost a (by simp only [InRegion, not_or]; omega) hr hlf

/-- Generic operational adequacy for an in-place byte-slice transform (`c_spec`
    transforming `buf ↦ₛ bs` into `buf ↦ₛ f bs`). -/
theorem mapSlice_spec_adequacy {codeLoaded : Memory → Prop} {entry : BitVec 64}
    (f : List (BitVec 8) → List (BitVec 8)) (hf_len : ∀ bs, (f bs).length = bs.length)
    {spec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8))}
    (h_ok : subroutine_ok codeLoaded entry spec)
    (h_pre : ∀ buf len bs s0, spec.pre (buf, len, bs) s0 =
      (⌜s0.readReg64 .x0 = buf ∧ s0.readReg64 .x1 = len ∧
          len.toNat = bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (buf ↦ₛ bs)) := by intros; rfl)
    (h_post : ∀ buf len bs s0 sf, spec.post (buf, len, bs) s0 sf =
      (buf ↦ₛ f bs) := by intros; rfl)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝ := by intros; rfl) :
    ∀ (s₀ : State) (buf len : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = buf →
      s₀.readReg64 .x1 = len →
      buf.toNat + len.toNat ≤ 2 ^ 64 →
      (∀ a : BitVec 64, (a - buf).toNat < len.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.mem.readBytes buf len.toNat = f (s₀.mem.readBytes buf len.toNat) ∧
        (∀ a : BitVec 64, len.toNat ≤ (a - buf).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  intro s₀ buf len hrun hpc hsp hwf hcode hx0 hx1 hnowrap hrw
  let bs := s₀.mem.readBytes buf len.toNat
  have hlen : bs.length = len.toNat := Memory.readBytes_length _ _ _
  have hpre_raw : ∃ h, (buf ↦ₛ bs).holds h ∧ h.Matches s₀.mem :=
    bytes_heap s₀.mem buf len.toNat len.isLt hrw
  have hsupp_raw : SupportedIn (buf ↦ₛ bs) (InRegion buf len.toNat) := by
    have := supp_pointsToBytes buf bs; rwa [hlen] at this
  have hpre : ∃ h, (spec.pre (buf, len, bs) s₀).holds h ∧ h.Matches s₀.mem := by
    rw [h_pre]; exact heap_pure_sepConj ⟨hx0, hx1, hlen.symm, by omega⟩ hpre_raw
  have hsupp : SupportedIn (spec.pre (buf, len, bs) s₀) (InRegion buf len.toNat) := by
    rw [h_pre]; exact supp_pure_sepConj hsupp_raw
  refine stepReaches_mono (fun s' ⟨hst, hpc', hsp', hcs, hpost⟩ => ?_)
    (subroutine_ok_adequacy h_ok h_noPanic h_noExit h_noOom (buf, len, bs)
      (InRegion buf len.toNat) s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre hsupp)
  rw [h_post] at hpost
  have hbytes := readBytes_of_sat (a := buf) (bs := f bs) hpost
  rw [hf_len, hlen] at hbytes
  refine ⟨hst, hpc', hsp', hcs, hbytes, ?_⟩
  intro a ha hr hlf
  exact frame_preserved hpost a (by simp only [InRegion]; omega) hr hlf

/-- Generic operational adequacy for a `c_spec` `memset(dst, c, n)` contract
    (`arg dst : Uninit n ⇝ Bytes (List.replicate n (c.setWidth 8))` + `returns dst`). -/
theorem memset_spec_adequacy {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {spec : Spec (BitVec 64 × BitVec 32 × BitVec 64)}
    (h_ok : subroutine_ok codeLoaded entry spec)
    (h_pre : ∀ dst c n s0, spec.pre (dst, c, n) s0 =
      (⌜s0.readReg64 .x0 = dst ∧ (s0.readReg64 .x1).truncate 32 = c ∧ s0.readReg64 .x2 = n⌝ ∗
        memRegion dst n.toNat) := by intros; rfl)
    (h_post : ∀ dst c n s0 sf, spec.post (dst, c, n) s0 sf =
      (⌜Bytes.pureWf dst (List.replicate n.toNat (c.setWidth 8)) ∧
          sf.readReg64 .x0 = dst⌝ ∗
        Bytes.interp dst (List.replicate n.toNat (c.setWidth 8))) := by intros; rfl)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝ := by intros; rfl) :
    ∀ (s₀ : State) (dst : BitVec 64) (c : BitVec 32) (n : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = dst →
      (s₀.readReg64 .x1).truncate 32 = c →
      s₀.readReg64 .x2 = n →
      (∀ a : BitVec 64, (a - dst).toNat < n.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.readReg64 .x0 = dst ∧
        s'.mem.readBytes dst n.toNat = List.replicate n.toNat (c.setWidth 8) ∧
        (∀ a : BitVec 64, n.toNat ≤ (a - dst).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  intro s₀ dst c n hrun hpc hsp hwf hcode hx0 hx1 hx2 hrw
  have hpre_raw : ∃ h, (memRegion dst n.toNat).holds h ∧ h.Matches s₀.mem :=
    memRegion_heap s₀.mem dst n.toNat hrw
  have hpre : ∃ h, (spec.pre (dst, c, n) s₀).holds h ∧ h.Matches s₀.mem := by
    rw [h_pre]; exact heap_pure_sepConj ⟨hx0, hx1, hx2⟩ hpre_raw
  have hsupp : SupportedIn (spec.pre (dst, c, n) s₀) (InRegion dst n.toNat) := by
    rw [h_pre]; exact supp_pure_sepConj (supp_memRegion dst n.toNat)
  refine stepReaches_mono (fun s' ⟨hst, hpc', hsp', hcs, hpost⟩ => ?_)
    (subroutine_ok_adequacy h_ok h_noPanic h_noExit h_noOom (dst, c, n)
      (InRegion dst n.toNat) s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre hsupp)
  rw [h_post] at hpost
  obtain ⟨⟨_, hret⟩, hpost'⟩ := sat_pure_sepConj hpost
  have hbytes := readBytes_of_sat (a := dst) (bs := List.replicate n.toNat (c.setWidth 8)) hpost'
  rw [List.length_replicate] at hbytes
  refine ⟨hst, hpc', hsp', hcs, hret, hbytes, ?_⟩
  intro a ha hr hlf
  exact frame_preserved hpost' a (by simp only [InRegion]; omega) hr hlf

/-- Generic operational adequacy for a `rust_spec` returning `: RustAbi.optionU64` while reading
    a 64-bit slot `ptr ↦₆₄ v` unchanged (`none` iff `v = 0`, `some v` otherwise). -/
theorem optionLookup_spec_adequacy {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {spec : Spec (BitVec 64 × BitVec 64)}
    (h_ok : subroutine_ok codeLoaded entry spec)
    (h_pre : ∀ ptr v s0, spec.pre (ptr, v) s0 =
      (⌜s0.readReg64 .x0 = ptr⌝ ∗ (ptr ↦₆₄ v)) := by intros; rfl)
    (h_post : ∀ ptr v s0 sf, spec.post (ptr, v) s0 sf =
      (⌜RustAbi.optionU64.holds sf (if v = 0#64 then none else some v)⌝ ∗ (ptr ↦₆₄ v)) := by intros; rfl)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝ := by intros; rfl) :
    ∀ (s₀ : State) (ptr : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = ptr →
      (∀ a : BitVec 64, (a - ptr).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        (if s₀.mem.read64 ptr = 0#64
          then s'.readReg64 .x0 = 0#64
          else s'.readReg64 .x0 = 1#64 ∧ s'.readReg64 .x1 = s₀.mem.read64 ptr) ∧
        s'.mem.read64 ptr = s₀.mem.read64 ptr ∧
        (∀ a : BitVec 64, 8 ≤ (a - ptr).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  intro s₀ ptr hrun hpc hsp hwf hcode hx0 hrw
  let v := s₀.mem.read64 ptr
  have hv : ∃ h, (ptr ↦₆₄ v).holds h ∧ h.Matches s₀.mem := by
    obtain ⟨h, hh, hm⟩ := bytes_heap s₀.mem ptr 8 (by decide) hrw
    rw [readBytes8_eq] at hh
    exact ⟨h, pointsTo64_of_bytes hh, hm⟩
  have hpre : ∃ h, (spec.pre (ptr, v) s₀).holds h ∧ h.Matches s₀.mem := by
    rw [h_pre]; exact heap_pure_sepConj hx0 hv
  have hsupp : SupportedIn (spec.pre (ptr, v) s₀) (InRegion ptr 8) := by
    rw [h_pre]; exact supp_pure_sepConj (supp_pointsTo64 ptr v)
  refine stepReaches_mono (fun s' ⟨hst, hpc', hsp', hcs, hpost⟩ => ?_)
    (subroutine_ok_adequacy h_ok h_noPanic h_noExit h_noOom (ptr, v)
      (InRegion ptr 8) s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre hsupp)
  rw [h_post] at hpost
  obtain ⟨hret, hpost'⟩ := sat_pure_sepConj hpost
  have hret' : if v = 0#64 then s'.readReg64 .x0 = 0#64 else s'.readReg64 .x0 = 1#64 ∧ s'.readReg64 .x1 = v := by
    by_cases hz : v = 0#64
    · simp only [hz, ↓reduceIte] at hret ⊢; exact hret
    · simp only [hz, ↓reduceIte] at hret ⊢; exact hret
  refine ⟨hst, hpc', hsp', hcs, hret', read64_of_sat hpost', ?_⟩
  intro a ha hr hlf
  exact frame_preserved hpost' a (by simp only [InRegion]; omega) hr hlf

/-- Generic operational adequacy for a `c_spec` declaring `stack 64` while storing `val` into
    `dst ↦₆₄ _`, showing how `stack 64` adds `[s₀.sp - 64, s₀.sp)` to the footprint while every
    other readable byte remains preserved by the frame. -/
theorem stackStore_spec_adequacy {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {spec : Spec (BitVec 64 × BitVec 64)}
    (h_ok : subroutine_ok codeLoaded entry spec)
    (h_pre : ∀ dst val s0, spec.pre (dst, val) s0 =
      (⌜s0.readReg64 .x0 = dst ∧ s0.readReg64 .x1 = val⌝ ∗
        (memRegion dst 8 ∗ stackFrame s0 64)) := by intros; rfl)
    (h_post : ∀ dst val s0 sf, spec.post (dst, val) s0 sf =
      ((dst ↦₆₄ val) ∗ stackFrame sf 64) := by intros; rfl)
    (h_noPanic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noExit : ∀ x c s0 sf, spec.onExit x c s0 sf = ⌜False⌝ := by intros; rfl)
    (h_noOom : ∀ x s0 sf, spec.onOom x s0 sf = ⌜False⌝ := by intros; rfl) :
    ∀ (s₀ : State) (dst val : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = dst →
      s₀.readReg64 .x1 = val →
      (∀ a : BitVec 64, (a - dst).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - (s₀.sp - 64#64)).toNat < 64 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - dst).toNat < 8 → 64 ≤ (a - (s₀.sp - 64#64)).toNat) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.mem.read64 dst = val ∧
        (∀ a : BitVec 64, 8 ≤ (a - dst).toNat → 64 ≤ (a - (s₀.sp - 64#64)).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  intro s₀ dst val hrun hpc hsp hwf hcode hx0 hx1 hrwD hrwS hdisj
  let fp : BitVec 64 → Prop := fun x => InRegion dst 8 x ∨ InRegion (s₀.sp - 64#64) 64 x
  have hD := memRegion_heap s₀.mem dst 8 hrwD
  have hS := memRegion_heap s₀.mem (s₀.sp - 64#64) 64 hrwS
  have hDS : ∃ h, (memRegion dst 8 ∗ stackFrame s₀ 64).holds h ∧ h.Matches s₀.mem :=
    heap_sepConj (supp_memRegion dst 8) (supp_stackFrame s₀ 64)
      (fun x hx => by unfold InRegion at hx ⊢; have := hdisj x hx; omega) hD hS
  have hpre : ∃ h, (spec.pre (dst, val) s₀).holds h ∧ h.Matches s₀.mem := by
    rw [h_pre]; exact heap_pure_sepConj ⟨hx0, hx1⟩ hDS
  have hsupp : SupportedIn (spec.pre (dst, val) s₀) fp := by
    rw [h_pre]; exact supp_pure_sepConj (supp_sepConj (supp_memRegion _ _) (supp_stackFrame _ _))
  refine stepReaches_mono (fun s' ⟨hst, hpc', hsp', hcs, hpost⟩ => ?_)
    (subroutine_ok_adequacy h_ok h_noPanic h_noExit h_noOom (dst, val)
      fp s₀ ⟨hpc, hrun, hsp⟩ hwf hcode hpre hsupp)
  rw [h_post] at hpost
  have hrD : s'.mem.read64 dst = val :=
    read64_of_sat_left (fun h hh => (supp_stackFrame s' 64 h hh).2) hpost
  refine ⟨hst, hpc', hsp', hcs, hrD, ?_⟩
  intro a haD haS hr hlf
  exact frame_preserved hpost a (by simp only [fp, InRegion, not_or]; omega) hr hlf

/-! ## 7. `WellFormedEntry` Non-Vacuity & Concrete Negative Counterexample -/

/-- `WellFormedEntry` (`UserVaMapped ∧ SigStateInv`) is trivially satisfiable on a standard
    initial `State` with `Memory.empty`. -/
theorem wellFormedEntry_satisfiable_proof :
    ∃ s₀ : State, WellFormedEntry s₀ ∧ s₀.status = .Running ∧ s₀.spAligned = true := by
  refine ⟨{ sp := 0x10000#64, os := {} }, ⟨?_, ?_⟩, rfl, by decide⟩
  · intro a hm; simp [Mem.empty, Mem.perm] at hm
  · exact ⟨by decide, by decide⟩

/-- Memory holding a single `RET` instruction (`0xd65f03c0`) mapped `Perm.rx` at `0x1000#64`. -/
@[expose] def retOnlyMem : Memory :=
  ⟨fun a =>
    if a = 0x1000#64 then some (some (Perm.rx, {}), 0xc0#8)
    else if a = 0x1001#64 then some (some (Perm.rx, {}), 0x03#8)
    else if a = 0x1002#64 then some (some (Perm.rx, {}), 0x5f#8)
    else if a = 0x1003#64 then some (some (Perm.rx, {}), 0xd6#8)
    else none⟩

/-- Code-loaded predicate requiring the `RET` instruction (`0xd65f03c0`) to be mapped `Perm.rx`
    at `0x1000#64`. -/
@[expose] def RetAt1000 (m : Memory) : Prop :=
  m.perm 0x1000#64 = some Perm.rx ∧ m.isLazyFree 0x1000#64 = false ∧ m.read8 0x1000#64 = 0xc0#8 ∧
  m.perm 0x1001#64 = some Perm.rx ∧ m.isLazyFree 0x1001#64 = false ∧ m.read8 0x1001#64 = 0x03#8 ∧
  m.perm 0x1002#64 = some Perm.rx ∧ m.isLazyFree 0x1002#64 = false ∧ m.read8 0x1002#64 = 0x5f#8 ∧
  m.perm 0x1003#64 = some Perm.rx ∧ m.isLazyFree 0x1003#64 = false ∧ m.read8 0x1003#64 = 0xd6#8

/-- Concrete counterexample proving `subroutine_ok` is non-vacuous and rejects wrong machine code:
    a bare `RET` at `0x1000#64` fails a `c_spec` claiming `returns 0#64` (because calling it with
    `X0 = 1` returns `X0 = 1 ≠ 0`). -/
theorem badRet_not_subroutine_ok_proof
    (spec : Spec Unit)
    (h_pre : ∀ s0, spec.pre () s0 = emp)
    (h_post : ∀ s0 sf, spec.post () s0 sf = ⌜sf.readReg64 .x0 = 0#64⌝)
    (_h_noPanic : ∀ s0 sf, spec.onPanic () s0 sf = ⌜False⌝)
    (_h_noExit : ∀ c s0 sf, spec.onExit () c s0 sf = ⌜False⌝)
    (_h_noOom : ∀ s0 sf, spec.onOom () s0 sf = ⌜False⌝) :
    ¬ subroutine_ok RetAt1000 0x1000#64 spec := by
  intro h_ok
  let s₀ : State :=
    { regs := (RegFile.empty.write 0#5 1#64).write 30#5 0x2001#64
      sp := 0x10000#64
      pc := 0x1000#64
      mem := retOnlyMem
      os := {} }
  have haapcs : AapcsEntry s₀ 0x1000#64 := ⟨rfl, rfl, by decide⟩
  have hwf : WellFormedEntry s₀ := by
    refine ⟨fun a hm => ?_, by decide, by decide⟩
    by_cases h0 : a = 0x1000#64
    · subst h0; decide
    · by_cases h1 : a = 0x1001#64
      · subst h1; decide
      · by_cases h2 : a = 0x1002#64
        · subst h2; decide
        · by_cases h3 : a = 0x1003#64
          · subst h3; decide
          · simp [s₀, retOnlyMem, Mem.perm, h0, h1, h2, h3] at hm
  have hcode : RetAt1000 s₀.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have hpre : s₀.mem ⊨ spec.pre () s₀ ∗ emp := by
    rw [h_pre]
    exact ⟨Heap.empty, ⟨Heap.empty, Heap.empty, heap_disjoint_empty_left _, rfl, rfl, rfl⟩,
      heap_matches_empty _⟩
  have hreach := h_ok () emp s₀ haapcs hwf hcode hpre
  have hfetch0 : Program.pureMem.fetchMem s₀.mem s₀.pc = some (Instr.ret Reg.lr) := by
    decide
  have hstep1 : Step Program.pureMem s₀ (execInstPure (Instr.ret Reg.lr) s₀) :=
    Step.exec rfl hfetch0 (by intro h; cases h)
  let s₁ := execInstPure (Instr.ret Reg.lr) s₀
  have hs1_pc : s₁.pc = 0x2001#64 := by decide
  have hs1_run : s₁.status = .Running := by decide
  have hs1_x0 : s₁.readReg64 .x0 = 1#64 := by decide
  have hfetch1 : Program.pureMem.fetchMem s₁.mem s₁.pc = none := by
    unfold CpuProgram.fetchMem; rw [hs1_pc]; decide
  have hstep2 : Step Program.pureMem s₁ { s₁ with status := .Halted } :=
    Step.halt_unmapped hs1_run hfetch1
  cases hreach with
  | here hout =>
    rcases hout with ⟨⟨hpc, _, _⟩, _, _⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
    · simp [s₀, CpuState.readReg64, RegFile.read, RegFile.write] at hpc
    · cases hp
    · cases he
    · cases ho
  | step _ _ hnext1 =>
    have hreach1 := hnext1 s₁ hstep1
    cases hreach1 with
    | here hout =>
      rcases hout with ⟨_, _, hpost⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
      · rw [h_post] at hpost
        obtain ⟨_, ⟨_, _, _, _, ⟨_, hx0⟩, _⟩, _⟩ := hpost
        rw [hs1_x0] at hx0; cases hx0
      · rw [hs1_run] at hp; cases hp
      · rw [hs1_run] at he; cases he
      · rw [hs1_run] at ho; cases ho
    | step _ _ hnext2 =>
      have hreach2 := hnext2 { s₁ with status := .Halted } hstep2
      cases hreach2 with
      | here hout =>
        rcases hout with ⟨⟨_, _, hst⟩, _, _⟩ | ⟨hst, _⟩ | ⟨_, hst, _⟩ | ⟨hst, _⟩ <;> cases hst
      | step hrun2 _ _ => cases hrun2

end Arm64.Testing.SpecAdequacyTour
