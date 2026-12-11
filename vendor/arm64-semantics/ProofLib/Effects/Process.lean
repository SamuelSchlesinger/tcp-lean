/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects.Hoare

/-!
# Whole-Binary Adequacy Bridges (`ProofLib.Effects.Process`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: Ergonomic one-call bridges from `ExecAtEff` proofs in each orthogonal channel mode
  directly to trusted whole-binary statements in `Arm64.Trusted.Process`:
  - `elf_adequacy_ct_unbounded` / `elfConstantTime_of_exec_ct`: `ElfConstantTime`
  - `elf_adequacy_ct_memBound`: joint `ElfConstantTime` + `memAccessBytes` bound
  - `elf_adequacy_memBound` / `elfRunsTo_memBound_of_exec` / `elfRunsTo_memExact_of_exec`:
    `ElfRunsTo` with `memAccessBytes tr ≤ B` or `memAccessBytes tr = B`
  - `elf_adequacy_sysc` / `elfSyscallEquiv_of_exec`: `ElfSyscallEquiv`
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep

/-! ## 1. Mode-Specialized Adequacy Wrappers -/

/-- Adequacy specialized for CT + finite memory-access budget `B`: automatically discards
    `effectsOwn []` and `syscallTraceOwn []` into persistent `ctModeCtx`. -/
theorem elf_adequacy_ct_memBound_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  refine elf_loadState_adequacy_eff_budget_at g B htop hload ?_
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_right _ enter_ctModeCtx) (bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for CT + finite memory-access budget `B` (default `.gib64`). -/
theorem elf_adequacy_ct_memBound (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_adequacy_ct_memBound_at .gib64 B htop hload
  rwa [fullStateWorldAt_gib64]

/-- Adequacy specialized for CT-only proofs (unbounded memory credits). -/
theorem elf_adequacy_ct_unbounded_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  refine elf_loadState_adequacy_eff_unbounded_at g htop hload ?_
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_right _ enter_ctUnboundedCtx) (bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for CT-only proofs (default `.gib64`). -/
theorem elf_adequacy_ct_unbounded {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_adequacy_ct_unbounded_at .gib64 htop hload
  rwa [fullStateWorldAt_gib64]

/-- Adequacy specialized for memory-access-bound-only proofs (zero `ditOwn`, zero CT/raw/syscall
    churn). -/
theorem elf_adequacy_memBound_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (memOnlyCtx ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  refine elf_loadState_adequacy_eff_budget_at g B htop hload ?_
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_right _ enter_memOnlyCtx) (bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for memory-access-bound-only proofs (default `.gib64`). -/
theorem elf_adequacy_memBound (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_adequacy_memBound_at .gib64 B htop hload
  rwa [fullStateWorldAt_gib64]

/-- Adequacy specialized for syscall-equivalence proofs (zero `ditOwn`, raw/CT discarded,
    memory credits unbounded). -/
theorem elf_adequacy_sysc_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  refine elf_loadState_adequacy_eff_unbounded_at g htop hload ?_
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_right _ enter_syscOnlyCtx) (bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for syscall-equivalence proofs (default `.gib64`). -/
theorem elf_adequacy_sysc {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_adequacy_sysc_at .gib64 htop hload
  rwa [fullStateWorldAt_gib64]

/-! ## 2. Direct Whole-Binary Statement Bridges (`ElfConstantTime`, `ElfRunsTo`, `ElfSyscallEquiv`) -/

/-- Direct bridge from an existential CT `ExecAtEff` proof to `ElfConstantTime`. -/
theorem elfConstantTime_of_exec_ct {β : Type}
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ p : β, ∃ ct : List Effect,
      ∀ inputs s0, valid inputs → pubView inputs = p → img.loadState inputs = .ok s0 →
        (fullStateWorld s0 ∗ (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
          ExecAtEff (fun _ tr => True ∧ ctTrace? tr = some ct) img.entry) :
    ElfConstantTime elfBytes valid pubView :=
  elfConstantTime_of_exists_ctTrace hparse hload_ex fun p =>
    let ⟨ct, hct⟩ := hexec p
    ⟨ct, fun inputs s0 hv hpub hl =>
      elf_adequacy_ct_unbounded (htop inputs hv) hl (hct inputs s0 hv hpub hl)⟩

/-- Direct bridge from a memory-bound `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr ≤ B inputs`. -/
theorem elfRunsTo_memBound_of_exec
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr ≤ B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr ≤ B inputs) := by
  refine ⟨img, hparse, fun inputs hv => ?_⟩
  obtain ⟨s0, hl⟩ := hload_ex inputs hv
  exact ⟨s0, hl, elf_adequacy_memBound (B inputs) (htop inputs hv) hl (hexec inputs s0 hv hl)⟩

/-- Direct bridge from an exact memory-access `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr = B inputs`. -/
theorem elfRunsTo_memExact_of_exec
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr = B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr = B inputs) := by
  refine ⟨img, hparse, fun inputs hv => ?_⟩
  obtain ⟨s0, hl⟩ := hload_ex inputs hv
  exact ⟨s0, hl, elf_adequacy_memBound (B inputs) (htop inputs hv) hl (hexec inputs s0 hv hl)⟩

/-- Direct bridge from two `syscOnlyCtx` `ExecAtEff` proofs to `ElfSyscallEquiv`. -/
theorem elfSyscallEquiv_of_exec
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    (hparse₁ : ElfImage.parse elf₁ = .ok img₁)
    (hparse₂ : ElfImage.parse elf₂ = .ok img₂)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload₁ : ∀ inputs, valid inputs → ∃ s0, img₁.loadState inputs = .ok s0)
    (hload₂ : ∀ inputs, valid inputs → ∃ s0, img₂.loadState inputs = .ok s0)
    (hexec₁ : ∀ inputs s0, valid inputs → img₁.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₁.entry)
    (hexec₂ : ∀ inputs s0, valid inputs → img₂.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₂.entry)
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquiv elf₁ elf₂ valid :=
  elfSyscallEquiv_of_runsTo hparse₁ hparse₂ hload₁ hload₂
    (fun inputs s0 hv hl => elf_adequacy_sysc (htop inputs hv) hl (hexec₁ inputs s0 hv hl))
    (fun inputs s0 hv hl => elf_adequacy_sysc (htop inputs hv) hl (hexec₂ inputs s0 hv hl))
    hobs_eq

end AtomSep.Effects

end
