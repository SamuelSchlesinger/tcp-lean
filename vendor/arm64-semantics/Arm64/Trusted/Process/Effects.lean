/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Semantics

/-!
# Relational Whole-Binary Effect-Trace Specifications (`Arm64.Trusted.Process.Effects`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports **only** `Arm64.Trusted.Process.Semantics`.
- **Purpose**: Minimal relational whole-binary specifications over `ProcessRunsTo` and
  `ProcessExitsWithTrace` (single-run trace bounds use `ElfRunsTo ... (tracePost := ...)` directly):
  - `ElfConstantTime` (`ctTraceEquiv tr₁ tr₂` on equal public views, failing closed on `.varTime`),
  - `ElfSyscallEquiv` (`syscallTrace trA = syscallTrace trB` + equal process outcomes).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Process

open Arm64

/-- Whole-binary constant-time noninterference: every valid input terminates safely, and any two
    valid inputs with equal public view (`pub i₁ = pub i₂`) emit constant-time-equivalent traces
    (`ctTraceEquiv tr₁ tr₂`: zero `.varTime` events and identical known `ctTrace?` projections). -/
def ElfConstantTime {Pub : Type}
    (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (pub : ProcessInputs → Pub)
    (prog : Program := Program.pureMem) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    (∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        ProcessRunsTo prog s0 (fun _ => True)) ∧
    (∀ i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂,
      pre i₁ → pre i₂ → pub i₁ = pub i₂ →
      img.loadState i₁ = .ok s0₁ → ProcessExitsWithTrace prog s0₁ out₁ tr₁ →
      img.loadState i₂ = .ok s0₂ → ProcessExitsWithTrace prog s0₂ out₂ tr₂ →
      ctTraceEquiv tr₁ tr₂)

/-- Whole-binary equivalence including external syscall behavior: on every input in `pre`, both
    binaries terminate safely with identical logical `syscallTrace`s and identical observable
    process outcomes. -/
def ElfSyscallEquiv
    (elfA elfB : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (prog : Program := Program.pureMem) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ inputs, pre inputs →
      ∃ s0A s0B,
        imgA.loadState inputs = .ok s0A ∧
        imgB.loadState inputs = .ok s0B ∧
        ProcessRunsTo prog s0A (fun _ => True) ∧
        ProcessRunsTo prog s0B (fun _ => True) ∧
        ∀ outA trA outB trB,
          ProcessExitsWithTrace prog s0A outA trA →
          ProcessExitsWithTrace prog s0B outB trB →
          syscallTrace trA = syscallTrace trB ∧
          outA.exitCode = outB.exitCode ∧
          outA.signal = outB.signal ∧
          outA.stdout = outB.stdout ∧
          outA.stderr = outB.stderr ∧
          outA.fs.entries = outB.fs.entries

end Arm64.Process

end
