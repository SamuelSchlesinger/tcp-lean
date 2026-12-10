/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.ISA
import Specs.Dsl.Core

/-!
# OS-Free ISA & `Specs.Dsl.Core` Regression Tests (`Arm64.Testing.Regression.IsaCoreDecoupling`)

Imports **only** `Arm64.Trusted.ISA` and `Specs.Dsl.Core` (zero `Arm64.Trusted.Linux`,
`Arm64.Trusted.Syscalls`, or `Arm64.Trusted.Process` imports) to verify:
1. `CpuState Unit Unit`, `Mem Unit`, and 3-bit `Perm` execute architectural instructions without
   Linux state or VM metadata.
2. Default `CpuProgram.svc` traps with `.Exception "unhandled SVC"`, while custom `OsExt` /
   `CpuProgram.svc` handlers run cleanly over user-defined OS state.
3. `Specs.Dsl.subroutine_ok_with` proves a concrete framed AArch64 subroutine contract under
   `AbiPolicy.fixedX18PreserveTpidr` with no Linux `WellFormedEntry` precondition.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.IsaCoreDecoupling

open Arm64 Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Pure Architectural `Perm`, `Mem Unit`, `CpuState Unit Unit`, and Default `SVC` Trap -/

/-- `Perm` has strictly the 3 architectural bits `(r, w, x)`. -/
example : Perm.rw = ⟨true, true, false⟩ := rfl
example : Perm.rx = ⟨true, false, true⟩ := rfl

/-- Default `CpuProgram.svc` traps on `SVC #0` with `.Exception "unhandled SVC"`. -/
theorem default_svc_traps :
    let prog : CpuProgram Unit Unit := {}
    let s0 : CpuState Unit Unit := { os := () }
    (∃ s1, evalSvcRel prog.svc s0 s1 ∧ s1.status = .Exception "unhandled SVC") ∧
    (∀ s1, evalSvcRel prog.svc s0 s1 → s1.status = .Exception "unhandled SVC") := by
  refine ⟨⟨_, ⟨_, rfl, rfl⟩, rfl⟩, ?_⟩
  rintro s1 ⟨sRaw, rfl, rfl⟩
  rfl

/-- Custom `OsExt` and `CpuProgram.svc` handler work without Linux types. -/
private structure MiniOs where
  svcCount : Nat := 0
  deriving DecidableEq, Inhabited

theorem custom_os_svc_handler :
    let prog : CpuProgram MiniOs Unit :=
      { svc := SvcRel.ofFn (fun s => { s with os := { svcCount := s.os.svcCount + 1 }, pc := s.pc + 4#64 }) }
    let s0 : CpuState MiniOs Unit := { pc := 0x1000#64, os := { svcCount := 41 } }
    (∃ s1, evalSvcRel prog.svc s0 s1 ∧
      s1.os.svcCount = 42 ∧ s1.pc = 0x1004#64 ∧ s1.status = .Running) ∧
    (∀ s1, evalSvcRel prog.svc s0 s1 →
      s1.os.svcCount = 42 ∧ s1.pc = 0x1004#64 ∧ s1.status = .Running) := by
  refine ⟨⟨_, ⟨_, rfl, rfl⟩, by decide⟩, ?_⟩
  rintro s1 ⟨sRaw, rfl, rfl⟩
  decide

/-! ## 2. OS-Free `Specs.Dsl.subroutine_ok_with` Under `AbiPolicy.fixedX18PreserveTpidr` -/

/-- 1-instruction `RET` (`0xd65f03c0`) loaded at `entry_pc` (4-byte aligned, executable). -/
private def retCode (entry_pc : BitVec 64) : Mem Unit → Prop :=
  fun m => entry_pc.toNat % 4 = 0 ∧ m.canExec entry_pc 4 = true ∧ m.read32 entry_pc = 0xd65f03c0#32

private def retSpec : SpecFor Unit Unit (BitVec 64) where
  pre x s0 := ⌜s0.readReg64 (.gpr 0#5) = x⌝
  post x _ sf := ⌜sf.readReg64 (.gpr 0#5) = x⌝

/-- Concrete end-to-end `subroutine_ok_with` over `CpuState Unit Unit` and
    `AbiPolicy.fixedX18PreserveTpidr`, requiring zero Linux `WellFormedEntry` hypotheses. -/
theorem ret_subroutine_ok_fixedX18PreserveTpidr (entry_pc : BitVec 64) :
    subroutine_ok_with AbiPolicy.fixedX18PreserveTpidr ({} : CpuProgram Unit Unit)
      (retCode entry_pc) entry_pc retSpec := by
  intro x R s0 ⟨hpc, hrun, _hsp⟩ _hinv ⟨halign, hexec, hword⟩ hpre
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret Reg.lr) := by decide
  have hfetch : ({} : CpuProgram Unit Unit).fetchMem s0.mem s0.pc = some (.ret Reg.lr) := by
    simp [CpuProgram.fetchMem, hpc, halign, hexec, hword, hdec]
  have hstep : Step ({} : CpuProgram Unit Unit) s0 (execInstPure (.ret Reg.lr) s0) :=
    Step.exec hrun hfetch (by intro h; cases h)
  have heval : execInstPure (.ret Reg.lr) s0 = s0.setPC (s0.readReg64 Reg.lr) := by
    simp [execInstPure, CpuState.setPC]
  refine StepReaches.step hrun ⟨_, hstep⟩ fun s1 hs1 => ?_
  have hs1_eq : s1 = s0.setPC (s0.readReg64 Reg.lr) := by
    cases hs1 with
    | exec _ hf _ => rw [hfetch] at hf; injection hf with hi; subst hi; exact heval
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  rw [hs1_eq]
  refine StepReaches.here (Or.inl ⟨⟨rfl, rfl, hrun⟩, ?_, hpre⟩)
  refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Arm64.Testing.Regression.IsaCoreDecoupling
