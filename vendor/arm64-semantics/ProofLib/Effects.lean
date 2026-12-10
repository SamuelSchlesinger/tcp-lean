/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects.Theory
public import ProofLib.Effects.Hoare
public import ProofLib.Effects.ABI
public import ProofLib.Effects.Process
public import ProofLib.Effects.Tactics

/-!
# Constant-Time, Memory-Access Bounds, & Syscall-Equivalence Proof Library (`ProofLib.Effects`)

Umbrella module re-exporting the orthogonal effect-channel verification infrastructure:
- `ProofLib.Effects.Theory`: algebraic laws for `StepsTrace`, `ctTrace?`, `ctTraceEquiv`,
  `syscallTrace`, `memAccessBytes`, instruction-level effect classification, and whole-binary
  reduction theorems.
- `ProofLib.Effects.Hoare`: `WpAtEff`, `ReachesEffAt`, persistent mode context bundles
  (`ctModeCtx`, `ctUnboundedCtx`, `memOnlyCtx`, `syscOnlyCtx`), full-ISA pure/division/load/store/
  syscall steppers, and existential CT / additive memory-credit loop combinators.
- `ProofLib.Effects.ABI`: persistent traced procedure contracts (`FnSpecEffAt`, `SymFnSpecEff`,
  `CtFnSpecAt`), `CallSpec` decorators, and `BL`/`RET` rules.
- `ProofLib.Effects.Process`: mode-specialized whole-ELF adequacy bridges to `ElfConstantTime`,
  `ElfRunsTo` (`memAccessBytes`), and `ElfSyscallEquiv`.
- `ProofLib.Effects.Tactics`: persistent-`codeAt` region steppers (`*_ctx`) and `eff_eval`.
-/
