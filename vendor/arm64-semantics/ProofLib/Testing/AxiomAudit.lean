/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Testing.AxiomAudit.Core
public meta import ProofLib.Testing.AxiomAudit.Core
import ProofLib.Testing.AxiomAudit.Fixtures

/-!
# Regression Tests for `ProofLib.Testing.AxiomAudit`

Verifies both positive clean-module auditing (including automatic `.Fixtures` exclusion during
prefix sweeps) and fail-closed negative detection with transitive blame attribution.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.AxiomAudit.Tests

/-- Clean baseline theorem using zero non-standard axioms. -/
theorem alphaAddZero (n : Nat) : n + 0 = n :=
  Nat.add_zero n

/-- Classical theorem depending legitimately on `Classical.choice` / `propext`. -/
theorem widgetExcludedMiddle (P : Prop) : P ∨ ¬ P :=
  Classical.em P

-- Exact single-module audit passes on clean declarations.
/--
info: axiom-audit: 2 declaration(s) across 1 module(s) clean (only [propext, Quot.sound, Classical.choice]).
-/
#guard_msgs in
#axiom_audit_module! ProofLib.Testing.AxiomAudit

-- Prefix audit passes on `ProofLib.Testing.AxiomAudit` (auditing `Core` + `AxiomAudit` while
-- skipping `ProofLib.Testing.AxiomAudit.Fixtures` unless explicitly targeted).
#guard_msgs (drop info) in
#axiom_audit_modules! ProofLib.Testing.AxiomAudit

-- Explicit audit of `ProofLib.Testing.AxiomAudit.Fixtures` fails closed, detecting module-sealed
-- theorem dependencies via `exportedAxiomsExt` (`fixtureSealedThm`) as well as direct and
-- transitive definition dependencies (`fixtureDefCaller` -> `fixtureDef`).
/--
error: axiom-audit: 5 non-standard axiom dependency(ies) across 5 declaration(s):
  - ProofLib.Testing.AxiomAudit.Fixtures: `ProofLib.Testing.AxiomAudit.Fixtures.fixtureCustomAx` depends on custom axiom (ProofLib.Testing.AxiomAudit.Fixtures.fixtureCustomAx) (introduced directly)
  - ProofLib.Testing.AxiomAudit.Fixtures: `ProofLib.Testing.AxiomAudit.Fixtures.fixtureDef` depends on custom axiom (ProofLib.Testing.AxiomAudit.Fixtures.fixtureNatAx) (introduced directly)
  - ProofLib.Testing.AxiomAudit.Fixtures: `ProofLib.Testing.AxiomAudit.Fixtures.fixtureDefCaller` depends on custom axiom (ProofLib.Testing.AxiomAudit.Fixtures.fixtureNatAx) (introduced by `ProofLib.Testing.AxiomAudit.Fixtures.fixtureDef` in `ProofLib.Testing.AxiomAudit.Fixtures`)
  - ProofLib.Testing.AxiomAudit.Fixtures: `ProofLib.Testing.AxiomAudit.Fixtures.fixtureNatAx` depends on custom axiom (ProofLib.Testing.AxiomAudit.Fixtures.fixtureNatAx) (introduced directly)
  - ProofLib.Testing.AxiomAudit.Fixtures: `ProofLib.Testing.AxiomAudit.Fixtures.fixtureSealedThm` depends on custom axiom (ProofLib.Testing.AxiomAudit.Fixtures.fixtureCustomAx) (via module-sealed proof)
-/
#guard_msgs in
#axiom_audit_module! ProofLib.Testing.AxiomAudit.Fixtures

-- Unmatched module target fails closed under `!`.
/--
error: axiom-audit: target `ProofLib.Testing.NonExistentAlphaTarget` matched zero loaded modules
-/
#guard_msgs in
#axiom_audit_module! ProofLib.Testing.NonExistentAlphaTarget

end ProofLib.Testing.AxiomAudit.Tests

meta section

open Lean Elab Command in
elab "#check_axiom_audit_labels" : command => do
  let s1 := ProofLib.Testing.AxiomAudit.describeDisallowedAxiom ``sorryAx
  unless s1 == "sorry (sorryAx)" do
    throwError "unexpected sorryAx label: {s1}"
  let s2 := ProofLib.Testing.AxiomAudit.describeDisallowedAxiom `Lean.trustCompiler
  unless s2 == "compiler trust / native_decide (Lean.trustCompiler)" do
    throwError "unexpected trustCompiler label: {s2}"
  let s3 := ProofLib.Testing.AxiomAudit.describeDisallowedAxiom `Lean.ofReduceBool
  unless s3 == "kernel reflection certificate (Lean.ofReduceBool)" do
    throwError "unexpected ofReduceBool label: {s3}"

#check_axiom_audit_labels

end
