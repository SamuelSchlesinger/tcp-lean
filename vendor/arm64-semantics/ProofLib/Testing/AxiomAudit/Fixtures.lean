/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Negative-Test Fixtures for `ProofLib.Testing.AxiomAudit` (`Role::Fixture`)

Deliberately introduces custom axioms (`fixtureCustomAx` and `fixtureNatAx`) to test fail-closed
detection across module-sealed theorems (`exportedAxiomsExt`) and transitive blame attribution
across exposed definitions in `#axiom_audit_module!` and `#axiom_audit_modules!`. Importable
**only** by `ProofLib.Testing.AxiomAudit`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.AxiomAudit.Fixtures

/-- Deliberate custom axiom fixture for negative `#axiom_audit` tests. -/
axiom fixtureCustomAx : True

/-- Module-sealed theorem whose axiom cone is audited via `.olean` `exportedAxiomsExt`. -/
theorem fixtureSealedThm : True :=
  fixtureCustomAx

/-- Deliberate value-level axiom fixture testing `defnInfo` auditing. -/
axiom fixtureNatAx : Nat

/-- Exposed noncomputable definition directly introducing `fixtureNatAx`. -/
@[expose] noncomputable def fixtureDef : Nat :=
  fixtureNatAx + 1

/-- Transitive caller whose blame traces back to `fixtureDef`. -/
@[expose] noncomputable def fixtureDefCaller : Nat :=
  fixtureDef + 1

end ProofLib.Testing.AxiomAudit.Fixtures
