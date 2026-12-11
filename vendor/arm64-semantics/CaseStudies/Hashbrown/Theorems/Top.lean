/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Top
import CaseStudies.Hashbrown.Proofs.Link

/-!
# End-to-End Whole-Binary Correctness Theorem (`CaseStudies.Hashbrown.Theorems.Top`)

Exports the closed, zero-`sorry` whole-binary theorem
`hashbrown_cli_universal : HashbrownCliUniversalStmt` (`Role::Theorems`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Hashbrown

/-- End-to-end total-correctness and memory-safety theorem for `hashbrown_cli.elf`. -/
theorem hashbrown_cli_universal : HashbrownCliUniversalStmt :=
  _root_.CaseStudies.Hashbrown.hashbrown_cli_universal_proof

end CaseStudies.Hashbrown

end
