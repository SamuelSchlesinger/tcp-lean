/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core
public import ProofLib.IPM.Memory
public import ProofLib.IPM.Engine
public import ProofLib.IPM.CoreOps
public import ProofLib.IPM.Dsl
public import ProofLib.IPM.Tactics

/-!
# Deterministic Iris Proof Mode Umbrella (`ProofLib.IPM`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- Re-exports the IPM core (`Core`, `Memory`, `Engine`, `CoreOps`), the structured keyword-clause
  DSL (`Dsl`, `ipm <verb>`), and legacy `i*` tactics (`Tactics`) for backwards compatibility.
-/
