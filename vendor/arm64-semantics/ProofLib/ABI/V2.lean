/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Contract
public import ProofLib.ABI.V2.FnSpecAt

/-!
# Calling-Convention-Abstract ABI V2 Umbrella (`ProofLib.ABI.V2`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- Re-exports `ProofLib.ABI.V2.Contract` and `ProofLib.ABI.V2.FnSpecAt`.
-/
