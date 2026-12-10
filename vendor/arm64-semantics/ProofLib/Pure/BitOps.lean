/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.BitOps.Arith
public import ProofLib.Pure.BitOps.Endian
public import ProofLib.Pure.BitOps.Rotate
public import ProofLib.Pure.BitOps.Mask

/-!
# Pure Scalar Bit-Operations Umbrella (`ProofLib.Pure.BitOps`)

- **Layer / Role**: Untrusted pure proof library umbrella (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Re-exports `ProofLib.Pure.BitOps.{Arith, Endian, Rotate, Mask}` (`namespace AtomSep.Pure`).
-/

public section
