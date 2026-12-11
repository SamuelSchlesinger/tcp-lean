/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import Arm64.Trusted.Syscalls.Alloc

/-!
# Negative-Test Fixtures for `ProofLib.Testing.TrustedClosure` (`Role::Fixture`)

Defines a sound specification bundle and theorem that mixes a non-allocator syscall bundle
(`Arm64.Program.stdioCli`) with `Arm64.Trusted.Syscalls.Alloc` (`Arm64.Program.alloc`), verifying
that `#trusted_closure_module!` fails closed on statement-closure leaks. Importable **only** by
`ProofLib.Testing.TrustedClosure`.
-/

set_option autoImplicit false

@[expose] public section

namespace ProofLib.Testing.TrustedClosure.Fixtures

/-- Deliberately leaky specification helper mixing `Program.stdioCli` with `Program.alloc`. -/
def leakyStdioAllocProg (useStdio : Bool) : Arm64.Program :=
  if useStdio then Arm64.Program.stdioCli else Arm64.Program.alloc

/-- Sound theorem whose statement closure leaks from `Program.stdioCli` into `Syscalls.Alloc`. -/
theorem leakyStdioAllocThm :
    (leakyStdioAllocProg true).svc = Arm64.Syscall.stdioCli :=
  rfl

end ProofLib.Testing.TrustedClosure.Fixtures
