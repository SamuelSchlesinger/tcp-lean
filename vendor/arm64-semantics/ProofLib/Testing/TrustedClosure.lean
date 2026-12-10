/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.TrustedClosure
public import Arm64.Trusted.Process
import ProofLib.Testing.TrustedClosure.Fixtures

/-!
# Regression Tests for `ProofLib.TrustedClosure`

Verifies:
1. Clean `Program.stdioCli` and `Program.pureMem` theorems pass `#trusted_closure_module!`,
   `#trusted_closure_modules!`, and `#trusted_closure_modules_batch!` with zero non-alloc leaks.
2. `#trusted_closure_module! ProofLib.Testing.TrustedClosure.Fixtures` fails closed when a
   declaration combines a non-allocator bundle (`Program.stdioCli`) with `Arm64.Trusted.Syscalls.Alloc`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.TrustedClosure.Tests

/-- Clean theorem using `Program.stdioCli` without touching allocator syscalls. -/
theorem cleanStdioCliSvc : Arm64.Program.stdioCli.svc = Arm64.Syscall.stdioCli :=
  rfl

/-- Clean whole-process theorem using `Program.pureMem` (`Syscall.standard`). -/
theorem cleanPureMemSvc : Arm64.Program.pureMem.svc = Arm64.Syscall.standard :=
  rfl

/--
info: trusted-closure: 2 declaration(s) across 1 module(s) verified (30 `Arm64.Trusted.*` module(s) reached; zero non-alloc leaks).
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Testing.TrustedClosure
#guard_msgs (drop info) in
#trusted_closure_modules! ProofLib.Testing.TrustedClosure
#guard_msgs (drop info) in
#trusted_closure_modules_batch! ProofLib.Testing.TrustedClosure

/--
error: trusted-closure: 2 non-alloc leak(s) into `Arm64.Trusted.Syscalls.Alloc`:
  - ProofLib.Testing.TrustedClosure.Fixtures: `ProofLib.Testing.TrustedClosure.Fixtures.leakyStdioAllocProg` uses non-alloc bundle(s) [Arm64.Program.stdioCli, Arm64.Syscall.stdioCli] yet reaches `Arm64.Trusted.Syscalls.Alloc` / allocator handlers [Arm64.execBrk, Arm64.execMadvise, Arm64.execMmapRel, Arm64.execMprotect, Arm64.execMremapRel, Arm64.execMunmap, Arm64.Syscall.alloc, Arm64.Syscall.allocTable]
  - ProofLib.Testing.TrustedClosure.Fixtures: `ProofLib.Testing.TrustedClosure.Fixtures.leakyStdioAllocThm` uses non-alloc bundle(s) [Arm64.Program.stdioCli, Arm64.Syscall.stdioCli] yet reaches `Arm64.Trusted.Syscalls.Alloc` / allocator handlers [Arm64.execBrk, Arm64.execMadvise, Arm64.execMmapRel, Arm64.execMprotect, Arm64.execMremapRel, Arm64.execMunmap, Arm64.Syscall.alloc, Arm64.Syscall.allocTable]
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Testing.TrustedClosure.Fixtures

-- Verbose mode decodes per-theorem `Arm64.Trusted.*` module sets in sorted order.
#guard_msgs (drop info) in
#trusted_closure_modules ProofLib.Testing.TrustedClosure

-- Unmatched module target fails closed under `!`.
/--
error: trusted-closure: target `ProofLib.Testing.NonExistentAlphaTarget` matched zero loaded modules
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Testing.NonExistentAlphaTarget

end ProofLib.Testing.TrustedClosure.Tests
