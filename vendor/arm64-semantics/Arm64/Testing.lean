/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Testing.Harness.Encode
public import Arm64.Testing.Harness.TestCase
public import Arm64.Testing.Harness.FpEval
public import Arm64.Testing.Harness.Compare
public import Arm64.Testing.Harness.Serve
public import Arm64.Testing.Harness.SyscallRelCheck
public import Arm64.Testing.Generators.ExternalSuites
public import Arm64.Testing.Generators.HandWrittenVectors
public import Arm64.Testing.Generators.RandomFuzz
public import Arm64.Testing.Generators.CompiledBinary
public import Arm64.Testing.Generators.SyscallTraces
public import Arm64.Testing.Generators.TrustedSuite
public import Arm64.Testing.Conformance.IsaConformance
public import Arm64.Testing.Regression.SyscallFamilies
public import Arm64.Testing.Regression.RelationalSyscalls
public import Arm64.Testing.Regression.StdSyscalls
public import Arm64.Testing.Regression.MadvFree
public import Arm64.Testing.Regression.ReadWritev
public import Arm64.Testing.Regression.IncludeBytes
public import Arm64.Testing.Regression.IsaCoreDecoupling
public import Arm64.Testing.AsciiTests
public import Arm64.Testing.Tours.SpecAdequacyTour

/-!
# `Arm64.Testing`: Trusted-ISA Conformance & Differential Test Umbrella (`Role::Test`)

Untrusted ISA differential harness, generators, and conformance tests depending solely on `Arm64`.
-/

@[expose] public section
