/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Program
public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Stdio
public import Arm64.Trusted.Syscalls.FileIo
public import Arm64.Trusted.Syscalls.Fs.Select
public import Arm64.Trusted.Syscalls.Alloc
public import Arm64.Trusted.Syscalls.Kernel.Signal
public import Arm64.Trusted.Syscalls.Kernel.Time
public import Arm64.Trusted.Syscalls.Drivers.Random
public import Arm64.Trusted.Syscalls.Kernel.Sys

/-!
# Linux AArch64 Syscall Families Umbrella (`Arm64.Trusted.Syscalls`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Re-exports the modular Linux AArch64 syscall families under
  `Arm64/Trusted/Syscalls/` (`Include/Uapi`, `Stdio`, `FileIo`, `Fs/Select`, `Alloc`,
  `Kernel/Signal`, `Kernel/Time`, `Drivers/Random`, `Kernel/Sys`) and defines the empty bundle
  `Syscall.none`, the full 32-entry dispatch table `Syscall.standardTable`, and `Syscall.standard`.
- **When to read**: Read `Arm64/Trusted/Syscalls/README.md` to pick the minimal bundle for a
  specification (`Syscall.none`, `Syscall.stdioCli`, `Syscall.fileIo`, ...) so unused syscall families
  stay outside the theorem statement's transitive constant closure.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Empty dispatch table: every `SVC #0` fails closed with `.Exception "unmodeled syscall (svc)"`. -/
def none : SyscallRel := dispatch []

/-- Complete 32-syscall Linux AArch64 dispatch table combining all modeled families. -/
def standardTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable ++ pollTable ++ allocTable ++ signalsTable ++ timeTable ++ randomTable ++ miscTable

/-- Full modeled Linux AArch64 syscall relation (`32` syscalls across `Stdio`, `FileIo`, `Poll`,
    `Alloc`, `Signals`, `Time`, `Random`, and `Misc`). -/
def standard : SyscallRel := dispatch standardTable

end Syscall

/-- Default Linux hook-free `Program` configured with relational `Syscall.standard`. -/
def Program.linux : Program := CpuProgram.ofSvc Syscall.standard

end Arm64
