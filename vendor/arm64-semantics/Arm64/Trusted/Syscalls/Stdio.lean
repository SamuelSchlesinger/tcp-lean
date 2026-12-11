/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Fs.ReadWrite
public import Arm64.Trusted.Syscalls.Fs.ReadWritev
public import Arm64.Trusted.Syscalls.Kernel.Exit

/-!
# Standard I/O and Process Exit Syscalls

Re-exports [`Fs/ReadWrite.lean`](Fs/ReadWrite.lean), [`Fs/ReadWritev.lean`](Fs/ReadWritev.lean),
and [`Kernel/Exit.lean`](Kernel/Exit.lean), and defines the syscall dispatch tables and bundles
`Syscall.stdioWrite` and `Syscall.stdioCli`.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Single-entry dispatch table for `write` (`64`) only. -/
def stdioWriteTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_WRITE, SvcRel.ofFn execWrite)]

/-- Dispatch table for standard stream I/O and process termination (`read`, `write`, `readv`,
    `writev`, `exit`, `exit_group`). -/
def stdioTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_READ, SvcRel.ofFn execRead),
   (SYS_WRITE, SvcRel.ofFn execWrite),
   (SYS_READV, SvcRel.ofFn execReadv),
   (SYS_WRITEV, SvcRel.ofFn execWritev),
   (SYS_EXIT, SvcRel.ofFn execExit),
   (SYS_EXIT_GROUP, SvcRel.ofFn execExit)]

/-- Bundle permitting only `write` (`64`). -/
def stdioWrite : SyscallRel := dispatch stdioWriteTable

/-- Bundle permitting `read` (`63`), `write` (`64`), `readv` (`65`), `writev` (`66`), `exit` (`93`),
    and `exit_group` (`94`). -/
def stdioCli : SyscallRel := dispatch stdioTable

end Syscall

end Arm64
