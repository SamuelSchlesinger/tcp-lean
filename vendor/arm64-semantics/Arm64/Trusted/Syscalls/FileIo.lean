/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Stdio
public import Arm64.Trusted.Syscalls.Fs.ReadWrite
public import Arm64.Trusted.Syscalls.Fs.Open
public import Arm64.Trusted.Syscalls.Fs.Stat
public import Arm64.Trusted.Syscalls.Fs.Fcntl
public import Arm64.Trusted.Syscalls.Fs.Ioctl

/-!
# File-System and File-Descriptor Syscalls

Re-exports `Arm64.Trusted.Syscalls.Fs.{ReadWrite,Open,Stat,Fcntl,Ioctl}` and bundles their
handlers with `Stdio` into `Syscall.fileIoOnlyTable`, `Syscall.fileIoTable`, and `Syscall.fileIo`.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Dispatch entries specific to file-descriptor and path operations (excluding `Stdio`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_FCNTL, SvcRel.ofFn execFcntl),
   (SYS_IOCTL, SvcRel.ofFn execIoctl),
   (SYS_OPENAT, SvcRel.ofFn execOpenat),
   (SYS_CLOSE, SvcRel.ofFn execClose),
   (SYS_LSEEK, SvcRel.ofFn execLseek),
   (SYS_PREAD64, SvcRel.ofFn execPread64),
   (SYS_FSTAT, SvcRel.ofFn execFstat)]

/-- Dispatch table for stream + file I/O (`Stdio` plus `fcntl`, `ioctl`, `openat`, `close`,
    `lseek`, `pread64`, and `fstat`). -/
def fileIoTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable

/-- Bundle permitting standard I/O, process exit, and file-system syscalls (`13` syscalls). -/
def fileIo : SyscallRel := dispatch fileIoTable

end Syscall

end Arm64
