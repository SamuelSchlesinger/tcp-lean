/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# Trusted Effect-Trace Demonstration Specifications (`ProofLib.Testing.Effects.Specs`)

- **Layer / Role**: Untrusted test specification vocabulary (`ProofLib:Testing`, `Role::Test`,
  importing only `Arm64.Trusted.Process` — zero `ProofLib`).
- **Purpose**: Pins three reproducible static AArch64 `ET_EXEC` ELF64 binaries (`cat_c.elf` in C,
  `cat_rs.elf` in Rust, and `ct_upper.elf` in branchless constant-time C) and states four
  demonstration contracts directly over `Arm64.Trusted.Process`:
  1. `CtUpperConstantTimeStmt`: constant-time (`ElfConstantTime`) on `ct_upper.elf` across
     arbitrary secret `stdin` bytes of equal length.
  2. `CatCRustSyscallEquivStmt`: logical syscall-trace equivalence (`ElfSyscallEquiv`) between
     C `cat_c.elf` (stack buffer) and Rust `cat_rs.elf` (`.bss` buffer), both alternating 64-byte
     `read` and `write` syscalls until EOF.
  3. `CatCReadDiffDataEquivStmt`: equal `read` syscall traces across differing `stdin` bytes of
     equal length on `cat_c.elf`.
  4. `CtUpperLinearBoundsStmt`: functional correctness plus exact linear memory-access byte
     bound (`memAccessBytes`) via core `ElfRunsTo` on `ct_upper.elf`.
-/

set_option autoImplicit false

@[expose] public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process

/-- Compiled C `cat` ELF64 binary (alternating 64-byte `read`/`write`, stack buffer), pinned by SHA-256. -/
def catCBytes : List (BitVec 8) :=
  file_bytes% "Fixtures/cat_c.elf" sha256 "1d4d739853a75f311848f05b099b3c4f4134969390c67f3f8cfd522822c8404c"

/-- Compiled Rust `cat` ELF64 binary (alternating 64-byte `read`/`write`, static `.bss` buffer), pinned by SHA-256. -/
def catRsBytes : List (BitVec 8) :=
  file_bytes% "Fixtures/cat_rs.elf" sha256 "bee721aa4da99c7d411816580fc3cdad8ae418e0c8d24c0456cdd283fe82cbc0"

/-- Compiled C branchless constant-time ASCII uppercase ELF64 binary, pinned by SHA-256. -/
def ctUpperBytes : List (BitVec 8) :=
  file_bytes% "Fixtures/ct_upper.elf" sha256 "43be4cd5011e89e9736ca9cf16ef974112c9d298cf2abe68bab7d51935902381"

/-- Map ASCII lowercase `'a'..'z'` (`0x61..0x7a`) to `'A'..'Z'` (`b - 0x20`). -/
def asciiUpperByte (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b ∧ b ≤ 0x7a#8 then b - 0x20#8 else b

/-- Public view exposing the process environment and `stdin.length` while keeping `stdin` bytes
    secret. -/
def publicStdinLenView (i : ProcessInputs) :
    List (List (BitVec 8)) × List (List (BitVec 8)) × List (BitVec 8) ×
    List (String × List (BitVec 8)) × List String × ProcessInit × Nat :=
  (i.argv, i.envp, i.execfn, i.files, i.dirs, i.init, i.stdin.length)

/-- Demo 1: `ct_upper.elf` is constant-time (`ctTraceEquiv`) with respect to all `stdin` byte
    contents at any fixed process environment and `stdin.length`. -/
def CtUpperConstantTimeStmt : Prop :=
  ElfConstantTime ctUpperBytes
    (fun inputs => inputs.Valid)
    publicStdinLenView

/-- Demo 2: Compiled C `cat_c.elf` (stack buffer) and compiled Rust `cat_rs.elf` (`.bss` buffer),
    both looping alternating 64-byte `read` and `write` syscalls until EOF, emit identical
    interleaved logical `syscallTrace`s and identical observable outcomes for every valid input
    of arbitrary `stdin` length. -/
def CatCRustSyscallEquivStmt : Prop :=
  ElfSyscallEquiv catCBytes catRsBytes
    (fun inputs => inputs.Valid)

/-- Retain only `read` syscall events from an effect trace. -/
def readSyscalls (tr : List Effect) : List SyscallEvent :=
  (syscallTrace tr).filter fun
    | .read _ _ _ => true
    | _ => false

/-- Demo 2b: On `cat_c.elf`, two runs with the same process environment and equal `stdin.length`
    (even with differing `stdin` byte contents) produce identical `read` syscall traces. -/
def CatCReadDiffDataEquivStmt : Prop :=
  ∃ img,
    ElfImage.parse catCBytes = .ok img ∧
    ∀ i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂,
      i₁.Valid → i₂.Valid →
      publicStdinLenView i₁ = publicStdinLenView i₂ →
      img.loadState i₁ = .ok s0₁ → ProcessExitsWithTrace Program.pureMem s0₁ out₁ tr₁ →
      img.loadState i₂ = .ok s0₂ → ProcessExitsWithTrace Program.pureMem s0₂ out₂ tr₂ →
      readSyscalls tr₁ = readSyscalls tr₂

/-- Demo 3: `ct_upper.elf` is functionally correct and satisfies an exact linear memory-access
    volume bound over all valid inputs of arbitrary `stdin` length `n`:
    - `memAccessBytes tr = 4 * n` (`read` write + `LDRB` + `STRB` + `write` read). -/
def CtUpperLinearBoundsStmt : Prop :=
  ElfRunsTo ctUpperBytes
    (fun inputs => inputs.Valid)
    (fun inputs out =>
      out.exitCode = 0#64 ∧
      out.signal = none ∧
      out.stdout = inputs.stdin.map asciiUpperByte ∧
      out.stderr = [] ∧
      out.fs.entries = (initFsState inputs).entries)
    (fun _ _ => False)
    Program.pureMem
    (fun inputs _ tr =>
      memAccessBytes tr = 4 * inputs.stdin.length)

end ProofLib.Testing.Effects

end
