/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Musl.Generated.MuslAtoms
public import VerifiedLibraries.Musl.Proofs.Pure.Auxv
public import VerifiedLibraries.Musl.Proofs.Pure.Tls

/-!
# Reusable Musl Function Contracts & Existential Interfaces (`VerifiedLibraries.Musl.Proofs.Interfaces`)

- **Layer / Role**: Untrusted reusable library contract surface (`VerifiedLibraries.Musl`).
- **Purpose**: Defines position-independent AAPCS64 contracts (`AbiSpec`) and `FrameX16` /
  `FrameX30` framing witnesses for musl's startup, TLS/errno, memory (`memset`, `memcpy`), and
  stdio (`read`, `write`) routines, together with the existential `MuslStdioIface` interface
  consumed by downstream C/Rust clients without exposing musl's internal atoms or globals.
-/

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Existential Thread-Local `errno` Ownership (`ErrnoOwn`) -/

/-- Existential ownership of the current thread's `errno` 32-bit slot at `TPIDR_EL0 - 0xa4`
    (`struct __pthread` offset `+0x24`), hiding the concrete `TPIDR_EL0` pointer and current
    `errno` integer value from callers. -/
def ErrnoOwn : SepProp :=
  ∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal

/-! ## 2. Leaf Helper Contracts (`dummyNoopSpec`, `setThreadAreaSpec`, `errnoLocationSpec`) -/

/-- Contract for musl's 1-instruction `ret` hooks (`_init`, `__init_ssp`, `__funcs_on_exit`,
    `_fini`, `__stdio_exit`). -/
def dummyNoopSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames dummyNoopSpec

/-- Contract for `__set_thread_area(tp)`: writes `TPIDR_EL0 := rb.x0` and returns `0`. -/
def setThreadAreaSpec (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => tpidrOwn .full oldTp
  post := fun rb rb' => tpidrOwn .full rb.x0 ∗ ⌜rb'.x0 = 0#64⌝

#derive_abi_frames setThreadAreaSpec

/-- Contract for `__errno_location(void)`: reads `TPIDR_EL0 = tp` and returns `tp - 0xa4#64`. -/
def errnoLocationSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rb' => tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝

#derive_abi_frames errnoLocationSpec

/-! ## 3. `__syscall_ret` Contracts (Fast Non-Error & General `ErrnoOwn`) -/

/-- Zero-stack fast-path contract for `__syscall_ret(r)` when `r < 0xfffffffffffff001#64`
    (non-error Linux syscall return): returns `r` without touching stack or `errno`. -/
def syscallRetOkSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 < Pure.syscallErrThreshold⌝
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames syscallRetOkSpec

/-- Full general contract for `__syscall_ret(r)` across both success (`r < 0xfffffffffffff001#64`,
    returning `r`) and negative-errno (`r ≥ 0xfffffffffffff001#64`, storing `-w0` into `*errno`
    and returning `-1#64`). -/
def syscallRetSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => ErrnoOwn
  post := fun rb rb' =>
    ErrnoOwn ∗ ⌜rb'.x0 = if rb.x0 < Pure.syscallErrThreshold then rb.x0 else -1#64⌝

#derive_abi_frames syscallRetSpec

/-! ## 4. Memory Routine Contracts (`memset`, `memcpy`) -/

/-- Contract for `memset(dst, c, n)` over uninitialized writable destination memory
    `ptsToUninit dst n`: initializes `[dst, dst + n)` to `List.replicate n (c.truncate 8)` and
    returns `dst`. -/
def memsetUninitSpec : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memsetUninitSpec

/-- Contract for `memset(dst, c, n)` overwriting an existing byte slice `ptsTo dst .full oldBs`
    of length `n`. -/
def memsetSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memsetSpec

/-- Contract for `memcpy(dst, src, n)` copying `ptsTo src dq srcBs` (for ANY fraction `dq : Dfrac`)
    into uninitialized writable destination `ptsToUninit dst n` and returning `dst`. -/
def memcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memcpyUninitSpec

/-- Contract for `memcpy(dst, src, n)` overwriting `ptsTo dst .full dstBs` with `srcBs`. -/
def memcpySpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜dstBs.length = rb.x2.toNat ∧
      srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full dstBs ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memcpySpec

/-! ## 5. Init / Fini Array Contracts (`__libc_start_init`, `__libc_exit_fini`) -/

/-- Contract for `__libc_start_init(void)` when `__init_array_start = __init_array_end` (no C++ /
    `__attribute__((constructor))` global initializers). -/
def libcStartInitEmptySpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames libcStartInitEmptySpec

/-- Contract for `__libc_exit_fini(void)` when `__fini_array_start = __fini_array_end` (no global
    destructors). -/
def libcExitFiniEmptySpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames libcExitFiniEmptySpec

/-! ## 6. Standard I/O Contracts (`read`, `write`) & Existential `MuslStdioIface` -/

/-- Contract for `read(0, buf, count)` on standard input (`stdinStream rem`) into an uninitialized
    writable buffer `ptsToUninit buf count` (`count < 0xfffffffffffff001#64`). Reads
    `chunk := rem.take count`, advances `stdinStream` to `rem.drop count`, and returns
    `chunk.length` in `x0`. -/
def muslStdinReadSpec (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2 < Pure.syscallErrThreshold ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x1 rb.x2.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

#derive_abi_frames muslStdinReadSpec

/-- Contract for `write(1, buf, count)` on standard output (`stdoutStream outBytes`) from a buffer
    `ptsTo buf dq bs` of arbitrary fraction `dq : Dfrac` (`count = bs.length < 0xfffffffffffff001`),
    clamped to `MAX_RW_COUNT` per Linux `sys_write`. -/
def muslStdoutWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧ rb.x2 < Pure.syscallErrThreshold ∧
      (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames muslStdoutWriteSpec

/-- Existential library interface for musl's `read` and `write` standard-stream wrappers at symbol
    addresses `readAddr` and `writeAddr`. Clients quantify over `(stdio : MuslStdioIface ...)` and
    never mention `readAtom`, `writeAtom`, `syscall_cpAtom`, or `syscall_retAtom`. -/
structure MuslStdioIface (onExit : ProcessOutcome → Prop)
    (readAddr writeAddr : BitVec 64) where
  /-- Abstract persistent code/rodata context required by the `read`/`write` implementation. -/
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  /-- Verified `read(0, buf, count)` contract at `readAddr`. -/
  read_ok : ∀ rem : List (BitVec 8),
    AbiCallOk onExit readAddr Ctx (muslStdinReadSpec rem)
  /-- Verified `write(1, buf, count)` contract at `writeAddr`. -/
  write_ok : ∀ (dq : Dfrac) (bs outBytes : List (BitVec 8)),
    AbiCallOk onExit writeAddr Ctx (muslStdoutWriteSpec dq bs outBytes)

attribute [instance] MuslStdioIface.isPers

end VerifiedLibraries.Musl
end
