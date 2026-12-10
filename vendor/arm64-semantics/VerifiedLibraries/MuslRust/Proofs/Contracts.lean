/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Shared Function Contracts & Dependency Interfaces (`VerifiedLibraries.MuslRust.Proofs.Contracts`)

- **Layer / Role**: Untrusted reusable library contract surface (`VerifiedLibraries.MuslRust`).
- **Purpose**: Defines position-independent AAPCS64 contracts (`AbiSpec`) and `FrameX16` /
  `FrameX30` framing witnesses for musl's `errno`, syscall return, locking, auxiliary vector,
  memory (`memset`, `memcpy`, `memmove`), I/O (`read`, `write`, `poll`), signal (`sigaction`,
  `signal`, `sigaltstack`), and VM (`mmap`, `mprotect`, `mremap`, `munmap`) routines, plus the
  existential `MuslAllocDepsIface` bundle consumed by `VerifiedLibraries.Mallocng` without
  coupling `Mallocng` to `MuslRust` leaf implementation modules.
-/

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Thread-Local `errno` (`ErrnoOwn`) & Post-Init `__libc` Read-Only Context -/

/-- Existential ownership of the current thread's `errno` 32-bit slot at `TPIDR_EL0 - 0xa4`,
    hiding the concrete `TPIDR_EL0` pointer and current `errno` integer value from callers. -/
def ErrnoOwn : SepProp :=
  ∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal

/-- Persistent post-`__init_libc` fields of musl's `struct __libc` at `libcAddr`:
    `+0x02` `secure`, `+0x03` `need_locks = 0`, `+0x08` `auxv = auxvPtr`, `+0x30` `page_size = 4096`. -/
def LibcPostInitCtx (libcAddr auxvPtr : BitVec 64) (secureByte : BitVec 8 := 0#8) : SepProp :=
  ptsTo (libcAddr + 2#64) .discarded [secureByte, 0#8] ∗
  ptsToU64 (libcAddr + 8#64) .discarded auxvPtr ∗
  ptsToU64 (libcAddr + 0x30#64) .discarded 4096#64

instance instSepPersistentLibcPostInitCtx (libcAddr auxvPtr : BitVec 64) (secureByte : BitVec 8) :
    SepPersistent (LibcPostInitCtx libcAddr auxvPtr secureByte) := by
  unfold LibcPostInitCtx
  infer_instance

/-! ## 2. Leaf Helper Contracts (`dummyNoopSpec`, `setThreadAreaSpec`, `errnoLocationSpec`) -/

/-- Contract for 1-instruction `ret` hooks (`__vm_wait`, `__init_ssp`, `__funcs_on_exit`). -/
def dummyNoopSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames dummyNoopSpec

/-- Contract for `_init` / `_fini` (`crti.o` + `crtn.o`, `16`-byte stack frame, no-op). -/
def initFiniNoopSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames initFiniNoopSpec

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

/-! ## 3. `__syscall_ret` Contracts (`stackNeed := 32` for GCC Frame) -/

/-- Linux AArch64 negative-errno threshold (`-4095 = 0xfffffffffffff001#64`). -/
def syscallErrThreshold : BitVec 64 := 0xfffffffffffff001#64

/-- Non-error contract for `__syscall_ret(r)` when `r < 0xfffffffffffff001#64`: returns `r`
    without touching `errno` (GCC allocates a 32-byte stack frame). -/
def syscallRetOkSpec : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 < syscallErrThreshold⌝
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames syscallRetOkSpec

/-- General contract for `__syscall_ret(r)` across success and negative-errno (`ErrnoOwn`). -/
def syscallRetSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => ErrnoOwn
  post := fun rb rb' =>
    ErrnoOwn ∗ ⌜rb'.x0 = if rb.x0 < syscallErrThreshold then rb.x0 else -1#64⌝

#derive_abi_frames syscallRetSpec

/-! ## 4. Single-Threaded `__lock` / `__unlock` Contracts -/

/-- Single-threaded `__lock(l)`: under `ptsTo (libcAddr + 3#64) dqLibc [0#8]` (`need_locks == 0`),
    returns immediately without touching `*l` or stack. -/
def lockNoopSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (libcAddr + 3#64) dqLibc [0#8]
  post := fun _ _ => ptsTo (libcAddr + 3#64) dqLibc [0#8]

#derive_abi_frames lockNoopSpec

/-- Single-threaded `__unlock(l)`: when `*l = 0#32` (`ptsToU32 rb.x0 dqLock 0#32`),
    returns in 4 instructions without modifying `*l` or touching stack. -/
def unlockNoopSpec (dqLock : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU32 rb.x0 dqLock 0#32
  post := fun rb _ => ptsToU32 rb.x0 dqLock 0#32

#derive_abi_frames unlockNoopSpec

/-! ## 5. `getauxval` & `sysconf(_SC_PAGESIZE)` Contracts -/

/-- Serialize `(tag, val)` auxiliary-vector pairs followed by the 16-byte `(0, 0)` terminator. -/
def encodeAuxvPairs : List (BitVec 64 × BitVec 64) → List (BitVec 8)
  | [] => leBytes64 0#64 ++ leBytes64 0#64
  | (k, v) :: rest => leBytes64 k ++ leBytes64 v ++ encodeAuxvPairs rest

/-- First-match lookup in `pairs` (`0#64` when absent, matching `getauxval` loop semantics). -/
def lookupAuxvFirst (pairs : List (BitVec 64 × BitVec 64)) (tag : BitVec 64) : BitVec 64 :=
  match pairs with
  | [] => 0#64
  | (k, v) :: rest => if k == tag then v else lookupAuxvFirst rest tag

/-- Contract for `getauxval(tag)` (`tag ≠ 23`, `AT_SECURE` handled separately if needed):
    reads `[libcAddr + 8]` -> `auxvPtr`, scans `encodeAuxvPairs pairs` (where all keys are non-zero),
    updates `ErrnoOwn` to `ENOENT` if absent, and returns `lookupAuxvFirst pairs rb.x0`. -/
def getauxvalSpec (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 ≠ 23#64 ∧ rb.x0 ≠ 0#64 ∧
      (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  post := fun rb rb' =>
    ⌜rb'.x0 = lookupAuxvFirst pairs rb.x0⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn

#derive_abi_frames getauxvalSpec

/-- Contract for `sysconf(_SC_PAGESIZE = 30)`: reads `[libcAddr + 0x30] = pageSize` (`4096#64`)
    and returns `4096#64` (`stackNeed := 400`). -/
def sysconfPagesizeSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 400
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 30#32⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 4096#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64

#derive_abi_frames sysconfPagesizeSpec

/-! ## 6. Memory Routine Contracts (`memset`, `memcpy`, `memmove`) -/

/-- Contract for `memset(dst, c, n)` over `ptsToUninit dst n` (`stackNeed := 0`). -/
def memsetUninitSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memsetUninitSpec

/-- Contract for `memset(dst, c, n)` overwriting `ptsTo dst .full oldBs` (`stackNeed := 0`). -/
def memsetSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memsetSpec

/-- Contract for `memcpy(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 0`). -/
def memcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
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

/-- Contract for `memcpy(dst, src, n)` overwriting `ptsTo dst .full dstBs` (`stackNeed := 0`). -/
def memcpySpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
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

/-- Disjoint `memmove(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 0`). -/
def memmoveUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec :=
  memcpyUninitSpec dq srcBs

/-- Disjoint `memmove(dst, src, n)` overwriting `ptsTo dst .full dstBs` (`stackNeed := 0`). -/
def memmoveSpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : AbiSpec :=
  memcpySpec dq dstBs srcBs

/-! ## 7. Standard I/O Contracts (`read`, `write`, `poll`) -/

/-- Contract for `read(0, buf, count)` (`stackNeed := 32`), clamped to `MAX_RW_COUNT`. -/
def muslStdinReadSpec (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2 < syscallErrThreshold ∧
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

/-- Contract for `write(1, buf, count)` (`stackNeed := 32`), clamped to `MAX_RW_COUNT`. -/
def muslStdoutWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧ rb.x2 < syscallErrThreshold ∧
      (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames muslStdoutWriteSpec

/-! ## 8. Virtual Memory Contracts (`mmap`, `mprotect`, `munmap`, `mremap`) & `MuslAllocDepsIface` -/

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`). -/
def mmapAnonRwSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlots 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonRwSpec

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`),
    producing Linux's zero-filled `ptsTo rb'.x0 .full (List.replicate pgLen 0#8)` pages. -/
def mmapAnonRwZeroSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlots 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb'.x0 .full (List.replicate pgLen 0#8) ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonRwZeroSpec

/-- Anonymous `PROT_NONE` `mmap(NULL, len, 0, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`). -/
def mmapAnonProtNoneSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 0#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    vaSlots 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    protNoneRange rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonProtNoneSpec

/-- `MAP_FIXED | MAP_PRIVATE | MAP_ANON` `PROT_NONE` `mmap(addr, len, 0, 0x32, -1, 0)` (`stackNeed := 64`),
    replacing a `MunmapRegion P addr pgLen refund` with a `protNoneRange` guard region. -/
def mmapFixedProtNoneSpec (P : SepProp) (refund : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      MMAP_MIN_ADDR ≤ rb.x0.toNat ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 0#32 ∧
      rb.x3.truncate 32 = 0x32#32 ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64 ∧
      MunmapRegion P rb.x0 pgLen refund⌝ ∗
    P
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb'.x0 = rb.x0⌝ ∗
    protNoneRange rb.x0 pgLen ∗
    anonRange rb.x0 pgLen ∗
    physMem refund

#derive_abi_frames mmapFixedProtNoneSpec

/-- Page-aligned `mprotect(addr, len, PROT_NONE = 0)` over `ptsToUninit` (`stackNeed := 48`). -/
def mprotectUninitToProtNoneSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 0#32⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsToUninit rb.x0 pgLen
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    protNoneRange rb.x0 pgLen

#derive_abi_frames mprotectUninitToProtNoneSpec

/-- Page-aligned `mprotect(addr, len, PROT_READ | PROT_WRITE = 3)` promoting `protNoneRange` to
    `ptsToUninit` (`stackNeed := 48`). -/
def mprotectProtNoneToUninitSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 3#32⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    protNoneRange rb.x0 pgLen ∗
    physMem pgLen
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsToUninit rb.x0 pgLen

#derive_abi_frames mprotectProtNoneToUninitSpec

/-- Page-aligned `munmap(addr, len)` over `MunmapRegion P addr pgLen refund` (`stackNeed := 64`). -/
def munmapSpec (P : SepProp) (refund : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      MunmapRegion P rb.x0 pgLen refund⌝ ∗
    P
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    physMem refund

#derive_abi_frames munmapSpec

/-- Growing `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)` (`stackNeed := 144`):
    either succeeds at `rb'.x0 ≠ -1#64` (transferring `bs` and extending with `ptsToUninit`)
    or returns `MAP_FAILED = -1#64` preserving the original mapping and budget intact! -/
def mremapMaymoveSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧
      newPg ≤ 2 ^ 36 ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlots 2 ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧
        MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧
        rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full bs ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newPg - bs.length) ∗
      anonRange rb'.x0 newPg) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlots 2))

#derive_abi_frames mremapMaymoveSpec

/-- Existential bundle of all `MuslRust` leaf routines invoked by `VerifiedLibraries.Mallocng`
    (`__errno_location`, `__lock`, `__unlock`, `memcpy`, `mmap`, `mprotect`, `munmap`, `mremap`),
    allowing `Mallocng` to verify cleanly in parallel with `MuslRust` Leaves! -/
structure MuslAllocDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  errno_location_ok : ∀ tp : BitVec 64,
    AbiCallOk onExit (pl.symAddr "__errno_location") Ctx (errnoLocationSpec tp)
  lock_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "__lock") Ctx (lockNoopSpec (pl.symAddr "__libc") dqLibc)
  unlock_ok : ∀ dqLock : Dfrac,
    AbiCallOk onExit (pl.symAddr "__unlock") Ctx (unlockNoopSpec dqLock)
  memcpy_uninit_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpyUninitSpec dq srcBs)
  memcpy_ok : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpySpec dq dstBs srcBs)
  mmap_anon_rw_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx mmapAnonRwSpec
  mmap_anon_rw_zero_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx mmapAnonRwZeroSpec
  mmap_anon_protNone_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx mmapAnonProtNoneSpec
  mmap_fixed_protNone_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapFixedProtNoneSpec P refund)
  mprotect_uninit_to_protNone_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  mprotect_protNone_to_uninit_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "munmap") Ctx (munmapSpec P refund)
  mremap_maymove_ok : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "mremap") Ctx (mremapMaymoveSpec bs)

attribute [instance] MuslAllocDepsIface.isPers

/-- Granularity-parameterized `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`). -/
def mmapAnonRwSpecAt (vg : VaGranularity) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ vg.slotBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlotsAt vg 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonRwSpecAt

/-- Granularity-parameterized zero-filled `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)`. -/
def mmapAnonRwZeroSpecAt (vg : VaGranularity) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ vg.slotBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlotsAt vg 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb'.x0 .full (List.replicate pgLen 0#8) ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonRwZeroSpecAt

/-- Granularity-parameterized `PROT_NONE` `mmap(NULL, len, 0, 0x22 | 0x20022, -1, 0)`. -/
def mmapAnonProtNoneSpecAt (vg : VaGranularity) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ vg.slotBytes ∧
      rb.x2.truncate 32 = 0#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    vaSlotsAt vg 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    protNoneRange rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen

#derive_abi_frames mmapAnonProtNoneSpecAt

/-- Granularity-parameterized growing `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)`. -/
def mremapMaymoveSpecAt (vg : VaGranularity) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧
      newPg ≤ vg.slotBytes ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlotsAt vg 2 ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧
        MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧
        rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full bs ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newPg - bs.length) ∗
      anonRange rb'.x0 newPg) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlotsAt vg 2))

#derive_abi_frames mremapMaymoveSpecAt

/-- Granularity-parameterized `MuslAllocDepsIface`. -/
structure MuslAllocDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  errno_location_ok : ∀ tp : BitVec 64,
    AbiCallOk onExit (pl.symAddr "__errno_location") Ctx (errnoLocationSpec tp)
  lock_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "__lock") Ctx (lockNoopSpec (pl.symAddr "__libc") dqLibc)
  unlock_ok : ∀ dqLock : Dfrac,
    AbiCallOk onExit (pl.symAddr "__unlock") Ctx (unlockNoopSpec dqLock)
  memcpy_uninit_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpyUninitSpec dq srcBs)
  memcpy_ok : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpySpec dq dstBs srcBs)
  mmap_anon_rw_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwSpecAt vg)
  mmap_anon_rw_zero_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwZeroSpecAt vg)
  mmap_anon_protNone_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonProtNoneSpecAt vg)
  mmap_fixed_protNone_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapFixedProtNoneSpec P refund)
  mprotect_uninit_to_protNone_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  mprotect_protNone_to_uninit_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "munmap") Ctx (munmapSpec P refund)
  mremap_maymove_ok : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "mremap") Ctx (mremapMaymoveSpecAt vg bs)

attribute [instance] MuslAllocDepsIfaceAt.isPers

/-- Non-`mremap` core subset of `MuslAllocDepsIfaceAt`, for binaries that omit `realloc`/`mremap`. -/
structure MuslAllocCoreDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  errno_location_ok : ∀ tp : BitVec 64,
    AbiCallOk onExit (pl.symAddr "__errno_location") Ctx (errnoLocationSpec tp)
  lock_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "__lock") Ctx (lockNoopSpec (pl.symAddr "__libc") dqLibc)
  unlock_ok : ∀ dqLock : Dfrac,
    AbiCallOk onExit (pl.symAddr "__unlock") Ctx (unlockNoopSpec dqLock)
  memcpy_uninit_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpyUninitSpec dq srcBs)
  memcpy_ok : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") Ctx (memcpySpec dq dstBs srcBs)
  mmap_anon_rw_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwSpecAt vg)
  mmap_anon_rw_zero_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwZeroSpecAt vg)
  mmap_anon_protNone_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonProtNoneSpecAt vg)
  mmap_fixed_protNone_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapFixedProtNoneSpec P refund)
  mprotect_uninit_to_protNone_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  mprotect_protNone_to_uninit_ok : ∀ dqLibc : Dfrac,
    AbiCallOk onExit (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ (P : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "munmap") Ctx (munmapSpec P refund)

attribute [instance] MuslAllocCoreDepsIfaceAt.isPers

/-- Forget `mremap_maymove_ok` to view any `MuslAllocDepsIfaceAt` as a `MuslAllocCoreDepsIfaceAt`. -/
def MuslAllocDepsIfaceAt.toCore {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocDepsIfaceAt vg onExit pl) :
    MuslAllocCoreDepsIfaceAt vg onExit pl where
  Ctx := d.Ctx
  isPers := d.isPers
  errno_location_ok := d.errno_location_ok
  lock_ok := d.lock_ok
  unlock_ok := d.unlock_ok
  memcpy_uninit_ok := d.memcpy_uninit_ok
  memcpy_ok := d.memcpy_ok
  mmap_anon_rw_ok := d.mmap_anon_rw_ok
  mmap_anon_rw_zero_ok := d.mmap_anon_rw_zero_ok
  mmap_anon_protNone_ok := d.mmap_anon_protNone_ok
  mmap_fixed_protNone_ok := d.mmap_fixed_protNone_ok
  mprotect_uninit_to_protNone_ok := d.mprotect_uninit_to_protNone_ok
  mprotect_protNone_to_uninit_ok := d.mprotect_protNone_to_uninit_ok
  munmap_ok := d.munmap_ok

@[simp] theorem MuslAllocDepsIfaceAt.toCore_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocDepsIfaceAt vg onExit pl) :
    d.toCore.Ctx = d.Ctx := rfl

/-! ## 10. Signal Masking, `raise(SIGABRT)`, & `abort()` Contracts (`D1.A`) -/

/-- Raw 64-bit application signal mask stored in musl's `.rodata.app_mask` (`0xfffffffc7fffffff`). -/
def muslAppMaskRaw : BitVec 64 := 0xfffffffc7fffffff#64

/-- Effective kernel-blocked mask installed by `__block_app_sigs` (`muslAppMaskRaw &&& ~~~SIG_UNBLOCKABLE_MASK`). -/
def muslAppMask : BitVec 64 := muslAppMaskRaw &&& ~~~SIG_UNBLOCKABLE_MASK

/-- Raw 64-bit all-signals mask stored in musl's `.rodata.all_mask` (`0xffffffffffffffff`). -/
def muslAllMaskRaw : BitVec 64 := 0xffffffffffffffff#64

/-- Effective kernel-blocked mask installed by `__block_all_sigs` (`muslAllMaskRaw &&& ~~~SIG_UNBLOCKABLE_MASK`). -/
def muslAllMask : BitVec 64 := muslAllMaskRaw &&& ~~~SIG_UNBLOCKABLE_MASK

/-- AAPCS64 contract for `__block_app_sigs(set)` writing the previous signal mask into
    `ptsToUninit rb.x0 8` (`stackNeed := 0`). -/
def blockAppSigsUninitSpec (mask pend : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
    sigMaskOwn mask ∗
    sigPendingOwn pend ∗
    ptsToUninit rb.x0 8
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
    sigPendingOwn pend ∗
    ptsTo rb.x0 .full (leBytes64 mask)

#derive_abi_frames blockAppSigsUninitSpec

/-- AAPCS64 contract for `__block_all_sigs(NULL)` (`rb.x0 = 0#64`, `stackNeed := 0`). -/
def blockAllSigsNullSpec (mask pend : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
    sigMaskOwn mask ∗
    sigPendingOwn pend
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    sigMaskOwn ((mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
    sigPendingOwn pend

#derive_abi_frames blockAllSigsNullSpec

/-- Normal-return AAPCS64 contract for `__restore_sigs(set)` when no pending signal becomes
    deliverable (`stackNeed := 0`). -/
def restoreSigsSpec (dqSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ setBs.length = 8 ∧
      (pend &&& ~~~(word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
    ptsTo rb.x0 dqSet setBs ∗
    sigMaskOwn mask ∗
    sigPendingOwn pend
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x0 dqSet setBs ∗
    sigMaskOwn (word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
    sigPendingOwn pend

#derive_abi_frames restoreSigsSpec

/-- Non-returning `SIGABRT`-delivery AAPCS64 contract for `__restore_sigs(set)` when `SIGABRT` is
    pending (`sigPendingOwn SIGABRT_BIT`), unblocked in `oldMask`, and has `SIG_DFL` disposition. -/
def restoreSigsDeliverSigabrtSpec (onExit : ProcessOutcome → Prop)
    (dqSet dqFs : Dfrac) (oldMask mask : BitVec 64)
    (acts : BitVec 32 → SigAction)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧
      (oldMask &&& SIGABRT_BIT) = 0#64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    ptsTo rb.x0 dqSet (leBytes64 oldMask) ∗
    sigActionsOwn acts ∗
    sigMaskOwn mask ∗
    sigPendingOwn SIGABRT_BIT ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames restoreSigsDeliverSigabrtSpec

/-- Non-returning AAPCS64 contract for `raise(SIGABRT)` (`w0 = 6`, `stackNeed := 192` = `160` local
    frame + `32` `__syscall_ret`): blocks application signals, queues `SIGABRT` via `tkill(1, 6)`,
    and delivers `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`) on `__restore_sigs`. -/
def raiseSigabrtSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = LINUX_SIGABRT ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
    sigActionsOwn acts ∗
    sigMaskOwn mask ∗
    sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames raiseSigabrtSpec

/-- Non-returning AAPCS64 contract for musl `abort()` (`stackNeed := 256` = `64` local frame +
    `192` `raise(6)`): immediately terminates with `.Signaled 6#7` (`exitCode = 134#64`,
    `signal = some 6`) inside `raise(6)`. -/
def abortSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 256
  pre := fun _ =>
    ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
    sigActionsOwn acts ∗
    sigMaskOwn mask ∗
    sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames abortSpec

end VerifiedLibraries.MuslRust
end
