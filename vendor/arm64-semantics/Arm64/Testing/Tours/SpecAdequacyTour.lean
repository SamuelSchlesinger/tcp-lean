/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted
public import Specs.Dsl
public import Arm64.Testing.Proofs.SpecAdequacyKit

/-!
# Specification-Language Adequacy: A Guided Tour (`Arm64.Testing.Tours.SpecAdequacyTour`)

- **Layer / Role**: Untrusted test code (`Lib::Arm64Testing`, `Role::Test`, outside the TCB).
  Imports only `Arm64.Trusted`, `Specs.Dsl`, and the supporting lemmas in
  [`Proofs/SpecAdequacyKit.lean`](../Proofs/SpecAdequacyKit.lean) — **zero `ProofLib` or `Iris`
  imports**. Nothing in the TCB or proofs imports this file (enforced by `tcb-map`).
- **Audience**: A human reviewer auditing the opt-in library specification language in
  [`Specs/Dsl/`](../../../Specs/Dsl.lean). Read this file top to bottom; the supporting proofs
  live in [`Proofs/SpecAdequacyKit.lean`](../Proofs/SpecAdequacyKit.lean) and are not part of the
  reading path.
- **Key results**: `memSwapSpec_adequacy`, `upperBufSpec_adequacy`, `memsetSpec_adequacy`,
  `optionLookupSpec_adequacy`, `stackStoreSpec_adequacy`, `badRet_not_subroutine_ok`, and
  `elfLib_subroutineOk_unfold` show that `Specs.Dsl.subroutine_ok` and `Specs.Dsl.ElfLib.subroutineOk`
  project directly to plain statements about `Arm64.Steps Program.pureMem`, `State.readReg64`,
  `Memory.read8`, `Memory.read64`, `Memory.readBytes`, and `ElfImage.parse` — with **no separation
  logic in the conclusion**.

## Why this file exists: the Iris analogy

Iris proves program properties in a higher-order separation logic with ghost state and invariants,
then uses an *adequacy theorem* to project a triple `{P} e {Q}` down to the plain operational
semantics: `e` does not fault, and if it terminates its result satisfies `Q`. A reviewer can read
that final statement without knowing how the logic is built.

The opt-in library specification DSL in `Specs/Dsl/` (isolated via `LIBRARY_SPEC_MODULES` so
whole-process campaigns never pull it into their trusted closure) has the same layered shape:

| Surface layer (`Specs/Dsl/`) | What it means |
| :--- | :--- |
| `c_spec` / `rust_spec` (`Abi.lean`) | syntax that elaborates to a `Specs.Dsl.Spec α` record |
| `Spec α` with `pre` / `post` / `onPanic` / `onExit` / `onOom` (`Hoare.lean`) | separation-logic assertions over ghost value `x : α` |
| `SepProp`, `∗`, `↦₈`, `↦₆₄`, `↦ₛ`, `memRegion`, `stackFrame`, `⌜φ⌝` (`SepLogic.lean`) | predicates on partial byte heaps (`Heap → Prop`) |
| `SemType`, `Uninit n ⇝ Bytes bs`, `RustAbi.optionU64` (`Types.lean`, `RustAbi.lean`) | per-C/Rust-ABI ownership and return encodings |
| `subroutine_ok` & `ElfLib.subroutineOk` (`Hoare.lean`) | for every ghost value `x` and every frame `R`, execution under `Program.pureMem` reaches a valid outcome |

A reviewer reading the theorems below sees exactly what `Specs.Dsl` guarantees on the trusted
hardware semantics (`Arm64.Steps Program.pureMem`) without unfolding `SepProp`, `∗`, or any macro.
If a macro expansion silently dropped a clause (such as `returns` or `requires`) or `subroutine_ok`
forgot the caller frame `R`, these adequacy theorems would not typecheck.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Testing.SpecAdequacyTour

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## §0 Reading guide: the trusted definitions behind `subroutine_ok`

Here are the definitions in `Specs/Dsl/` that the supporting kit unfolds (see
[`Specs/Dsl/SepLogic.lean`](../../../Specs/Dsl/SepLogic.lean),
[`Specs/Dsl/Core.lean`](../../../Specs/Dsl/Core.lean), and
[`Specs/Dsl/Linux.lean`](../../../Specs/Dsl/Linux.lean) for exact definitions):

* `Heap` pairs a partial byte map `phys : BitVec 64 → Option HeapCell` (`.rw b`, `.ro b`,
  `.protNone`, `.lazy`) with ghost `auth`/`frag` maps; `SepProp` wraps `holds : Heap → Prop`.
* `m ⊨ P` holds when some heap `h` satisfies `P.holds h` and `h.Matches m` (every `.rw b` cell
  matches `m.read8 a = b`, `m.perm a = some Perm.rw`, and `m.isLazyFree a = false`; every `.ro b`
  cell has `(m.perm a).r = true` and `m.isLazyFree a = false`).
* `WellFormedEntry s₀` requires `UserVaMapped s₀.mem` (every mapped address lies below `2 ^ 48`)
  and `SigStateInv s₀` (pending signals are blocked and at most `SIGABRT`).
* `AapcsEntry s₀ entry` requires `s₀.pc = entry`, `s₀.status = .Running`, and `s₀.spAligned = true`.
* `subroutine_ok codeLoaded entry spec` says: for every ghost value `x`, every caller frame
  `R : SepProp`, and every well-formed entry state `s₀` satisfying `codeLoaded s₀.mem` and
  `s₀.mem ⊨ spec.pre x s₀ ∗ R`, there exists `sf` with `Steps Program.pureMem s₀ sf` satisfying
  `SubroutineOutcome spec x R s₀ sf` (normal return preserving `sp` and `X19..X29`/`D8..D15` plus
  `spec.post ∗ R`, or one of the `onPanic`/`onExit`/`onOom` branches, which default to `⌜False⌝`).
* `ElfLib.subroutineOk lib sym spec` ties `subroutine_ok` to concrete static ELF64 bytes:
  `ElfImage.parse lib.bytes = .ok img`, `findSymbolAddr? img sym = some entry`, and
  `subroutine_ok (ElfCodeLoaded img) entry spec`.

## §1 Example 1: `c_spec` (`mem_swap` and `upper_buf`)

### (a) Swap two 64-bit words in memory (`mem_swap`)

```c
void mem_swap(uint64_t *a, uint64_t *b) {
    uint64_t tmp = *a;
    *a = *b;
    *b = tmp;
}
```
-/

c_spec memSwapSpec fn% (ptrA : ptr, ptrB : ptr) ∀ (vA vB : u64) where
  requires (ptrA ↦₆₄ vA) ∗ (ptrB ↦₆₄ vB)
  ensures (ptrA ↦₆₄ vB) ∗ (ptrB ↦₆₄ vA)

/-! The elaborated `Spec` record, checked by `rfl`: -/

example (ptrA ptrB vA vB : BitVec 64) (s0 : State) :
    memSwapSpec.pre (ptrA, ptrB, vA, vB) s0 =
      (⌜s0.readReg64 .x0 = ptrA ∧ s0.readReg64 .x1 = ptrB⌝ ∗
        ((ptrA ↦₆₄ vA) ∗ (ptrB ↦₆₄ vB))) := rfl

example (ptrA ptrB vA vB : BitVec 64) (s0 sf : State) :
    memSwapSpec.post (ptrA, ptrB, vA, vB) s0 sf =
      ((ptrA ↦₆₄ vB) ∗ (ptrB ↦₆₄ vA)) := rfl

/-- **Operational adequacy of `memSwapSpec`.** Any code meeting `memSwapSpec` terminates without
    fault, panic, exit, or OOM before return, preserves `SP` and all AAPCS64 callee-saved
    registers, swaps `*ptrA` and `*ptrB`, and leaves every other readable byte unchanged. -/
theorem memSwapSpec_adequacy (codeLoaded : Memory → Prop) (entry : BitVec 64) :
    subroutine_ok codeLoaded entry memSwapSpec →
    ∀ (s₀ : State) (ptrA ptrB : BitVec 64),
      -- Entry state is Running at `entry`, 16-byte aligned SP, well-formed user VA/signals,
      -- code loaded, X0 = ptrA, X1 = ptrB:
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = ptrA →
      s₀.readReg64 .x1 = ptrB →
      -- [ptrA, ptrA + 8) and [ptrB, ptrB + 8) are mapped read-write, non-MADV_FREE, and disjoint:
      (∀ a : BitVec 64, (a - ptrA).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - ptrB).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - ptrA).toNat < 8 → 8 ≤ (a - ptrB).toNat) →
      -- CONCLUSION (zero separation logic):
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        -- *ptrA and *ptrB are swapped:
        s'.mem.read64 ptrA = s₀.mem.read64 ptrB ∧
        s'.mem.read64 ptrB = s₀.mem.read64 ptrA ∧
        -- Every other readable byte is unchanged (the frame property):
        (∀ a : BitVec 64, 8 ≤ (a - ptrA).toNat → 8 ≤ (a - ptrB).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ :=
  fun h_ok => memSwap_spec_adequacy h_ok

/-! ### (b) In-place byte-slice transform (`upper_buf`)

```c
void upper_buf(unsigned char *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        unsigned char c = buf[i];
        if (c >= 'a' && c <= 'z') buf[i] = c - 32;
    }
}
```
-/

/-- Pure ASCII lowercase-to-uppercase byte map (`'a'..'z'` → `'A'..'Z'`). -/
def tourAsciiUpper (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b ∧ b ≤ 0x7a#8 then b - 0x20#8 else b

c_spec upperBufTourSpec fn% (buf : ptr, len : usize) ∀ (bs : List (BitVec 8)) where
  requires_cond len.toNat = bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64
  requires buf ↦ₛ bs
  ensures buf ↦ₛ bs.map tourAsciiUpper

example (buf len : BitVec 64) (bs : List (BitVec 8)) (s0 : State) :
    upperBufTourSpec.pre (buf, len, bs) s0 =
      (⌜s0.readReg64 .x0 = buf ∧ s0.readReg64 .x1 = len ∧
          len.toNat = bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (buf ↦ₛ bs)) := rfl

example (buf len : BitVec 64) (bs : List (BitVec 8)) (s0 sf : State) :
    upperBufTourSpec.post (buf, len, bs) s0 sf =
      (buf ↦ₛ bs.map tourAsciiUpper) := rfl

/-- **Operational adequacy of `upperBufTourSpec`.** -/
theorem upperBufSpec_adequacy (codeLoaded : Memory → Prop) (entry : BitVec 64) :
    subroutine_ok codeLoaded entry upperBufTourSpec →
    ∀ (s₀ : State) (buf len : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = buf →
      s₀.readReg64 .x1 = len →
      buf.toNat + len.toNat ≤ 2 ^ 64 →
      (∀ a : BitVec 64, (a - buf).toNat < len.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.mem.readBytes buf len.toNat = (s₀.mem.readBytes buf len.toNat).map tourAsciiUpper ∧
        (∀ a : BitVec 64, len.toNat ≤ (a - buf).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ :=
  fun h_ok => mapSlice_spec_adequacy (List.map tourAsciiUpper) (fun bs => List.length_map ..) h_ok

/-- **ELF-symbol operational adequacy of `upperBufTourSpec`.** Composes
    `ElfLib.subroutineOk lib "upper_buf" upperBufTourSpec` with `upperBufSpec_adequacy`. -/
theorem elfLib_upperBuf_adequacy (lib : ElfLib)
    (h_ok : ElfLib.subroutineOk lib "upper_buf" upperBufTourSpec) :
    ∃ img entry,
      ElfImage.parse lib.bytes = .ok img ∧
      findSymbolAddr? img "upper_buf" = some entry ∧
      ∀ (s₀ : State) (buf len : BitVec 64),
        s₀.status = .Running →
        s₀.pc = entry →
        s₀.spAligned = true →
        WellFormedEntry s₀ →
        ElfCodeLoaded img s₀.mem →
        s₀.readReg64 .x0 = buf →
        s₀.readReg64 .x1 = len →
        buf.toNat + len.toNat ≤ 2 ^ 64 →
        (∀ a : BitVec 64, (a - buf).toNat < len.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
        StepReaches Program.pureMem (fun s' =>
          s'.status = .Running ∧
          s'.pc = s₀.readReg64 .x30 ∧
          s'.sp = s₀.sp ∧
          CalleeSavedPreserved s₀ s' ∧
          s'.mem.readBytes buf len.toNat = (s₀.mem.readBytes buf len.toNat).map tourAsciiUpper ∧
          (∀ a : BitVec 64, len.toNat ≤ (a - buf).toNat →
            (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  obtain ⟨img, entry, hparse, hsym, hsub⟩ := h_ok
  exact ⟨img, entry, hparse, hsym, upperBufSpec_adequacy _ _ hsub⟩

/-! ## §2 Example 2: `c_spec` with `SemType` refinements (`memset`) & `rust_spec` (`RustAbi.optionU64`)

### (a) Functional refinement C specification (`c_spec` + `arg`): `memset`

```c
void *memset(void *dst, int c, size_t n);
```

In `memsetSpec`, `arg dst : Uninit n.toNat ⇝ Bytes (List.replicate n.toNat (c.setWidth 8))` owns an
uninitialized writable buffer `memRegion dst n.toNat` on entry and updates it to the byte slice
`dst ↦ₛ List.replicate n.toNat (c.setWidth 8)` on exit, while `returns dst` constrains `X0 = dst`.
-/

c_spec memsetSpec fn% (dst : ptr, c : u32, n : u64) : ptr where
  arg dst : Uninit n.toNat ⇝ Bytes (List.replicate n.toNat (c.setWidth 8))
  returns dst

/-! The elaborated `Spec` record, checked by `rfl`: -/

example (dst : BitVec 64) (c : BitVec 32) (n : BitVec 64) (s0 : State) :
    memsetSpec.pre (dst, c, n) s0 =
      (⌜s0.readReg64 .x0 = dst ∧ (s0.readReg64 .x1).truncate 32 = c ∧ s0.readReg64 .x2 = n⌝ ∗
        memRegion dst n.toNat) := rfl

example (dst : BitVec 64) (c : BitVec 32) (n : BitVec 64) (s0 sf : State) :
    memsetSpec.post (dst, c, n) s0 sf =
      (⌜Bytes.pureWf dst (List.replicate n.toNat (c.setWidth 8)) ∧
          sf.readReg64 .x0 = dst⌝ ∗
        Bytes.interp dst (List.replicate n.toNat (c.setWidth 8))) := rfl

example (dst : BitVec 64) (bs : List (BitVec 8)) :
    Bytes.interp dst bs = (dst ↦ₛ bs) ∧ Bytes.pureWf dst bs = True := ⟨rfl, rfl⟩

/-- **Operational adequacy of `memsetSpec`.** Any code meeting `memsetSpec` terminates safely,
    returns `dst` in `X0`, fills `[dst, dst + n)` with `(uint8_t)c`, and preserves every readable
    byte outside `[dst, dst + n)`. -/
theorem memsetSpec_adequacy (codeLoaded : Memory → Prop) (entry : BitVec 64) :
    subroutine_ok codeLoaded entry memsetSpec →
    ∀ (s₀ : State) (dst : BitVec 64) (c : BitVec 32) (n : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = dst →
      (s₀.readReg64 .x1).truncate 32 = c →
      s₀.readReg64 .x2 = n →
      (∀ a : BitVec 64, (a - dst).toNat < n.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.readReg64 .x0 = dst ∧
        s'.mem.readBytes dst n.toNat = List.replicate n.toNat (c.setWidth 8) ∧
        (∀ a : BitVec 64, n.toNat ≤ (a - dst).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ :=
  fun h_ok => memset_spec_adequacy h_ok

/-- **ELF-symbol operational adequacy of `memsetSpec`.** -/
theorem elfLib_memset_adequacy (lib : ElfLib)
    (h_ok : ElfLib.subroutineOk lib "memset" memsetSpec) :
    ∃ img entry,
      ElfImage.parse lib.bytes = .ok img ∧
      findSymbolAddr? img "memset" = some entry ∧
      ∀ (s₀ : State) (dst : BitVec 64) (c : BitVec 32) (n : BitVec 64),
        s₀.status = .Running →
        s₀.pc = entry →
        s₀.spAligned = true →
        WellFormedEntry s₀ →
        ElfCodeLoaded img s₀.mem →
        s₀.readReg64 .x0 = dst →
        (s₀.readReg64 .x1).truncate 32 = c →
        s₀.readReg64 .x2 = n →
        (∀ a : BitVec 64, (a - dst).toNat < n.toNat → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
        StepReaches Program.pureMem (fun s' =>
          s'.status = .Running ∧
          s'.pc = s₀.readReg64 .x30 ∧
          s'.sp = s₀.sp ∧
          CalleeSavedPreserved s₀ s' ∧
          s'.readReg64 .x0 = dst ∧
          s'.mem.readBytes dst n.toNat = List.replicate n.toNat (c.setWidth 8) ∧
          (∀ a : BitVec 64, n.toNat ≤ (a - dst).toNat →
            (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ := by
  obtain ⟨img, entry, hparse, hsym, hsub⟩ := h_ok
  exact ⟨img, entry, hparse, hsym, memsetSpec_adequacy _ _ hsub⟩

/-! ### (b) Typed Rust ABI specification (`rust_spec` with `RustAbi.optionU64`)

```rust
pub fn read_nonzero(slot: &u64) -> Option<u64> {
    let v = *slot;
    if v == 0 { None } else { Some(v) }
}
```

Under `aarch64-unknown-linux-musl`, `Option<u64>` returns as an LLVM `ScalarPair` `{ i64, i64 }`
in `(X0, X1)`: `None` encodes as `X0 = 0`, while `Some(v)` encodes as `X0 = 1 ∧ X1 = v`.
-/

rust_spec optionLookupSpec fn% (ptr : ptr) : RustAbi.optionU64 ∀ (v : u64) where
  requires ptr ↦₆₄ v
  ensures ptr ↦₆₄ v
  returns (if v = 0#64 then none else some v)

example (ptr v : BitVec 64) (s0 : State) :
    optionLookupSpec.pre (ptr, v) s0 = (⌜s0.readReg64 .x0 = ptr⌝ ∗ (ptr ↦₆₄ v)) := rfl

example (ptr v : BitVec 64) (s0 sf : State) :
    optionLookupSpec.post (ptr, v) s0 sf =
      (⌜RustAbi.optionU64.holds sf (if v = 0#64 then none else some v)⌝ ∗ (ptr ↦₆₄ v)) := rfl

/-- **Operational adequacy of `optionLookupSpec`.** Projects `RustAbi.optionU64` directly down to
    register equations on `s'.readReg64 .x0` and `s'.readReg64 .x1`. -/
theorem optionLookupSpec_adequacy (codeLoaded : Memory → Prop) (entry : BitVec 64) :
    subroutine_ok codeLoaded entry optionLookupSpec →
    ∀ (s₀ : State) (ptr : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = ptr →
      (∀ a : BitVec 64, (a - ptr).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        (if s₀.mem.read64 ptr = 0#64
          then s'.readReg64 .x0 = 0#64
          else s'.readReg64 .x0 = 1#64 ∧ s'.readReg64 .x1 = s₀.mem.read64 ptr) ∧
        s'.mem.read64 ptr = s₀.mem.read64 ptr ∧
        (∀ a : BitVec 64, 8 ≤ (a - ptr).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ :=
  fun h_ok => optionLookup_spec_adequacy h_ok

/-! ## §3 Why "no fault, panic, exit, or OOM before return" holds under demonic `StepReaches`

Because Linux syscalls (`mmap`, `mremap`, `getrandom`, `clock_gettime`, `sched_getaffinity`) are
modeled relationally in [`Arm64/Trusted/Syscalls/`](../../Trusted/Syscalls/README.md), an
existential `∃ s', Steps Program.pureMem s₀ s' ∧ ...` would only check a single branch. Instead,
`subroutine_ok` uses **inductive demonic reachability** `StepReaches prog done s₀`
([`Arm64/Trusted/ISA/Semantics.lean`](../../Trusted/ISA/Semantics.lean)):

1. **Every branch terminates safely (`stepReaches_no_fault_before_done`).** Along every reachable
   state `t` from `s₀`, either `t.status = .Running` with an enabled next `Step`, or `t` has
   already passed through a `done` state `sf` on its branch. No branch can fault, halt, panic,
   exit, OOM, or diverge before reaching `done`.
2. **Non-`Running` states are terminal (`step_status_running`).** Every constructor of `Step`
   requires `s.status = .Running`, so `.Exception`, `.Halted`, `.Panicked`, `.Exited`, and
   `.OutOfMemory` take no further steps.
3. **Non-`SVC #0` steps remain deterministic (`step_deterministic_non_svc`).** Every ordinary
   AArch64 instruction, extern hook, and unmapped fetch still has at most one successor.
-/

/-- **Read this statement (`stepReaches_no_fault_before_done`).** Under demonic `StepReaches`,
    every reachable state `t` either is still `.Running` (with a next step) or has already reached
    `done` on its branch. -/
theorem stepReaches_no_fault_before_done (prog : Program) (done : State → Prop) (s₀ : State) :
    StepReaches prog done s₀ →
    ∀ t : State, Steps prog s₀ t →
      (t.status = .Running ∧ ∃ t', Step prog t t') ∨
      ∃ sf : State, Steps prog s₀ sf ∧ done sf ∧ Steps prog sf t :=
  stepReaches_no_fault_before_done_proof

/-- Any demonic `StepReaches` derivation witnesses at least one finite `Steps` trace to `done`. -/
theorem stepReaches_exists (prog : Program) (done : State → Prop) (s₀ : State) :
    StepReaches prog done s₀ → ∃ sf : State, Steps prog s₀ sf ∧ done sf :=
  stepReaches_exists_proof

/-- Non-`SVC #0` small-step determinism: from any state `s` not executing `SVC #0`, at most one
    next state is reachable in one step under `Arm64.Step`. -/
theorem step_deterministic_non_svc (prog : Program) (s s₁ s₂ : State) :
    prog.fetchMem s.mem s.pc ≠ some (.system false 0#16) →
    Step prog s s₁ → Step prog s s₂ → s₁ = s₂ :=
  step_deterministic_non_svc_proof

/-- Only `.Running` states can take a `Step`. -/
theorem step_status_running (prog : Program) (s s' : State) :
    Step prog s s' → s.status = .Running :=
  step_status_running_proof

/-- Edge case: if the caller sets `X30 = s₀.pc`, then `SubroutineStop s₀ s₀` already holds in zero
    steps. -/
theorem stepsUntil_subroutineStop_eq_self_of_lr_eq_pc (s₀ : State)
    (h_run : s₀.status = .Running) (h_lr : s₀.readReg64 .x30 = s₀.pc) :
    StepsUntil Program.pureMem (SubroutineStop s₀) s₀ s₀ :=
  stepsUntil_subroutineStop_eq_self_of_lr_eq_pc_proof h_run h_lr

/-- **First-return pinning via a sentinel `X30`.** Whenever `X30` points to a non-executable
    sentinel (`Program.pureMem.fetchMem u.mem u.pc = none`), the outcome state `sf` returned by
    `subroutine_ok` is uniquely the **first** `SubroutineStop` state (`StepsUntil`). -/
theorem subroutine_ok_stepsUntil_of_sentinel_lr {α : Type} {codeLoaded : Memory → Prop}
    {entry : BitVec 64} {spec : Spec α} (h_ok : subroutine_ok codeLoaded entry spec)
    (x : α) (R : SepProp) (s₀ : State)
    (h_aapcs : AapcsEntry s₀ entry) (h_wf : WellFormedEntry s₀) (h_code : codeLoaded s₀.mem)
    (h_pre : s₀.mem ⊨ spec.pre x s₀ ∗ R)
    (h_sent : ∀ u : State, Steps Program.pureMem s₀ u →
      u.pc = s₀.readReg64 .x30 → Program.pureMem.fetchMem u.mem u.pc = none) :
    ∃ sf : State,
      StepsUntil Program.pureMem (SubroutineStop s₀) s₀ sf ∧
      SubroutineOutcome spec x R s₀ sf :=
  subroutine_ok_stepsUntil_of_sentinel_lr_proof h_ok x R s₀ h_aapcs h_wf h_code h_pre h_sent

/-- **First-return pinning via any unaligned `X30`.** Because AArch64 instructions are 4-byte
    aligned, any `X30` with `X30 % 4 ≠ 0` is automatically a non-executable sentinel. -/
theorem subroutine_ok_stepsUntil_of_unaligned_lr {α : Type} {codeLoaded : Memory → Prop}
    {entry : BitVec 64} {spec : Spec α} (h_ok : subroutine_ok codeLoaded entry spec)
    (x : α) (R : SepProp) (s₀ : State)
    (h_aapcs : AapcsEntry s₀ entry) (h_wf : WellFormedEntry s₀) (h_code : codeLoaded s₀.mem)
    (h_pre : s₀.mem ⊨ spec.pre x s₀ ∗ R)
    (h_unalign : (s₀.readReg64 .x30).toNat % 4 ≠ 0) :
    ∃ sf : State,
      StepsUntil Program.pureMem (SubroutineStop s₀) s₀ sf ∧
      SubroutineOutcome spec x R s₀ sf :=
  subroutine_ok_stepsUntil_of_sentinel_lr_proof h_ok x R s₀ h_aapcs h_wf h_code h_pre
    (unaligned_lr_is_sentinel h_unalign)

/-! ## §4 What the frame property rules out, `stack N` footprints, and `WellFormedEntry`

Because `subroutine_ok` quantifies over *every* caller frame `R : SepProp`, instantiating `R` with
`frameOf fp s₀.mem` (every readable non-`MADV_FREE` byte outside footprint `fp`) proves:

* A spec with **no `stack N` clause** (like `memSwapSpec`, `upperBufTourSpec`, `memsetSpec`, and
  `optionLookupSpec`) puts *all* bytes below `SP` inside the frame `R`, so the callee cannot clobber
  any caller stack slot.
* A spec **with `stack N`** adds `[s₀.sp - N, s₀.sp)` to the footprint, allowing callee stack
  spills inside that `N`-byte window while still protecting the caller's frame above `SP` and every
  readable byte outside `dst ∪ [SP - N, SP)`.
* **No `ProofLib` dependency**: every adequacy theorem in this file is derived directly from the
  trusted definitions in `Arm64.Trusted` and `Specs.Dsl`.
-/

c_spec stackStoreSpec fn% (dst : ptr, val : u64) where
  requires memRegion dst 8
  ensures dst ↦₆₄ val
  stack 64

example (dst val : BitVec 64) (s0 : State) :
    stackStoreSpec.pre (dst, val) s0 =
      (⌜s0.readReg64 .x0 = dst ∧ s0.readReg64 .x1 = val⌝ ∗
        (memRegion dst 8 ∗ stackFrame s0 64)) := rfl

example (dst val : BitVec 64) (s0 sf : State) :
    stackStoreSpec.post (dst, val) s0 sf =
      ((dst ↦₆₄ val) ∗ stackFrame sf 64) := rfl

/-- **Operational adequacy with `stack 64`.** Allows stack usage in `[s₀.sp - 64, s₀.sp)` while
    preserving every readable byte outside `[dst, dst + 8) ∪ [s₀.sp - 64, s₀.sp)`. -/
theorem stackStoreSpec_adequacy (codeLoaded : Memory → Prop) (entry : BitVec 64) :
    subroutine_ok codeLoaded entry stackStoreSpec →
    ∀ (s₀ : State) (dst val : BitVec 64),
      s₀.status = .Running →
      s₀.pc = entry →
      s₀.spAligned = true →
      WellFormedEntry s₀ →
      codeLoaded s₀.mem →
      s₀.readReg64 .x0 = dst →
      s₀.readReg64 .x1 = val →
      (∀ a : BitVec 64, (a - dst).toNat < 8 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - (s₀.sp - 64#64)).toNat < 64 → s₀.mem.perm a = some Perm.rw ∧ s₀.mem.isLazyFree a = false) →
      (∀ a : BitVec 64, (a - dst).toNat < 8 → 64 ≤ (a - (s₀.sp - 64#64)).toNat) →
      StepReaches Program.pureMem (fun s' =>
        s'.status = .Running ∧
        s'.pc = s₀.readReg64 .x30 ∧
        s'.sp = s₀.sp ∧
        CalleeSavedPreserved s₀ s' ∧
        s'.mem.read64 dst = val ∧
        (∀ a : BitVec 64, 8 ≤ (a - dst).toNat → 64 ≤ (a - (s₀.sp - 64#64)).toNat →
          (s₀.mem.perm a).r = true → s₀.mem.isLazyFree a = false → s'.mem.read8 a = s₀.mem.read8 a)) s₀ :=
  fun h_ok => stackStore_spec_adequacy h_ok

/-- **`WellFormedEntry` is non-vacuous.** There exists a running, 16-byte-SP-aligned machine state
    satisfying `UserVaMapped s₀.mem ∧ SigStateInv s₀`. -/
theorem wellFormedEntry_satisfiable :
    ∃ s₀ : State, WellFormedEntry s₀ ∧ s₀.status = .Running ∧ s₀.spAligned = true :=
  wellFormedEntry_satisfiable_proof

/-! ## §5 Concrete soundness check: buggy machine code fails `subroutine_ok`

To confirm that `subroutine_ok` is non-vacuous and actually enforces the postcondition on concrete
machine code, consider a bare `RET` (`0xd65f03c0`) loaded at `0x1000#64` (`RetAt1000`) tested
against a `c_spec` claiming `returns 0#64`. Calling it with `X0 = 1` returns `X0 = 1 ≠ 0`, so
`subroutine_ok RetAt1000 0x1000#64 returnsZeroSpec` is **provably false**.
-/

c_spec returnsZeroSpec fn% () : u64 where
  returns 0#64

/-- **Negative soundness witness:** a bare `RET` instruction cannot satisfy a `c_spec` claiming
    `returns 0#64`. -/
theorem badRet_not_subroutine_ok :
    ¬ subroutine_ok RetAt1000 0x1000#64 returnsZeroSpec :=
  badRet_not_subroutine_ok_proof returnsZeroSpec
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-! ## §6 Unfolding `ElfLib.subroutineOk` at a named ELF symbol

Top-level library contracts are stated against raw SHA-256-pinned static ELF bytes via
`ElfLib.subroutineOk lib fnName spec`. Unpacking it directly yields:
1. `ElfImage.parse lib.bytes = .ok img` and `findSymbolAddr? img fnName = some entry`;
2. termination in some state `sf` (`Steps Program.pureMem s₀ sf`);
3. pre-outcome safety (`∀ t, Steps Program.pureMem s₀ t → t.status = .Running ∨ Steps Program.pureMem sf t`); and
4. the explicit four-way outcome disjunction (`Returned`, `.Panicked`, `.Exited`, `.OutOfMemory`),
   where unspecified outcome clauses default to `⌜False⌝`.
-/

theorem elfLib_subroutineOk_unfold {α : Type} (lib : ElfLib) (fnName : String) (spec : Spec α) :
    ElfLib.subroutineOk lib fnName spec →
    ∃ img entry,
      ElfImage.parse lib.bytes = .ok img ∧
      findSymbolAddr? img fnName = some entry ∧
      ∀ (x : α) (R : SepProp) (s₀ : State),
        s₀.pc = entry →
        s₀.status = .Running →
        s₀.spAligned = true →
        WellFormedEntry s₀ →
        ElfCodeLoaded img s₀.mem →
        (s₀.mem ⊨ spec.pre x s₀ ∗ R) →
        StepReaches Program.pureMem (fun sf =>
          (sf.status = .Running ∧
            sf.pc = s₀.readReg64 .x30 ∧
            sf.sp = s₀.sp ∧
            CalleeSavedPreserved s₀ sf ∧
            (sf.mem ⊨ spec.post x s₀ sf ∗ R)) ∨
          (sf.status = .Panicked ∧ (sf.mem ⊨ spec.onPanic x s₀ sf ∗ R)) ∨
          (∃ code, sf.status = .Exited code ∧ (sf.mem ⊨ spec.onExit x code s₀ sf ∗ R)) ∨
          (sf.status = .OutOfMemory ∧ (sf.mem ⊨ spec.onOom x s₀ sf ∗ R))) s₀ :=
  elfLib_subroutineOk_unfold_proof lib fnName spec

/-! ## §7 Kernel Axiom Audit

Every theorem in this tour depends strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`). -/

/--
info: 'Arm64.Testing.SpecAdequacyTour.memSwapSpec_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memSwapSpec_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.upperBufSpec_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms upperBufSpec_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.elfLib_upperBuf_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elfLib_upperBuf_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.memsetSpec_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memsetSpec_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.elfLib_memset_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elfLib_memset_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.optionLookupSpec_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms optionLookupSpec_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.stackStoreSpec_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stackStoreSpec_adequacy

/--
info: 'Arm64.Testing.SpecAdequacyTour.subroutine_ok_stepsUntil_of_sentinel_lr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subroutine_ok_stepsUntil_of_sentinel_lr

/--
info: 'Arm64.Testing.SpecAdequacyTour.subroutine_ok_stepsUntil_of_unaligned_lr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subroutine_ok_stepsUntil_of_unaligned_lr

/--
info: 'Arm64.Testing.SpecAdequacyTour.badRet_not_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms badRet_not_subroutine_ok

/--
info: 'Arm64.Testing.SpecAdequacyTour.elfLib_subroutineOk_unfold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elfLib_subroutineOk_unfold

end Arm64.Testing.SpecAdequacyTour
