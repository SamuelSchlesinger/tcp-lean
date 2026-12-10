/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.Stepper
import ProofLib.SymExec.InvFrame
import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.Pure.Bytes

/-!
# LLVM `libc++` `std::string` Constructors & C-String Assign Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor`)

Verifies 6 LLVM `22.1.8` `libc++` `string.cpp` constructor and C-string assignment atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms` compiled under `-fno-exceptions`:

1. **`__init_copy_ctor_external(const char*, size_t)`** (`std_1_basic_string_init_copy_ctor_externalAtom`,
   31 insns): initializes `ptsToUninit rb.x0 24` from NUL-terminated `bs ++ [0#8]` in SSO (`≤ 22`)
   or Long (`> 22`, allocating `alignAllocSize bs.length` via `_Znwm`) mode, tail-calling `memmove`.
2. **`basic_string(const basic_string&)`** (`string_std_1_basic_string_basic_string_s46Atom`, 10 insns,
   C2 & C1) and **`basic_string(const basic_string&, const allocator&)`**
   (`string_std_1_basic_string_basic_string_s48Atom`, 10 insns, C2 & C1): inline 24-byte `ldr x8` +
   `ldr q0` copy in SSO mode, tail-calling `__init_copy_ctor_external` in Long mode; proves both
   1-hop contracts and direct `_Znwm` + `memmove` compositions for `LibcxxStringCopyRoAt` and `LibcxxStringAt`.
3. **`__init(const char*, size_t)`** (`string_std_1_basic_string_init_s3Atom`, 35 insns): initializes
   `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)` in SSO or Long mode via `_Znwm` + `memmove` + NUL.
4. **`assign(const char*)`** (`string_std_1_basic_string_assign_s49Atom`, 1 insn) and
   **`__assign_external(const char*)`** (`std_1_basic_string_assign_externalAtom`, 13 insns):
   tail-call trampoline to `strlen(x1)` + tail-call `__assign_external(const char*, size_t)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Allocation Cost Helpers, 24-Byte Read-Only View, & Internal Lemmas -/

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocPhysCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocSlotsCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`, covering the
    SSO slack bytes read by Clang's inline 24-byte `ldr q0` + `ldr x8` copy constructor. -/
@[expose] def LibcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepNoStop_libcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringCopyRoAt strPtr dq bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

instance sepPersistent_libcxxStringCopyRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringCopyRoAt strPtr .discarded bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem reaches_ptsTo_va {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {P R : SepProp} {Q : BitVec 64 → SepProp}
    (heq : P = (ptsTo ptr dq bs ∗ R)) (hne : bs ≠ [])
    (h : ptr.toNat + bs.length ≤ USER_VA_LIMIT → Reaches onExit pc P Q) :
    Reaches onExit pc P Q := by
  rw [heq]; exact Reaches_ptsTo_va_bound hne (fun hva => heq ▸ h hva)

private theorem reaches_uninit_va {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {len : Nat} {P R : SepProp} {Q : BitVec 64 → SepProp}
    (heq : P = (ptsToUninit ptr len ∗ R)) (hpos : 0 < len)
    (h : ptr.toNat + len ≤ USER_VA_LIMIT → Reaches onExit pc P Q) :
    Reaches onExit pc P Q := by
  rw [heq]; exact Reaches_ptsToUninit_va_bound hpos (fun hva => heq ▸ h hva)

private theorem reaches_uninit_mat {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {len : Nat} {P R : SepProp} {Q : BitVec 64 → SepProp}
    (heq : P = (ptsToUninit ptr len ∗ R))
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo ptr .full bs ∗ R) Q) :
    Reaches onExit pc P Q := by
  rw [heq]; exact Reaches.materialize_uninit ptr len h

private theorem alignAllocSize_bv_eq {n : BitVec 64}
    (hhi : 22 < n.toNat) (hmax : Pure.alignAllocSize n.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let x8 := (n &&& 0xfffffffffffffff8#64) + 8#64
    (if (x8 == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else x8) =
      BitVec.ofNat 64 (Pure.alignAllocSize n.toNat) := by
  have hge := Pure.alignAllocSize_ge n.toNat
  have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hn_lt : n.toNat + 9 < 2 ^ 64 := by omega
  have hmask : (n &&& 0xfffffffffffffff8#64).toNat = (n.toNat / 8) * 8 := by bv_solve
  have hx8_nat : ((n &&& 0xfffffffffffffff8#64) + 8#64).toNat =
      Pure.alignUp8 (n.toNat + 1) := by
    rw [BitVec.toNat_add, hmask]; unfold Pure.alignUp8
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8]; omega
  have hx8_eq : ((n &&& 0xfffffffffffffff8#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignUp8 (n.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq; rw [hx8_nat, BitVec.toNat_ofNat]; unfold Pure.alignUp8; omega
  dsimp only; rw [hx8_eq]; unfold Pure.alignAllocSize
  by_cases h24 : Pure.alignUp8 (n.toNat + 1) = 24
  · rw [h24]; decide
  · have hne : (BitVec.ofNat 64 (Pure.alignUp8 (n.toNat + 1)) == 24#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      have hlt : Pure.alignUp8 (n.toNat + 1) < 2 ^ 64 := by unfold Pure.alignUp8; omega
      rw [Nat.mod_eq_of_lt hlt] at ht; exact h24 ht
    simp [hne, h24]

private theorem sso_lsl1_byte {n : BitVec 64} (_hle : n.toNat ≤ 22) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 n) <<< 1))) =
      BitVec.ofNat 8 (n.toNat * 2) := by
  bv_solve

private def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem sso_bytes24_split {p : BitVec 64} {dq : Dfrac}
    {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (p + 1#64) dq bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) =
    (ptsToU128 p dq (Arm64.word128OfBytesLE (ssoBytes24 bs slack) 0) ∗
     ptsToU64 (p + 16#64) dq (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) := by
  have hall_len : (ssoBytes24 bs slack).length = 24 := by
    simp only [ssoBytes24, List.length_append, List.length_cons, List.length_nil]; omega
  have h128 : Arm64.leBytes128 (Arm64.word128OfBytesLE (ssoBytes24 bs slack) 0) =
      (ssoBytes24 bs slack).take 16 := by
    simpa using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ssoBytes24 bs slack) (off := 0) (by omega)
  have h64 : Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) =
      (ssoBytes24 bs slack).drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoBytes24 bs slack) (off := 16) (by omega)
    have htake : ((ssoBytes24 bs slack).drop 16).take 8 = (ssoBytes24 bs slack).drop 16 :=
      List.take_of_length_le (by simp [hall_len])
    simpa [htake] using h
  have hrhs : (ptsToU128 p dq (Arm64.word128OfBytesLE (ssoBytes24 bs slack) 0) ∗
      ptsToU64 (p + 16#64) dq (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) =
      ptsTo p dq (ssoBytes24 bs slack) := by
    unfold ptsToU128 ptsToU64; rw [h128, h64]
    have hlen16 : ((ssoBytes24 bs slack).take 16).length = 16 := by simp [hall_len]
    have hcat := (ptsTo_append (addr := p) (dq := dq) (bs1 := (ssoBytes24 bs slack).take 16)
      (bs2 := (ssoBytes24 bs slack).drop 16) (by simp [hall_len])).symm
    rw [hlen16, List.take_append_drop] at hcat; exact hcat
  rw [hrhs]
  have h1 : ptsTo p dq ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) =
      (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (p + 1#64) dq bs) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  have h2 : ptsTo p dq (([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ [0#8]) =
      (ptsTo p dq ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ∗
       ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8) := by
    rw [ptsTo_append (by simp; omega)]; simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show 1 + bs.length = bs.length + 1 by omega]; rfl
  have h3 : ptsTo p dq (ssoBytes24 bs slack) =
      (ptsTo p dq (([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ [0#8]) ∗
       ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) := by
    dsimp only [ssoBytes24]; rw [ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show 1 + bs.length + 1 = bs.length + 2 by omega]
  rw [h3, h2, h1]; sep_perm

private theorem uninit24_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)

private theorem uninit24_split_sso (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have h1 : ptsToUninit p 24 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 23) :=
    ptsToUninit_add (addr := p) (m := 1) (n := 23) (by decide)
  have h2 : ptsToUninit (p + 1#64) 23 =
      (ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + 1#64 + BitVec.ofNat 64 (n + 1)) (22 - n)) := by
    have h := ptsToUninit_add (addr := p + 1#64) (m := n + 1) (n := 22 - n) (by omega)
    rw [show n + 1 + (22 - n) = 23 by omega] at h; exact h
  rw [h1, h2, bv64_add_ofNat_add, show 1 + (n + 1) = n + 2 by omega]

private theorem uninit24_split_sso_init (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) n ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  rw [uninit24_split_sso p hn]
  have h := ptsToUninit_add (addr := p + 1#64) (m := n) (n := 1) (by omega)
  rw [h, bv64_add_ofNat_add, show 1 + n = n + 1 by omega]; sep_perm

private theorem ptsTo_append_u64 (p w0 w1 : BitVec 64) :
    ptsTo p .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) =
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) := by
  rw [ptsTo_append (by simp)]; simp only [length_leBytes64]; rfl

private theorem uninit_cap_split_copy (p : BitVec 64) {len cap : Nat}
    (hlt : len < cap) (hcap64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p (len + 1) ∗ ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h := ptsToUninit_add (addr := p) (m := len + 1) (n := cap - (len + 1)) (by omega)
  rw [show len + 1 + (cap - (len + 1)) = cap by omega] at h; exact h

private theorem uninit_cap_split_init (p : BitVec 64) {len cap : Nat}
    (hlt : len < cap) (hcap64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  rw [uninit_cap_split_copy p hlt hcap64]
  have h := ptsToUninit_add (addr := p) (m := len) (n := 1) (by omega)
  rw [h]; sep_perm

private theorem libcxxStringCopyRoAt_unfold (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    LibcxxStringCopyRoAt strPtr dq bs =
      ((∃ₛ slack : List (BitVec 8),
        ⌜slack.length = 22 - bs.length⌝ ∗ LibcxxStringSsoRoAt strPtr dq bs ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongRoAt strPtr dq bs cap dataPtr)) := rfl

private theorem libcxxStringAt_unfold (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt block strPtr bs =
      (LibcxxStringSsoAt strPtr bs ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block strPtr bs cap dataPtr)) := rfl

/-! ## 2. `basic_string<char>::__init_copy_ctor_external(const char*, size_t)` -/

/-- Exact-mode AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`): yields `LibcxxStringSsoAt` when `bs.length ≤ 22` and
    `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr` when `22 < bs.length`. -/
@[expose] def libcxxStringInitCopyCtorExternalExactSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalExactSpec

/-- Unified AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`), returning `LibcxxStringAt block rb.x0 bs`. -/
@[expose] def libcxxStringInitCopyCtorExternalSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalSpec

/-- Long-mode AAPCS64 specialization of `__init_copy_ctor_external(const char*, size_t)`
    (`22 < bs.length`), returning `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr`. -/
@[expose] def libcxxStringInitCopyCtorExternalLongSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜Pure.SSO_MAX_LEN < bs.length ∧ bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (∃ₛ dataPtr : BitVec 64,
      LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
         (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))

#derive_abi_frames libcxxStringInitCopyCtorExternalLongSpec

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) satisfies the exact-mode contract. -/
theorem libcxx_string_init_copy_ctor_external_exact_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringInitCopyCtorExternalExactSpec]
  sym_open_inv as ⟨hlen, hmax, hphys, hslots⟩
  have hge := Pure.alignAllocSize_ge bs.length
  have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hlen_small : rb.x2.toNat + 9 < 2 ^ 64 := by omega
  refine reaches_uninit_va (ptr := rb.x0) (len := 24) (by sep_perm) (by omega) fun hx0_va => ?_
  refine reaches_ptsTo_va (ptr := rb.x1) (dq := dq) (bs := bs ++ [0#8]) (by sep_perm) (by simp) fun hx1_va => ?_
  simp only [List.length_append, List.length_cons, List.length_nil] at hx1_va
  have hx0_64 : rb.x0.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hx0_va
  have hx1_64 : rb.x1.toNat + (bs.length + 1) ≤ 2 ^ 64 := user_va_le_2_64 hx1_va
  sym_stack_alloc 48
  sym_steps to 0x14
  sym_branch hbr_ovf
  · exfalso; bv_solve
  · sym_steps to 0x20
    sym_branch hbr_hi
    · -- Long path: 22 < bs.length
      have hhi : 22 < bs.length := by bv_solve
      have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hhi
      have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
      have hcost_p : libcxxStringInitPhysCost bs.length =
          Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) := by
        unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_right (by omega)]
      have hcost_s : libcxxStringInitSlotsCost bs.length =
          Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) := by
        unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_right (by omega)]
      have hcap_bv := alignAllocSize_bv_eq (n := rb.x2) (by omega) (by rw [← hlen]; exact hmax)
      rw [← hlen] at hcap_bv
      have hreq_eq : max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1 =
          Pure.alignAllocSize bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      sym_steps to 0x50
      rw [hcap_bv]
      have hnew1 : max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1 ≤
          Mallocng.Pure.MAX_MALLOC_REQ := by rw [hreq_eq]; exact hmax
      have hnew2 : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1) ≤
          physAvail := by rw [hreq_eq, ← hcost_p]; exact hphys
      have hnew3 : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1) ≤
          slotsAvail := by rw [hreq_eq, ← hcost_s]; exact hslots
      sym_call hnew
      generalize rb_ret.x0 = dataPtr
      rw [hreq_eq] at *
      sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
      sep_rw [uninit24_split_16_8 rb.x0]
      sep_rw [uninit_cap_split_copy dataPtr (len := bs.length) (cap := Pure.alignAllocSize bs.length)
        (by omega) (by omega)]
      sym_steps to 0x74
      sym_stack_free
      refine reaches_uninit_mat (ptr := dataPtr) (len := bs.length + 1) (by sep_perm) fun dstBs hdstLen => ?_
      have hx2_plus1 : (rb.x2 + 1#64).toNat = bs.length + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← hlen]; omega
      have hdst_eq : dstBs.length = (rb.x2 + 1#64).toNat := by omega
      have hsrc_eq : (bs ++ [0#8]).length = (rb.x2 + 1#64).toNat := by simp [hx2_plus1]
      have hdst_64 : dataPtr.toNat + (rb.x2 + 1#64).toNat ≤ 2 ^ 64 := by omega
      have hsrc_64 : rb.x1.toNat + (rb.x2 + 1#64).toNat ≤ 2 ^ 64 := by omega
      sym_call (hmemmove dstBs)
      have hnot_sso : ¬ (bs.length ≤ Pure.SSO_MAX_LEN) := by unfold Pure.SSO_MAX_LEN; omega
      rw [ite_eq_right hnot_sso, hcost_p, hcost_s]
      have hw1 : rb.x2 = BitVec.ofNat 64 bs.length := by
        apply BitVec.eq_of_toNat_eq; rw [← hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hw1]
      sep_rw [ptsTo_append_u64 rb.x0 (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64)
        (BitVec.ofNat 64 bs.length)]
      have hlong : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
          ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (rb.x0 + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
            (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
          block dataPtr (Pure.alignAllocSize bs.length)) ⊢
          ∃ₛ p : BitVec 64,
            LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) p :=
        Entails.trans (libcxxStringLongAt_of_alloc hcap_even (by omega) (by omega) hptr_ne hptr_va)
          (sepExists_intro (fun p => LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) p) dataPtr)
      sep_apply hlong
      sep_perm
    · -- SSO path: bs.length ≤ 22
      have hsso : bs.length ≤ 22 := by bv_solve
      have hcost_p : libcxxStringInitPhysCost bs.length = 0 := by
        unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hsso]
      have hcost_s : libcxxStringInitSlotsCost bs.length = 0 := by
        unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hsso]
      sep_rw [uninit24_split_sso rb.x0 hsso]
      sym_steps to 0x74
      sym_stack_free
      refine reaches_uninit_mat (ptr := rb.x0 + 1#64) (len := bs.length + 1) (by sep_perm) fun dstBs hdstLen => ?_
      have hx2_plus1 : (rb.x2 + 1#64).toNat = bs.length + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← hlen]; omega
      have hx0p1 : (rb.x0 + 1#64).toNat + (rb.x2 + 1#64).toNat ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hx2_plus1 ⊢; omega
      have hdst_eq : dstBs.length = (rb.x2 + 1#64).toNat := by omega
      have hsrc_eq : (bs ++ [0#8]).length = (rb.x2 + 1#64).toNat := by simp [hx2_plus1]
      have hsrc_64 : rb.x1.toNat + (rb.x2 + 1#64).toNat ≤ 2 ^ 64 := by omega
      sym_call (hmemmove dstBs)
      have hsso' : bs.length ≤ Pure.SSO_MAX_LEN := hsso
      rw [ite_eq_left hsso', hcost_p, hcost_s, Nat.sub_zero, Nat.sub_zero]
      have htag : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2) <<< 1))) =
          BitVec.ofNat 8 (bs.length * 2) := by
        rw [hlen]; exact sso_lsl1_byte (by omega)
      rw [htag]
      have hsplit : ptsTo (rb.x0 + 1#64) .full (bs ++ [0#8]) =
          (ptsTo (rb.x0 + 1#64) .full bs ∗
           ptsToU8 (rb.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) := by
        rw [ptsTo_append (by simp; omega), bv64_add_ofNat_add, show 1 + bs.length = bs.length + 1 by omega]; rfl
      have hssoPack : (ptsTo rb.x0 .full [BitVec.ofNat 8 (bs.length * 2)] ∗
          ptsTo (rb.x0 + 1#64) .full (bs ++ [0#8]) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
          LibcxxStringSsoAt rb.x0 bs := by
        rw [hsplit]; unfold LibcxxStringSsoAt ptsToU8; exact pure_sepConj_intro_left hsso (by sep_perm)
      sep_apply hssoPack
      sep_perm

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) unified `LibcxxStringAt` contract. -/
theorem libcxx_string_init_copy_ctor_external_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) := by
  refine AbiCallOk.conseq
    (spec := libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb _ => ?_)
    (libcxx_string_init_copy_ctor_external_exact_atom_ok heap block dq bs physAvail slotsAvail
      newStack hcode hvenNew hvenMemmove hnew hmemmove)
  dsimp only [libcxxStringInitCopyCtorExternalExactSpec, libcxxStringInitCopyCtorExternalSpec]
  by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
  · rw [ite_eq_left hle]; sep_apply (libcxxStringAt_of_sso block rb.x0 bs); sep_perm
  · rw [ite_eq_right hle]
    have hlong : (∃ₛ dataPtr : BitVec 64,
        LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ⊢
        LibcxxStringAt block rb.x0 bs :=
      sepExists_elim (fun dataPtr =>
        libcxxStringAt_of_long block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr)
    sep_apply hlong; sep_perm

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"]
theorem libcxx_string_init_copy_ctor_external_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_copy_ctor_external_atom_ok heap block dq bs physAvail slotsAvail
    newStack hcode hvenNew hvenMemmove hnew hmemmove

/-- Long-mode specialization of `std_1_basic_string_init_copy_ctor_externalAtom` (`22 < bs.length`). -/
theorem libcxx_string_init_copy_ctor_external_long_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalLongSpec heap block dq bs physAvail slotsAvail newStack) := by
  by_cases hgt : Pure.SSO_MAX_LEN < bs.length
  · have hnot : ¬ (bs.length ≤ Pure.SSO_MAX_LEN) := by omega
    have hp : libcxxStringInitPhysCost bs.length =
        Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) := by
      unfold libcxxStringInitPhysCost; rw [ite_eq_right hnot]
    have hs : libcxxStringInitSlotsCost bs.length =
        Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) := by
      unfold libcxxStringInitSlotsCost; rw [ite_eq_right hnot]
    refine AbiCallOk.conseq
      (spec := libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack)
      (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_)
      (libcxx_string_init_copy_ctor_external_exact_atom_ok heap block dq bs physAvail slotsAvail
        newStack hcode hvenNew hvenMemmove hnew hmemmove)
    · dsimp only [libcxxStringInitCopyCtorExternalLongSpec, libcxxStringInitCopyCtorExternalExactSpec]
      rw [hp, hs]; refine pure_sepConj_elim_left (fun ⟨_, hlen, hmax, hphys, hslots⟩ => ?_)
      exact pure_sepConj_intro_left ⟨hlen, hmax, hphys, hslots⟩ (by sep_perm)
    · dsimp only [libcxxStringInitCopyCtorExternalLongSpec, libcxxStringInitCopyCtorExternalExactSpec]
      rw [ite_eq_right hnot, hp, hs]; exact Entails.refl _
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [libcxxStringInitCopyCtorExternalLongSpec]
    sym_open_inv as ⟨hgt', _⟩; exact absurd hgt' hgt

/-! ## 3. Copy Constructors `basic_string(const basic_string&)` & `basic_string(const basic_string&, const allocator&)` -/

/-- Fractional / read-only AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringCopyRoAt`. -/
@[expose] def libcxxStringCopyCtorRoSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) :
    AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorRoSpec

/-- Owning AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringAt`. -/
@[expose] def libcxxStringCopyCtorSpec
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) : AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorSpec

private theorem sso_pack_at (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {bs : List (BitVec 8)} (hlen : bs.length ≤ 22) :
    (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (p + 1#64) .full bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (p + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      LibcxxStringAt block p bs :=
  Entails.trans (by unfold LibcxxStringSsoAt; exact pure_sepConj_intro_left hlen (by sep_perm))
    (libcxxStringAt_of_sso block p bs)

private theorem sso_pack_copy_ro (p : BitVec 64) (dq : Dfrac) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (p + 1#64) dq bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) ⊢
      LibcxxStringCopyRoAt p dq bs := by
  unfold LibcxxStringCopyRoAt
  refine Entails.trans ?_ (sepOr_intro_left _ _)
  refine Entails.trans ?_
    (sepExists_intro
      (fun sl : List (BitVec 8) =>
        ⌜sl.length = 22 - bs.length⌝ ∗ LibcxxStringSsoRoAt p dq bs ∗
        ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq sl) slack)
  unfold LibcxxStringSsoRoAt
  sep_frame

private theorem long_pack_copy_ro (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    {cap : Nat} {dataPtr : BitVec 64}
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hlen_lt : bs.length < cap)
    (hptr_ne : dataPtr ≠ 0#64) (hptr_va : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 p dq (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (p + 16#64) dq dataPtr ∗ ptsTo dataPtr dq (bs ++ [0#8])) ⊢
      LibcxxStringCopyRoAt p dq bs := by
  unfold LibcxxStringCopyRoAt LibcxxStringLongRoAt
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  exact pure_sepConj_intro_left ⟨heven, hcap24, hlen_lt, hptr_ne, hptr_va⟩ (by sep_perm)

/-! ### 3.1 `basic_string(const basic_string&)` (`s46Atom`, C2 & C1) -/

theorem libcxx_string_copy_ctor_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringCopyCtorRoSpec]
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sep_rw [libcxxStringCopyRoAt_unfold rb.x1 dq bs]
  sym_split_or
  · sym_open_inv LibcxxStringSsoRoAt as ⟨slack, hslack, hlen⟩
    have hp : libcxxStringInitPhysCost bs.length = 0 := by
      unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    have hs : libcxxStringInitSlotsCost bs.length = 0 := by
      unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    sym_steps to 0x04
    sym_branch hbr
    · exfalso; have hlsb := sso_tag_byte_getLsbD0 hlen; bv_solve
    · have hsrc := sso_bytes24_split (p := rb.x1) (dq := dq) hlen hslack
      sep_rw [hsrc]; sep_rw [uninit24_split_16_8 rb.x0]
      sym_steps to 0x18
      sep_rw [hsrc.symm]; sep_rw [(sso_bytes24_split (p := rb.x0) (dq := .full) hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack, hp, hs, Nat.sub_zero, Nat.sub_zero]
      sep_apply (sso_pack_at block rb.x0 hlen)
      sep_apply (sso_pack_copy_ro rb.x1 dq hlen hslack)
      sym_ret
  · sym_open_inv as ⟨cap, dataPtr⟩
    sym_open_inv LibcxxStringLongRoAt as ⟨heven, hcap24, hlen_lt, hptr_ne, hptr_va⟩
    sep_rw [ptsToU64_split_byte0 rb.x1 dq (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps to 0x04
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb.x1 dq (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps to 0x24
      have h64 : cap ≤ 2 ^ 64 := user_va_le_2_64 (by omega)
      have hlen_bv : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hinit
      sep_apply (long_pack_copy_ro rb.x1 dq heven hcap24 hlen_lt hptr_ne hptr_va)
      sep_perm
    · exfalso; have hlsb := long_capWord_byte0_getLsbD0 cap; bv_solve

theorem libcxx_string_copy_ctor_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringCopyCtorSpec]
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sep_rw [libcxxStringAt_unfold srcBlock rb.x1 bs]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    have hp : libcxxStringInitPhysCost bs.length = 0 := by
      unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    have hs : libcxxStringInitSlotsCost bs.length = 0 := by
      unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    refine reaches_uninit_mat (ptr := rb.x1 + BitVec.ofNat 64 (bs.length + 2))
      (len := 22 - bs.length) (by sep_perm) fun slack hslack => ?_
    sym_steps to 0x04
    sym_branch hbr
    · exfalso; have hlsb := sso_tag_byte_getLsbD0 hlen; bv_solve
    · have hsrc := sso_bytes24_split (p := rb.x1) (dq := .full) hlen hslack
      sep_rw [hsrc]; sep_rw [uninit24_split_16_8 rb.x0]
      sym_steps to 0x18
      sep_rw [hsrc.symm]; sep_rw [(sso_bytes24_split (p := rb.x0) (dq := .full) hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) slack,
                ptsTo_uninit_of_full (rb.x1 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack, hp, hs, Nat.sub_zero, Nat.sub_zero]
      sep_apply (sso_pack_at dstBlock rb.x0 hlen)
      sep_apply (sso_pack_at srcBlock rb.x1 hlen)
      sym_ret
  · sym_open_inv as ⟨cap, dataPtr⟩
    sym_open_inv LibcxxStringLongAt as ⟨heven, hcap24, hlen_lt, hptr_ne, hptr_va⟩
    sep_rw [ptsToU64_split_byte0 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps to 0x04
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps to 0x24
      have h64 : cap ≤ 2 ^ 64 := user_va_le_2_64 (by omega)
      have hlen_bv : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hinit
      have hsrc : (ptsToU64 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (rb.x1 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (rb.x1 + 16#64) .full dataPtr ∗ ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          srcBlock dataPtr cap) ⊢ LibcxxStringAt srcBlock rb.x1 bs :=
        Entails.trans (libcxxStringLongAt_of_alloc heven hcap24 hlen_lt hptr_ne hptr_va)
          (libcxxStringAt_of_long srcBlock rb.x1 bs cap dataPtr)
      sep_apply hsrc; sep_perm
    · exfalso; have hlsb := long_capWord_byte0_getLsbD0 cap; bv_solve

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_"]
theorem libcxx_string_copy_ctor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_"]
theorem libcxx_string_copy_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ### 3.2 `basic_string(const basic_string&, const allocator&)` (`s48Atom`, C2 & C1) -/

theorem libcxx_string_copy_ctor_alloc_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringCopyCtorRoSpec]
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sep_rw [libcxxStringCopyRoAt_unfold rb.x1 dq bs]
  sym_split_or
  · sym_open_inv LibcxxStringSsoRoAt as ⟨slack, hslack, hlen⟩
    have hp : libcxxStringInitPhysCost bs.length = 0 := by
      unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    have hs : libcxxStringInitSlotsCost bs.length = 0 := by
      unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    sym_steps to 0x04
    sym_branch hbr
    · exfalso; have hlsb := sso_tag_byte_getLsbD0 hlen; bv_solve
    · have hsrc := sso_bytes24_split (p := rb.x1) (dq := dq) hlen hslack
      sep_rw [hsrc]; sep_rw [uninit24_split_16_8 rb.x0]
      sym_steps to 0x18
      sep_rw [hsrc.symm]; sep_rw [(sso_bytes24_split (p := rb.x0) (dq := .full) hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack, hp, hs, Nat.sub_zero, Nat.sub_zero]
      sep_apply (sso_pack_at block rb.x0 hlen)
      sep_apply (sso_pack_copy_ro rb.x1 dq hlen hslack)
      sym_ret
  · sym_open_inv as ⟨cap, dataPtr⟩
    sym_open_inv LibcxxStringLongRoAt as ⟨heven, hcap24, hlen_lt, hptr_ne, hptr_va⟩
    sep_rw [ptsToU64_split_byte0 rb.x1 dq (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps to 0x04
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb.x1 dq (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps to 0x24
      have h64 : cap ≤ 2 ^ 64 := user_va_le_2_64 (by omega)
      have hlen_bv : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hinit
      sep_apply (long_pack_copy_ro rb.x1 dq heven hcap24 hlen_lt hptr_ne hptr_va)
      sep_perm
    · exfalso; have hlsb := long_capWord_byte0_getLsbD0 cap; bv_solve

theorem libcxx_string_copy_ctor_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringCopyCtorSpec]
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sep_rw [libcxxStringAt_unfold srcBlock rb.x1 bs]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    have hp : libcxxStringInitPhysCost bs.length = 0 := by
      unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    have hs : libcxxStringInitSlotsCost bs.length = 0 := by
      unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hlen]
    refine reaches_uninit_mat (ptr := rb.x1 + BitVec.ofNat 64 (bs.length + 2))
      (len := 22 - bs.length) (by sep_perm) fun slack hslack => ?_
    sym_steps to 0x04
    sym_branch hbr
    · exfalso; have hlsb := sso_tag_byte_getLsbD0 hlen; bv_solve
    · have hsrc := sso_bytes24_split (p := rb.x1) (dq := .full) hlen hslack
      sep_rw [hsrc]; sep_rw [uninit24_split_16_8 rb.x0]
      sym_steps to 0x18
      sep_rw [hsrc.symm]; sep_rw [(sso_bytes24_split (p := rb.x0) (dq := .full) hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) slack,
                ptsTo_uninit_of_full (rb.x1 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack, hp, hs, Nat.sub_zero, Nat.sub_zero]
      sep_apply (sso_pack_at dstBlock rb.x0 hlen)
      sep_apply (sso_pack_at srcBlock rb.x1 hlen)
      sym_ret
  · sym_open_inv as ⟨cap, dataPtr⟩
    sym_open_inv LibcxxStringLongAt as ⟨heven, hcap24, hlen_lt, hptr_ne, hptr_va⟩
    sep_rw [ptsToU64_split_byte0 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps to 0x04
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps to 0x24
      have h64 : cap ≤ 2 ^ 64 := user_va_le_2_64 (by omega)
      have hlen_bv : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hinit
      have hsrc : (ptsToU64 rb.x1 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (rb.x1 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (rb.x1 + 16#64) .full dataPtr ∗ ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          srcBlock dataPtr cap) ⊢ LibcxxStringAt srcBlock rb.x1 bs :=
        Entails.trans (libcxxStringLongAt_of_alloc heven hcap24 hlen_lt hptr_ne hptr_va)
          (libcxxStringAt_of_long srcBlock rb.x1 bs cap dataPtr)
      sep_apply hsrc; sep_perm
    · exfalso; have hlsb := long_capWord_byte0_getLsbD0 cap; bv_solve

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_alloc_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_alloc_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ## 4. `basic_string<char>::__init(const char*, size_t)` -/

/-- Unified AAPCS64 contract for `basic_string<char>::__init(const char*, size_t)`
    (`stackNeed := newStack + 48`): initializes `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)`
    in SSO (`≤ 22`) or Long (`> 22`) mode. -/
@[expose] def libcxxStringInitPtrLenSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitPtrLenSpec

/-- `string_std_1_basic_string_init_s3Atom` (`__init(const char*, size_t)`, 35 insns). -/
theorem libcxx_string_init_ptr_len_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id) ctx
      (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringInitPtrLenSpec]
  sym_open_inv as ⟨hlen, hmax, hphys, hslots⟩
  have hge := Pure.alignAllocSize_ge bs.length
  have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hlen_small : rb.x2.toNat + 9 < 2 ^ 64 := by omega
  refine reaches_uninit_va (ptr := rb.x0) (len := 24) (by sep_perm) (by omega) fun hx0_va => ?_
  have hx0_64 : rb.x0.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hx0_va
  have hmain : rb.x1.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (newStack + 48) ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq bs ∗ heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (newStack + 48) ∗
          LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq bs ∗
          heap (physAvail - libcxxStringInitPhysCost bs.length)
               (slotsAvail - libcxxStringInitSlotsCost bs.length)) := by
    intro hx1_64
    sym_stack_alloc 48
    sym_steps to 0x14
    sym_branch hbr_ovf
    · exfalso; bv_solve
    · sym_steps to 0x24
      sym_branch hbr_hi
      · -- Long path: 22 < bs.length
        have hhi : 22 < bs.length := by bv_solve
        have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hhi
        have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
        have hcost_p : libcxxStringInitPhysCost bs.length =
            Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) := by
          unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_right (by omega)]
        have hcost_s : libcxxStringInitSlotsCost bs.length =
            Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) := by
          unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_right (by omega)]
        have hcap_bv := alignAllocSize_bv_eq (n := rb.x2) (by omega) (by rw [← hlen]; exact hmax)
        rw [← hlen] at hcap_bv
        have hreq_eq : max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1 =
            Pure.alignAllocSize bs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        sym_steps to 0x50
        rw [hcap_bv]
        have hnew1 : max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1 ≤
            Mallocng.Pure.MAX_MALLOC_REQ := by rw [hreq_eq]; exact hmax
        have hnew2 : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1) ≤
            physAvail := by rw [hreq_eq, ← hcost_p]; exact hphys
        have hnew3 : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat 1) ≤
            slotsAvail := by rw [hreq_eq, ← hcost_s]; exact hslots
        sym_call hnew
        generalize rb_ret.x0 = dataPtr
        rw [hreq_eq] at *
        sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
        sep_rw [uninit24_split_16_8 rb.x0]
        sep_rw [uninit_cap_split_init dataPtr (len := bs.length) (cap := Pure.alignAllocSize bs.length)
          (by omega) (by omega)]
        sym_steps to 0x70
        refine reaches_uninit_mat (ptr := dataPtr) (len := bs.length) (by sep_perm) fun dstBs hdstLen => ?_
        have hdst_eq : dstBs.length = rb.x2.toNat := by omega
        have hdst_64 : dataPtr.toNat + rb.x2.toNat ≤ 2 ^ 64 := by omega
        have hsrc_64 : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by omega
        sym_call (hmemmove dstBs)
        sym_open_inv as ⟨_⟩
        have hlen_bv : rb.x2 = BitVec.ofNat 64 bs.length := by
          apply BitVec.eq_of_toNat_eq; rw [← hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnul_eq : ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 =
            ptsToUninit (dataPtr + rb.x2) 1 := by
          rw [hlen_bv]
        sep_rw [hnul_eq]
        sym_steps to 0x84
        sym_stack_free
        rw [hcost_p, hcost_s, hlen_bv]
        sep_rw [ptsTo_append_u64 rb.x0 (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64)
          (BitVec.ofNat 64 bs.length)]
        have hlong : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
            ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (rb.x0 + 16#64) .full dataPtr ∗ ptsTo dataPtr .full bs ∗
            ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [BitVec.truncate 8 0#64] ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
              (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
            block dataPtr (Pure.alignAllocSize bs.length)) ⊢
            LibcxxStringAt block rb.x0 bs := by
          have hbuf : (ptsTo dataPtr .full bs ∗
              ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [BitVec.truncate 8 0#64]) =
              ptsTo dataPtr .full (bs ++ [0#8]) :=
            (ptsTo_append (addr := dataPtr) (dq := .full) (bs1 := bs) (bs2 := [0#8]) (by simp; omega)).symm
          have h := libcxxStringLongAt_of_alloc (block := block)
            (strPtr := rb.x0) (dataPtr := dataPtr) (bs := bs)
            (cap := Pure.alignAllocSize bs.length) hcap_even (by omega) (by omega) hptr_ne hptr_va
          refine Entails.trans ?_ (Entails.trans h (libcxxStringAt_of_long block rb.x0 bs _ dataPtr))
          rw [← hbuf]; sep_perm
        sep_apply hlong
        sym_ret
      · -- SSO path: bs.length ≤ 22
        have hsso : bs.length ≤ 22 := by bv_solve
        have hcost_p : libcxxStringInitPhysCost bs.length = 0 := by
          unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hsso]
        have hcost_s : libcxxStringInitSlotsCost bs.length = 0 := by
          unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hsso]
        sep_rw [uninit24_split_sso_init rb.x0 hsso]
        sym_steps to 0x70
        refine reaches_uninit_mat (ptr := rb.x0 + 1#64) (len := bs.length) (by sep_perm) fun dstBs hdstLen => ?_
        have hx0p1 : (rb.x0 + 1#64).toNat + rb.x2.toNat ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hdst_eq : dstBs.length = rb.x2.toNat := by omega
        have hsrc_64 : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by omega
        sym_call (hmemmove dstBs)
        sym_open_inv as ⟨_⟩
        have haddr_nul : rb.x0 + BitVec.ofNat 64 (bs.length + 1) = rb.x0 + 1#64 + rb.x2 := by
          have hlen_bv : rb.x2 = BitVec.ofNat 64 bs.length := by
            apply BitVec.eq_of_toNat_eq; rw [← hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hlen_bv, bv64_add_ofNat_add, show 1 + bs.length = bs.length + 1 by omega]
        sep_rw [show ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.length + 1)) 1 =
            ptsToUninit (rb.x0 + 1#64 + rb.x2) 1 by rw [haddr_nul]]
        sym_steps to 0x84
        sym_stack_free
        rw [hcost_p, hcost_s, Nat.sub_zero, Nat.sub_zero]
        have htag : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2) <<< 1))) =
            BitVec.ofNat 8 (bs.length * 2) := by
          rw [hlen]; exact sso_lsl1_byte (by omega)
        rw [htag, ← haddr_nul]
        have hssoPack : (ptsTo rb.x0 .full [BitVec.ofNat 8 (bs.length * 2)] ∗
            ptsTo (rb.x0 + 1#64) .full bs ∗
            ptsTo (rb.x0 + BitVec.ofNat 64 (bs.length + 1)) .full [BitVec.truncate 8 0#64] ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
            LibcxxStringAt block rb.x0 bs :=
          Entails.trans (by unfold LibcxxStringSsoAt ptsToU8; exact pure_sepConj_intro_left hsso (by sep_perm))
            (libcxxStringAt_of_sso block rb.x0 bs)
        sep_apply hssoPack
        sym_ret
  by_cases hnil : bs = []
  · exact Reaches.mono_pre (by sep_perm) (hmain (by simp [hnil]; omega))
  · exact reaches_ptsTo_va (ptr := rb.x1) (dq := dq) (bs := bs) (by sep_perm) hnil fun hx1_va =>
      Reaches.mono_pre (by sep_perm) (hmain (user_va_le_2_64 hx1_va))

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm"]
theorem libcxx_string_init_ptr_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm" =
      pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm")
      ctx (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_ptr_len_atom_ok heap block dq bs physAvail slotsAvail newStack
    hcode hvenNew hvenMemmove hnew hmemmove

/-! ## 5. `basic_string<char>::assign(const char*)` & `__assign_external(const char*)` -/

/-- AAPCS64 contract for `strlen(s)` over a NUL-terminated byte slice `s ++ [0#8]`. -/
@[expose] def cstrStrlenSpec (dq : Dfrac) (s : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜(∀ c ∈ s, c ≠ 0#8) ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])

#derive_abi_frames cstrStrlenSpec

/-- Parametric AAPCS64 contract for `basic_string<char>::__assign_external(const char*, size_t)`
    overwriting `LibcxxStringAt block rb.x0 oldBs` with `newBs` and returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignExternalPtrLenSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq newBs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq newBs ∗ heapPost

#derive_abi_frames libcxxStringAssignExternalPtrLenSpec

/-- AAPCS64 contract for `basic_string<char>::__assign_external(const char*)` and
    `basic_string<char>::assign(const char*)`, returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignCstrSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost

#derive_abi_frames libcxxStringAssignCstrSpec

/-- `string_std_1_basic_string_assign_s49Atom` (`assign(const char*)`, 1 insn):
    polymorphic `b __assign_external(const char*)` tail-call trampoline. -/
theorem libcxx_string_assign_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; sym_call hcallee

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc"]
theorem libcxx_string_assign_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc" =
      pl.atomAddr string_std_1_basic_string_assign_s49Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc") ctx spec :=
  hsym ▸ libcxx_string_assign_cstr_atom_ok hcode hven hdef hcallee

/-- `std_1_basic_string_assign_externalAtom` (`__assign_external(const char*)`, 13 insns):
    calls `strlen(x1)` and tail-calls `__assign_external(const char*, size_t)`. -/
theorem libcxx_string_assign_external_cstr_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringAssignCstrSpec]
  sym_open_inv as ⟨hnonul⟩
  refine reaches_ptsTo_va (ptr := rb.x1) (dq := dq) (bs := newBs ++ [0#8]) (by sep_perm) (by simp) fun hx1_va => ?_
  simp only [List.length_append, List.length_cons, List.length_nil] at hx1_va
  have hx1_64 : rb.x1.toNat + newBs.length + 1 ≤ 2 ^ 64 := by
    have h := user_va_le_2_64 hx1_va; omega
  have happ := ptsTo_append (addr := rb.x1) (dq := dq) (bs1 := newBs) (bs2 := [0#8]) (by simp; omega)
  sym_stack_alloc 32
  sym_steps to 0x18
  sym_call hstrlen
  sym_open_inv as ⟨hlen_eq⟩
  sym_steps to 0x30
  sym_stack_free
  sep_rw [happ]
  sym_call hassign
  sep_rw [happ.symm]
  sep_perm

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc"]
theorem libcxx_string_assign_external_cstr_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  hsym ▸ libcxx_string_assign_external_cstr_atom_ok heapPre heapPost block dq oldBs newBs
    strlenStack assignStack hcode hvenStrlen hvenAssign hdefAssign hstrlen hassign

theorem libcxx_string_assign_cstr_composed_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hcodeExt : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hsymExt : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  libcxx_string_assign_cstr_atom_ok hcode hven hdef
    (libcxx_string_assign_external_cstr_sym_ok heapPre heapPost block dq oldBs newBs
      strlenStack assignStack hsymExt hcodeExt hvenStrlen hvenAssign hdefAssign hstrlen hassign)

end VerifiedLibraries.Libcxx

end
