/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
import ProofLib.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` ABI v1 `std::__1::basic_string<char>` Representation (`VerifiedLibraries.Libcxx.Proofs.Containers.StringAt`)

- **Layer / Role**: Untrusted reusable C++ standard library proof infrastructure (`VerifiedLibraries:Proof`).
- **Target ABI**: LLVM `22.1.8` `libc++` with `_LIBCPP_ABI_VERSION = 1` on little-endian AArch64.
- **24-Byte Object Layout (`sizeof(std::string) == 24`, `alignof == 8`)**:
  - **Short (SSO) mode (`bs.length ≤ 22`, bit 0 of byte 0 is `0`)**:
    - Byte `0`: `BitVec.ofNat 8 (bs.length * 2)` (`__is_long_ : 1 = 0`, `__size_ : 7 = bs.length`).
    - Bytes `1 .. bs.length`: payload `bs`.
    - Byte `1 + bs.length`: NUL terminator `0#8`.
    - Bytes `2 + bs.length .. 23`: `22 - bs.length` slack bytes (`ptsToUninit`).
  - **Long (heap) mode (`cap % 2 = 0`, `24 ≤ cap`, `bs.length < cap`, bit 0 of word 0 is `1`)**:
    - Word `0` (`+0`): `BitVec.ofNat 64 cap ||| 1#64` (`__is_long_ : 1 = 1`, `__cap_ : 63 = cap / 2`).
    - Word `1` (`+8`): `BitVec.ofNat 64 bs.length` (`__size_`).
    - Word `2` (`+16`): `dataPtr` (`__data_`), owning `cap` heap bytes:
      `ptsTo dataPtr .full (bs ++ [0#8]) ∗ ptsToUninit (dataPtr + len + 1) (cap - (len + 1)) ∗ block dataPtr cap`.
- **Owning vs. Read-Only Views**:
  - `LibcxxStringAt` (`LibcxxStringSsoAt`, `LibcxxStringLongAt`) owns the 24-byte slot and heap
    allocation, using `ptsToUninit` for SSO and heap slack bytes (matching `RustVecBufOwn`).
  - `LibcxxStringRoAt` (`LibcxxStringSsoRoAt`, `LibcxxStringLongRoAt`) provides fractional /
    persistent (`.discarded`) read-only views parameterized by `dq : Dfrac`.
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep
open Arm64

/-! ## 1. Internal Arithmetic & Memory-Merging Helpers -/

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_add_1_comm (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  have h := bv64_add_ofNat_assoc a 1 n
  rw [Nat.add_comm 1 n] at h
  exact h

private theorem user_va_lt_two_pow_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n < 2 ^ 64 := by
  unfold USER_VA_LIMIT at h
  omega

private theorem leBytes64_zero : Arm64.leBytes64 0#64 = List.replicate 8 0#8 := by
  decide

private theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  subst haddr hsum
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full a xs) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add h64]
  exact Entails.rfl

private theorem ptsToU64_triple_to_uninit24 (addr w0 w1 w2 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) ⊢
      |==> ptsToUninit addr 24 := by
  unfold ptsToU64
  refine Entails.trans
    (sepConj_mono (ptsTo_uninit_of_full addr _)
      (sepConj_mono (ptsTo_uninit_of_full (addr + 8#64) _)
        (ptsTo_uninit_of_full (addr + 16#64) _))) ?_
  simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have h16 : addr + 8#64 + 8#64 = addr + 16#64 := bv64_add_ofNat_assoc addr 8 8
  rw [← h16, ← ptsToUninit_add (by omega), ← ptsToUninit_add (by omega)]
  exact Entails.rfl

/-! ## 2. LLVM `libc++` ABI v1 `std::string` Predicates -/

/-- Owning short-string (SSO) representation of `std::__1::basic_string<char>` at `strPtr`
    (LLVM `libc++` ABI v1, little-endian AArch64, `bs.length ≤ 22`).
    Unused SSO slack bytes `[2 + bs.length, 24)` are tracked as `ptsToUninit`. -/
@[expose] def LibcxxStringSsoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ 22⌝ ∗
  ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
  ptsTo (strPtr + 1#64) .full bs ∗
  ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
  ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)

/-- Owning long (heap-allocated) representation of `std::__1::basic_string<char>` at `strPtr`
    (LLVM `libc++` ABI v1, little-endian AArch64).
    Capacity `cap` is the total allocated byte count (even, `≥ 24`, strictly greater than
    `bs.length` to leave room for the trailing NUL terminator). -/
@[expose] def LibcxxStringLongAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) : SepProp :=
  ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
    dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
  ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
  ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
  ptsToU64 (strPtr + 16#64) .full dataPtr ∗
  ptsTo dataPtr .full (bs ++ [0#8]) ∗
  ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
  block dataPtr cap

/-- Unified owning representation of a 24-byte LLVM `libc++` ABI v1 `std::string` at `strPtr`,
    in either SSO mode or heap-allocated Long mode. -/
@[expose] def LibcxxStringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Fractional / read-only SSO view of `std::string` at `strPtr` (`dq : Dfrac`), covering the
    tag byte, payload `bs`, and NUL terminator (without slack bytes). -/
@[expose] def LibcxxStringSsoRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ 22⌝ ∗
  ptsToU8 strPtr dq (BitVec.ofNat 8 (bs.length * 2)) ∗
  ptsTo (strPtr + 1#64) dq bs ∗
  ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8

/-- Fractional / read-only Long view of `std::string` at `strPtr` (`dq : Dfrac`), covering the
    three 64-bit header words and the NUL-terminated heap payload `bs ++ [0#8]`. -/
@[expose] def LibcxxStringLongRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) : SepProp :=
  ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
    dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
  ptsToU64 strPtr dq (BitVec.ofNat 64 cap ||| 1#64) ∗
  ptsToU64 (strPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
  ptsToU64 (strPtr + 16#64) dq dataPtr ∗
  ptsTo dataPtr dq (bs ++ [0#8])

/-- Unified fractional / read-only view of a `const std::string&` at `strPtr`. -/
@[expose] def LibcxxStringRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  LibcxxStringSsoRoAt strPtr dq bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

/-! ## 3. Typeclass Instances (`SepNoStop`, `SepPersistent`) -/

instance sepNoStop_libcxxStringSsoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringSsoAt strPtr bs) := by
  unfold LibcxxStringSsoAt; infer_instance

instance sepNoStop_libcxxStringLongAt (block : BitVec 64 → Nat → SepProp)
    [∀ p n, SepNoStop (block p n)]
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    SepNoStop (LibcxxStringLongAt block strPtr bs cap dataPtr) := by
  unfold LibcxxStringLongAt; infer_instance

instance sepNoStop_libcxxStringAt (block : BitVec 64 → Nat → SepProp)
    [∀ p n, SepNoStop (block p n)]
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringAt block strPtr bs) := by
  unfold LibcxxStringAt; infer_instance

instance sepNoStop_libcxxStringSsoRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringSsoRoAt strPtr dq bs) := by
  unfold LibcxxStringSsoRoAt; infer_instance

instance sepNoStop_libcxxStringLongRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    SepNoStop (LibcxxStringLongRoAt strPtr dq bs cap dataPtr) := by
  unfold LibcxxStringLongRoAt; infer_instance

instance sepNoStop_libcxxStringRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringRoAt strPtr dq bs) := by
  unfold LibcxxStringRoAt; infer_instance

instance sepPersistent_libcxxStringSsoRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringSsoRoAt strPtr .discarded bs) := by
  unfold LibcxxStringSsoRoAt; infer_instance

instance sepPersistent_libcxxStringLongRoAt (strPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    SepPersistent (LibcxxStringLongRoAt strPtr .discarded bs cap dataPtr) := by
  unfold LibcxxStringLongRoAt; infer_instance

instance sepPersistent_libcxxStringRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringRoAt strPtr .discarded bs) := by
  unfold LibcxxStringRoAt; infer_instance

/-! ## 4. Introduction, Case-Split, Monotonicity, & Read-Only Factorization -/

/-- Lift an SSO string into the unified `LibcxxStringAt` predicate. -/
theorem libcxxStringAt_of_sso (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringAt block strPtr bs :=
  sepOr_intro_left _ _

/-- Lift a Long string into the unified `LibcxxStringAt` predicate. -/
theorem libcxxStringAt_of_long (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢ LibcxxStringAt block strPtr bs :=
  Entails.trans (sepExists_intro (fun d => LibcxxStringLongAt block strPtr bs cap d) dataPtr) <|
    Entails.trans
      (sepExists_intro (fun c => ∃ₛ d, LibcxxStringLongAt block strPtr bs c d) cap) <|
      sepOr_intro_right _ _

/-- Case split a unified `LibcxxStringAt` into its SSO and Long branches. -/
theorem libcxxStringAt_cases {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {Q : SepProp}
    (hsso : LibcxxStringSsoAt strPtr bs ⊢ Q)
    (hlong : ∀ cap dataPtr, LibcxxStringLongAt block strPtr bs cap dataPtr ⊢ Q) :
    LibcxxStringAt block strPtr bs ⊢ Q :=
  sepOr_elim hsso (sepExists_elim fun cap => sepExists_elim fun dataPtr => hlong cap dataPtr)

/-- Framed case split of `LibcxxStringAt ∗ R` into its SSO and Long branches. -/
theorem libcxxStringAt_cases_sep {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {R Q : SepProp}
    (hsso : (LibcxxStringSsoAt strPtr bs ∗ R) ⊢ Q)
    (hlong : ∀ cap dataPtr, (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ R) ⊢ Q) :
    (LibcxxStringAt block strPtr bs ∗ R) ⊢ Q := by
  unfold LibcxxStringAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim hsso ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]
  exact sepExists_elim fun dataPtr => hlong cap dataPtr

/-- Change the allocator-block predicate `block` monotonically across `LibcxxStringAt`. -/
theorem libcxxStringAt_mono_block {b1 b2 : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hb : ∀ p n, b1 p n ⊢ b2 p n) :
    LibcxxStringAt b1 strPtr bs ⊢ LibcxxStringAt b2 strPtr bs := by
  refine libcxxStringAt_cases (libcxxStringAt_of_sso b2 strPtr bs) fun cap dataPtr => ?_
  refine Entails.trans ?_ (libcxxStringAt_of_long b2 strPtr bs cap dataPtr)
  unfold LibcxxStringLongAt
  exact sepConj_mono Entails.rfl <| sepConj_mono Entails.rfl <| sepConj_mono Entails.rfl <|
    sepConj_mono Entails.rfl <| sepConj_mono Entails.rfl <| sepConj_mono Entails.rfl (hb dataPtr cap)

/-- Exact factorization of `LibcxxStringSsoAt` into its `.full` read-only view plus SSO slack. -/
theorem libcxxStringSsoAt_eq_ro_sep (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringSsoAt strPtr bs =
      (LibcxxStringSsoRoAt strPtr .full bs ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) := by
  unfold LibcxxStringSsoAt LibcxxStringSsoRoAt
  sep_perm

/-- Exact factorization of `LibcxxStringLongAt` into its `.full` read-only view plus heap slack
    and allocator block. -/
theorem libcxxStringLongAt_eq_ro_sep (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    LibcxxStringLongAt block strPtr bs cap dataPtr =
      (LibcxxStringLongRoAt strPtr .full bs cap dataPtr ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap) := by
  unfold LibcxxStringLongAt LibcxxStringLongRoAt
  sep_perm

/-- Weaken an owning `LibcxxStringAt` to its `.full` read-only view `LibcxxStringRoAt`. -/
theorem libcxxStringAt_to_ro {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringRoAt strPtr .full bs := by
  refine libcxxStringAt_cases ?_ fun cap dataPtr => ?_
  · rw [libcxxStringSsoAt_eq_ro_sep]
    exact Entails.trans
      (show _ ⊢ LibcxxStringSsoRoAt strPtr .full bs by sep_perm)
      (sepOr_intro_left _ _)
  · rw [libcxxStringLongAt_eq_ro_sep]
    refine Entails.trans (show _ ⊢ LibcxxStringLongRoAt strPtr .full bs cap dataPtr by sep_perm) ?_
    exact Entails.trans (sepExists_intro (fun d => LibcxxStringLongRoAt strPtr .full bs cap d) dataPtr) <|
      Entails.trans (sepExists_intro (fun c => ∃ₛ d, LibcxxStringLongRoAt strPtr .full bs c d) cap) <|
        sepOr_intro_right _ _

/-! ## 5. Tag-Bit Arithmetic & Byte-0 Discrimination -/

/-- In SSO mode (`n ≤ 22`), bit 0 of the length/tag byte `n * 2` is `0`. -/
theorem sso_tag_byte_lsb {n : Nat} (_hn : n ≤ 22) :
    (BitVec.ofNat 8 (n * 2) &&& 1#8) = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]

/-- In SSO mode (`n ≤ 22`), shifting byte 0 right by 1 recovers the exact string length `n`. -/
theorem sso_tag_byte_size {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)) >>> 1).toNat = n := by
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

/-- In SSO mode (`n ≤ 22`), bit 0 (`getLsbD 0`) of byte 0 is `false`. -/
theorem sso_tag_byte_getLsbD0 {n : Nat} (_hn : n ≤ 22) :
    (BitVec.ofNat 8 (n * 2)).getLsbD 0 = false := by
  simp only [BitVec.getLsbD_ofNat, show (0 : Nat) < 8 by decide, decide_true, Bool.true_and,
    Nat.testBit_zero, decide_eq_false_iff_not]
  omega

/-- In Long mode, bit 0 of word 0 (`cap ||| 1`) is `1`. -/
theorem long_capWord_lsb (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k => simp

/-- In Long mode, bit 0 of the low byte (byte 0) of word 0 is `1`. -/
theorem long_capWord_byte0_lsb (cap : Nat) :
    (((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8) &&& 1#8) = 1#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_or]
    simp
  | succ k => simp

/-- In Long mode, bit 0 (`getLsbD 0`) of byte 0 is `true`. -/
theorem long_capWord_byte0_getLsbD0 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).getLsbD 0 = true := by
  simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 8 by decide, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_or]
  simp

/-- In Long mode (`cap % 2 = 0`), clearing bit 0 of word 0 recovers `BitVec.ofNat 64 cap`. -/
theorem long_capWord_mask {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& ~~~1#64) = BitVec.ofNat 64 cap := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases i with
  | zero =>
    have h0 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
    rw [h0]
    simp only [Bool.or_true, Bool.not_true, Bool.and_false, BitVec.getLsbD_ofNat,
      show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, Nat.testBit_zero, heven]
    decide
  | succ k => simp

/-- In Long mode (`cap % 2 = 0`, `cap < 2 ^ 64`), clearing bit 0 recovers exact `Nat` capacity `cap`. -/
theorem long_capWord_toNat {cap : Nat} (heven : cap % 2 = 0) (hlt : cap < 2 ^ 64) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& ~~~1#64).toNat = cap := by
  rw [long_capWord_mask heven, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

/-- Split byte 0 (`ldrb` target) off the front of a little-endian 64-bit word `ptsToU64`. -/
theorem ptsToU64_split_byte0 (addr : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 addr dq w =
      (ptsToU8 addr dq (w.extractLsb' 0 8) ∗
       ptsTo (addr + 1#64) dq (Arm64.leBytes64 w).tail) := by
  unfold ptsToU64 ptsToU8
  have h : ptsTo addr dq (Arm64.leBytes64 w) =
      ptsTo addr dq ([w.extractLsb' 0 8] ++ (Arm64.leBytes64 w).tail) := rfl
  rw [h, ptsTo_append (by simp [Arm64.leBytes64])]
  rfl

/-- Expose byte 0 (`ldrb w, [strPtr]`) uniformly from `LibcxxStringAt` so symbolic execution can
    branch on bit 0 (`tbz` / `tbnz` / `tst w, #1`):
    - SSO branch: `(b0 &&& 1#8) = 0#8`, size = `(b0 >>> 1).toNat`, data at `strPtr + 1#64`;
    - Long branch: `(b0 &&& 1#8) = 1#8`, `cap = w0 &&& ~~~1#64`, `size = w1`, `data = w2`. -/
theorem libcxxStringAt_tag_bit (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt block strPtr bs ⊢
      ∃ₛ b0 : BitVec 8,
        ptsToU8 strPtr .full b0 ∗
        ((⌜(b0 &&& 1#8) = 0#8 ∧ (b0 >>> 1).toNat = bs.length ∧ bs.length ≤ 22⌝ ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
          let w0 := BitVec.ofNat 64 cap ||| 1#64
          ⌜(b0 &&& 1#8) = 1#8 ∧ b0 = w0.extractLsb' 0 8 ∧
            (w0 &&& ~~~1#64) = BitVec.ofNat 64 cap ∧
            cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
            dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
          ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 w0).tail ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap)) := by
  refine libcxxStringAt_cases ?_ fun cap dataPtr => ?_
  · unfold LibcxxStringSsoAt
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 8 (bs.length * 2)))
    refine Entails.trans (by sep_perm)
      (sepConj_mono Entails.rfl (Entails.trans ?_ (sepOr_intro_left _ _)))
    exact pure_sepConj_intro_left ⟨sso_tag_byte_lsb hlen, sso_tag_byte_size hlen, hlen⟩ Entails.rfl
  · unfold LibcxxStringLongAt
    refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
    let w0 : BitVec 64 := BitVec.ofNat 64 cap ||| 1#64
    rw [ptsToU64_split_byte0 strPtr .full w0]
    refine Entails.trans ?_ (sepExists_intro _ (w0.extractLsb' 0 8))
    refine Entails.trans (by sep_perm)
      (sepConj_mono Entails.rfl (Entails.trans ?_ (sepOr_intro_right _ _)))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    exact pure_sepConj_intro_left
      ⟨long_capWord_byte0_lsb cap, rfl, long_capWord_mask heven, heven, hcap, hlen, hne, hva⟩
      (by sep_perm)

/-- Expose byte 0 uniformly from a read-only `LibcxxStringRoAt` view. -/
theorem libcxxStringRoAt_tag_bit (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    LibcxxStringRoAt strPtr dq bs ⊢
      ∃ₛ b0 : BitVec 8,
        ptsToU8 strPtr dq b0 ∗
        ((⌜(b0 &&& 1#8) = 0#8 ∧ (b0 >>> 1).toNat = bs.length ∧ bs.length ≤ 22⌝ ∗
          ptsTo (strPtr + 1#64) dq bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
          let w0 := BitVec.ofNat 64 cap ||| 1#64
          ⌜(b0 &&& 1#8) = 1#8 ∧ b0 = w0.extractLsb' 0 8 ∧
            (w0 &&& ~~~1#64) = BitVec.ofNat 64 cap ∧
            cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
            dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
          ptsTo (strPtr + 1#64) dq (Arm64.leBytes64 w0).tail ∗
          ptsToU64 (strPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) dq dataPtr ∗
          ptsTo dataPtr dq (bs ++ [0#8]))) := by
  unfold LibcxxStringRoAt
  refine sepOr_elim ?_ (sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_)
  · unfold LibcxxStringSsoRoAt
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 8 (bs.length * 2)))
    refine Entails.trans (by sep_perm)
      (sepConj_mono Entails.rfl (Entails.trans ?_ (sepOr_intro_left _ _)))
    exact pure_sepConj_intro_left ⟨sso_tag_byte_lsb hlen, sso_tag_byte_size hlen, hlen⟩ Entails.rfl
  · unfold LibcxxStringLongRoAt
    refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
    let w0 : BitVec 64 := BitVec.ofNat 64 cap ||| 1#64
    rw [ptsToU64_split_byte0 strPtr dq w0]
    refine Entails.trans ?_ (sepExists_intro _ (w0.extractLsb' 0 8))
    refine Entails.trans (by sep_perm)
      (sepConj_mono Entails.rfl (Entails.trans ?_ (sepOr_intro_right _ _)))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    exact pure_sepConj_intro_left
      ⟨long_capWord_byte0_lsb cap, rfl, long_capWord_mask heven, heven, hcap, hlen, hne, hva⟩
      (by sep_perm)

/-! ## 6. Empty / Default-Constructed SSO String -/

/-- Two zero bytes at `[strPtr, strPtr + 2)` plus 22 uninitialized slack bytes form an empty
    SSO `std::string` (`bs = []`), without requiring a frame-preserving update. -/
theorem libcxxStringSsoAt_empty_of_uninit22 (strPtr : BitVec 64) :
    (ptsToU8 strPtr .full 0#8 ∗
     ptsToU8 (strPtr + 1#64) .full 0#8 ∗
     ptsToUninit (strPtr + 2#64) 22) ⊢
      LibcxxStringSsoAt strPtr [] := by
  unfold LibcxxStringSsoAt
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, ptsTo_nil]
  exact pure_sepConj_intro_left (by omega) (by sep_perm)

/-- 24 zero bytes form an empty SSO `std::string` (`bs = []`). -/
theorem libcxxStringSsoAt_empty_of_zero24 (strPtr : BitVec 64) :
    ptsTo strPtr .full (List.replicate 24 0#8) ⊢ |==> LibcxxStringSsoAt strPtr [] := by
  have hrep : List.replicate 24 (0#8) = ([0#8] ++ [0#8]) ++ List.replicate 22 (0#8) := by decide
  rw [hrep, ptsTo_append (by decide), ptsTo_append (by decide)]
  simp only [List.length_append, List.length_singleton]
  change (ptsToU8 strPtr .full 0#8 ∗ ptsToU8 (strPtr + 1#64) .full 0#8) ∗
      ptsTo (strPtr + 2#64) .full (List.replicate 22 0#8) ⊢ |==> LibcxxStringSsoAt strPtr []
  refine Entails.trans
    (sepConj_mono Entails.rfl (ptsTo_uninit_of_full (strPtr + 2#64) (List.replicate 22 0#8))) ?_
  simp only [List.length_replicate]
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  exact Entails.trans (by sep_perm) (libcxxStringSsoAt_empty_of_uninit22 strPtr)

/-- 24 zero bytes represent an empty SSO `std::string` (`[]`), matching default-constructed or
    zero-initialized LLVM `libc++` `std::string`. -/
theorem libcxxStringAt_empty_sso (block : BitVec 64 → Nat → SepProp) (strPtr : BitVec 64) :
    ptsTo strPtr .full (List.replicate 24 0#8) ⊢ |==> LibcxxStringAt block strPtr [] :=
  Entails.trans (libcxxStringSsoAt_empty_of_zero24 strPtr)
    (bupd_mono (libcxxStringAt_of_sso block strPtr []))

/-- Three zero 64-bit words (`stp xzr, xzr, [x0]; str xzr, [x0, #16]`) form an empty SSO
    `std::string` (`[]`). -/
theorem libcxxStringAt_empty_of_zero_words (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) :
    (ptsToU64 strPtr .full 0#64 ∗
     ptsToU64 (strPtr + 8#64) .full 0#64 ∗
     ptsToU64 (strPtr + 16#64) .full 0#64) ⊢
      |==> LibcxxStringAt block strPtr [] := by
  unfold ptsToU64
  rw [leBytes64_zero]
  have h16 : strPtr + 8#64 + 8#64 = strPtr + 16#64 := bv64_add_ofNat_assoc strPtr 8 8
  have hrep16 : List.replicate 16 (0#8) = List.replicate 8 0#8 ++ List.replicate 8 0#8 := by decide
  have hrep24 : List.replicate 24 (0#8) = List.replicate 8 0#8 ++ List.replicate 16 0#8 := by decide
  have h816 : ptsTo (strPtr + 8#64) .full (List.replicate 8 0#8) ∗
      ptsTo (strPtr + 16#64) .full (List.replicate 8 0#8) =
      ptsTo (strPtr + 8#64) .full (List.replicate 16 0#8) := by
    rw [hrep16, ptsTo_append (by decide), List.length_replicate, h16]
  have h24 : ptsTo strPtr .full (List.replicate 8 0#8) ∗
      ptsTo (strPtr + 8#64) .full (List.replicate 16 0#8) =
      ptsTo strPtr .full (List.replicate 24 0#8) := by
    rw [hrep24, ptsTo_append (by decide), List.length_replicate]
  rw [h816, h24]
  exact libcxxStringAt_empty_sso block strPtr

/-! ## 7. In-Place `push_back` (SSO & Long) -/

/-- Expose the byte slots written by an in-place SSO `push_back` (`bs.length < 22`):
    byte `0` (tag), old NUL at `1 + len`, and 1 uninitialized byte at `2 + len` for the new NUL. -/
theorem libcxxStringSsoAt_push_back_prepare {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hlt : bs.length < 22) :
    LibcxxStringSsoAt strPtr bs ⊢
      ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) 1 ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1)) := by
  unfold LibcxxStringSsoAt
  refine pure_sepConj_elim_left fun _ => ?_
  have hrem : 22 - bs.length = 1 + (22 - (bs.length + 1)) := by omega
  rw [hrem, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  sep_perm

/-- Repack an SSO `std::string` after an in-place `push_back c` (`bs.length < 22`):
    writing `c` at `strPtr + 1 + len`, `0#8` at `strPtr + 2 + len`, and `(len + 1) * 2` at byte `0`. -/
theorem libcxxStringSsoAt_push_back {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (c : BitVec 8) (hlt : bs.length < 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full c ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1))) ⊢
      LibcxxStringSsoAt strPtr (bs ++ [c]) := by
  unfold LibcxxStringSsoAt
  simp only [List.length_append, List.length_singleton]
  have hjoin : ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full c =
      ptsTo (strPtr + 1#64) .full (bs ++ [c]) := by
    rw [ptsTo_append (by simp; omega), bv64_add_1_comm]
    rfl
  have h2 : bs.length + 1 + 1 = bs.length + 2 := by omega
  have h3 : bs.length + 1 + 2 = bs.length + 3 := by omega
  rw [h2, h3]
  refine pure_sepConj_intro_left (by omega) ?_
  rw [← hjoin]
  sep_perm

/-- Lift in-place SSO `push_back c` (`bs.length < 22`) into the unified `LibcxxStringAt`. -/
theorem libcxxStringAt_sso_push_back (block : BitVec 64 → Nat → SepProp)
    {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (c : BitVec 8) (hlt : bs.length < 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full c ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1))) ⊢
      LibcxxStringAt block strPtr (bs ++ [c]) :=
  Entails.trans (libcxxStringSsoAt_push_back c hlt)
    (libcxxStringAt_of_sso block strPtr (bs ++ [c]))

/-- Expose the heap byte slots written by an in-place Long `push_back` (`bs.length + 1 < cap`):
    old NUL at `dataPtr + len`, and 1 uninitialized byte at `dataPtr + len + 1` for the new NUL. -/
theorem libcxxStringLongAt_push_back_prepare {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    (hcap_room : bs.length + 1 < cap) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length + 1 < cap ∧ dataPtr ≠ 0#64 ∧
        dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full bs ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
      block dataPtr cap := by
  unfold LibcxxStringLongAt
  refine pure_sepConj_elim_left fun ⟨heven, hcap, _, hne, hva⟩ => ?_
  have hcap64 : cap < 2 ^ 64 := user_va_lt_two_pow_64 (by omega)
  have hrem : cap - (bs.length + 1) = 1 + (cap - (bs.length + 2)) := by omega
  rw [ptsTo_append (by simp; omega), hrem, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  refine pure_sepConj_intro_left ⟨heven, hcap, hcap_room, hne, hva⟩ ?_
  change _ ⊢ ptsToU64 strPtr .full _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _
  sep_perm

/-- Repack a Long `std::string` after an in-place `push_back c` (`bs.length + 1 < cap`):
    writing `c` at `dataPtr + len`, `0#8` at `dataPtr + len + 1`, and updating word 1 to `len + 1`. -/
theorem libcxxStringLongAt_push_back {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    (c : BitVec 8)
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length + 1 < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full c ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
     block dataPtr cap) ⊢
      LibcxxStringLongAt block strPtr (bs ++ [c]) cap dataPtr := by
  unfold LibcxxStringLongAt
  have hcap64 : cap < 2 ^ 64 := user_va_lt_two_pow_64 (by omega)
  simp only [List.length_append, List.length_singleton]
  have h2 : bs.length + 1 + 1 = bs.length + 2 := by omega
  rw [h2]
  have hjoin : ptsTo dataPtr .full bs ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full c ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 =
      ptsTo dataPtr .full ((bs ++ [c]) ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_singleton]
    unfold ptsToU8
    sep_perm
  refine pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ ?_
  rw [← hjoin]
  sep_perm

/-- Lift in-place Long `push_back c` (`bs.length + 1 < cap`) into the unified `LibcxxStringAt`. -/
theorem libcxxStringAt_long_push_back {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    (c : BitVec 8)
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length + 1 < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full c ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
     block dataPtr cap) ⊢
      LibcxxStringAt block strPtr (bs ++ [c]) :=
  Entails.trans (libcxxStringLongAt_push_back c heven hcap hlen hne hva)
    (libcxxStringAt_of_long block strPtr (bs ++ [c]) cap dataPtr)

/-! ## 8. Destruction & Deallocation (`~basic_string()`) -/

/-- Destroying an SSO `std::string` reclaims the entire 24-byte slot as `ptsToUninit strPtr 24`
    with zero heap deallocation. -/
theorem libcxxStringAt_sso_to_uninit24 {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringSsoAt strPtr bs ⊢ |==> ptsToUninit strPtr 24 := by
  unfold LibcxxStringSsoAt
  refine pure_sepConj_elim_left fun hlen => ?_
  let pre := BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8])
  have hpre_len : pre.length = bs.length + 2 := by simp [pre]
  have h01 : ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 =
      ptsTo strPtr .full pre := by
    have hcons : pre = [BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ [0#8]) := rfl
    rw [hcons, ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_singleton]
    rw [bv64_add_1_comm]
    rfl
  refine Entails.trans (show _ ⊢ (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) by sep_perm) ?_
  rw [h01]
  exact ptsTo_merge_uninit (by rw [hpre_len]) (by omega) (by omega)

/-- Reclaim the Long heap buffer as `ptsToUninit dataPtr cap ∗ block dataPtr cap` (ready for
    `operator delete` / `free` in `~basic_string()`), keeping the 3 header words intact. -/
theorem libcxxStringAt_long_to_free_parts_keep_hdr {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64} :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      |==> (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsToUninit dataPtr cap ∗
            block dataPtr cap) := by
  unfold LibcxxStringLongAt
  refine pure_sepConj_elim_left fun hpure => ?_
  rcases hpure with ⟨heven, hcap, hlen, hne, hva⟩
  have hcap64 : cap < 2 ^ 64 := user_va_lt_two_pow_64 (by omega)
  have hbuf : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap :=
    ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
  refine Entails.trans (show _ ⊢ (ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗ block dataPtr cap) by sep_perm) ?_
  refine Entails.trans (sepConj_mono hbuf Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (by sep_perm)

/-- Reclaim both the 24-byte `strPtr` slot (`ptsToUninit strPtr 24`) and the heap buffer
    (`ptsToUninit dataPtr cap ∗ block dataPtr cap`) from a Long `std::string`, ready for
    `operator delete(dataPtr)` in `~basic_string()`. -/
theorem libcxxStringAt_long_to_free_parts {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64} :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      |==> (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
            ptsToUninit strPtr 24 ∗
            ptsToUninit dataPtr cap ∗
            block dataPtr cap) := by
  refine Entails.trans libcxxStringAt_long_to_free_parts_keep_hdr ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
  refine pure_sepConj_elim_left fun hpure => ?_
  refine Entails.trans (show _ ⊢ (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr) ∗
      (ptsToUninit dataPtr cap ∗ block dataPtr cap) by sep_perm) ?_
  refine Entails.trans (sepConj_mono (ptsToU64_triple_to_uninit24 strPtr _ _ _) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact pure_sepConj_intro_left hpure (by sep_perm)

/-! ## 9. Construction from Fresh Allocation & In-Place `clear` -/

/-- Pack a freshly allocated and NUL-terminated heap buffer plus the 3 Long header words into
    `LibcxxStringLongAt`. Useful for SSO-to-Long promotion and `reserve`. -/
theorem libcxxStringLongAt_of_alloc {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringLongAt block strPtr bs cap dataPtr := by
  unfold LibcxxStringLongAt
  exact pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ Entails.rfl

/-- Pack an SSO `std::string` cleared to `[]` after zeroing byte `0` and byte `1` (releasing
    old payload bytes `[2, 24)` back to `ptsToUninit`). -/
theorem libcxxStringSsoAt_clear {strPtr : BitVec 64} {oldTail : List (BitVec 8)}
    (htail : oldTail.length ≤ 22) :
    (ptsToU8 strPtr .full 0#8 ∗
     ptsToU8 (strPtr + 1#64) .full 0#8 ∗
     ptsTo (strPtr + 2#64) .full oldTail ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (oldTail.length + 2)) (22 - oldTail.length)) ⊢
      |==> LibcxxStringSsoAt strPtr [] := by
  have haddr : strPtr + 2#64 + BitVec.ofNat 64 oldTail.length =
      strPtr + BitVec.ofNat 64 (oldTail.length + 2) := by
    have h1 := bv64_add_ofNat_assoc strPtr 2 oldTail.length
    rw [Nat.add_comm 2 oldTail.length] at h1
    exact h1
  have htail_u : (ptsTo (strPtr + 2#64) .full oldTail ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (oldTail.length + 2)) (22 - oldTail.length)) ⊢
      |==> ptsToUninit (strPtr + 2#64) 22 :=
    ptsTo_merge_uninit haddr (by omega) (by omega)
  refine Entails.trans (show _ ⊢ (ptsTo (strPtr + 2#64) .full oldTail ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (oldTail.length + 2)) (22 - oldTail.length)) ∗
      (ptsToU8 strPtr .full 0#8 ∗ ptsToU8 (strPtr + 1#64) .full 0#8) by sep_perm) ?_
  refine Entails.trans (sepConj_mono htail_u Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact Entails.trans (by sep_perm) (libcxxStringSsoAt_empty_of_uninit22 strPtr)

/-- Clear a Long `std::string` to `[]` in-place (preserving `cap` and `dataPtr`) after writing
    `0#64` to word `1` and `0#8` to `dataPtr`, releasing old bytes `[1, cap)` to `ptsToUninit`. -/
theorem libcxxStringLongAt_clear {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {oldTail : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (htail : 1 + oldTail.length ≤ cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full 0#64 ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsToU8 dataPtr .full 0#8 ∗
     ptsTo (dataPtr + 1#64) .full oldTail ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (1 + oldTail.length)) (cap - (1 + oldTail.length)) ∗
     block dataPtr cap) ⊢
      |==> LibcxxStringLongAt block strPtr [] cap dataPtr := by
  have hcap64 : cap < 2 ^ 64 := user_va_lt_two_pow_64 (by omega)
  have htail_u : (ptsTo (dataPtr + 1#64) .full oldTail ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (1 + oldTail.length)) (cap - (1 + oldTail.length))) ⊢
      |==> ptsToUninit (dataPtr + 1#64) (cap - 1) :=
    ptsTo_merge_uninit (bv64_add_ofNat_assoc dataPtr 1 oldTail.length) (by omega) (by omega)
  refine Entails.trans (show _ ⊢ (ptsTo (dataPtr + 1#64) .full oldTail ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (1 + oldTail.length)) (cap - (1 + oldTail.length))) ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full 0#64 ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsToU8 dataPtr .full 0#8 ∗
       block dataPtr cap) by sep_perm) ?_
  refine Entails.trans (sepConj_mono htail_u Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  unfold LibcxxStringLongAt
  simp only [List.length_nil, List.nil_append, Nat.zero_add]
  exact pure_sepConj_intro_left ⟨heven, hcap, by omega, hne, hva⟩ (by
    change _ ⊢ ptsToU64 strPtr .full _ ∗ ptsToU64 (strPtr + 8#64) .full 0#64 ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗ ptsToU8 dataPtr .full 0#8 ∗
      ptsToUninit (dataPtr + 1#64) (cap - 1) ∗ block dataPtr cap
    sep_perm)

end VerifiedLibraries.Libcxx

end
