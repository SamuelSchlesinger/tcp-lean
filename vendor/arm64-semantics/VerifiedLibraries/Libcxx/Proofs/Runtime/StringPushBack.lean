/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.SymExec.Stepper
import ProofLib.SymExec.InvFrame
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::push_back(char)` Proof

Machine-code `AbiCallOk` proofs for `std_1_basic_string_push_backAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`, 76 insns)
covering:

1. **In-place fast path** (`libcxx_string_push_back_inplace_{atom,sym}_ok`, `stackNeed := 80`):
   zero external callees and zero heap usage whenever SSO (`bs.length < 22`) or Long
   (`bs.length + 1 < cap`) capacity suffices.
2. **Full fast + growth path** (`libcxx_string_push_back_{atom,sym}_ok`,
   `stackNeed := 80 + max newStack deleteStack`): handles both in-place appends and
   heap reallocation via inlined `_Znwm`, `memmove`, and `_ZdlPvm` (with growth capacity
   `pushBackGrowCap bs.length = ((2 * bs.length) / 8 + 1) * 8`).
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep ObjLink Arm64 Arm64.Process
open VerifiedLibraries.Mallocng
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Growth Capacity & Internal Helpers -/

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++` `basic_string<char>::push_back`
    when the current buffer is full (SSO `len = 22 → 48`, Long `len = cap - 1 → ((2*len)/8 + 1)*8`). -/
@[expose] def pushBackGrowCap (len : Nat) : Nat :=
  ((2 * len) / 8 + 1) * 8

@[simp] theorem pushBackGrowCap_22 : pushBackGrowCap 22 = 48 := by decide

theorem pushBackGrowCap_mod2 (len : Nat) : pushBackGrowCap len % 2 = 0 := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_ge_48 {len : Nat} (h : 22 ≤ len) :
    48 ≤ pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_gt_succ {len : Nat} (h : 22 ≤ len) :
    len + 1 < pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

private theorem sso_lsr_eq {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  have _ : n ≤ 22 := hn; bv_omega

private theorem sso_add2_trunc8 {n : Nat} (hn : n < 22) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 (BitVec.ofNat 8 (n * 2)) + BitVec.truncate 32 2#64)) =
      BitVec.ofNat 8 ((n + 1) * 2) := by
  have _ : n < 22 := hn; bv_omega

private theorem trunc8_mov_w19 (x : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
           BitVec.zeroExtend 64 (BitVec.truncate 32 x)))) =
      x.truncate 8 := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rw [h0, BitVec.zero_or]
  bv_omega

private theorem long_word0_and_mask {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 cap := by
  have h : (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 := by decide
  rw [h]; exact long_capWord_mask heven

private theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& ~~~7#64).toNat = (x.toNat / 8) * 8 := by
  have hshift : (x &&& ~~~7#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    match i with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight]
      have h7 : (7#64).getLsbD (k + 3) = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [Nat.testBit, Nat.add_comm k 3, Nat.shiftRight_add]
        have h0 : (7 : Nat) >>> 3 = 0 := rfl
        rw [h0]
        simp
      by_cases hk : k + 3 < 64
      · intro _
        rw [h7]
        simp only [Bool.not_false, Bool.and_true, show ¬(k + 3 < 3) by omega,
          decide_false, Nat.add_sub_cancel, hk, decide_true, Bool.true_and]
        rw [Nat.add_comm 3 k]
      · simp [hk]
  rw [hshift]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

private theorem long_grow_cap_bv {cap len : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hva : cap ≤ USER_VA_LIMIT)
    (hfull : len + 1 = cap) :
    let c := (BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64
    let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        (c - 1#64) <<< 1
      else ((c - 1#64) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    let raw := if decide (9223372036854775795#64 < c - 1#64) = true then
        18446744073709551608#64
      else ((if decide (dbl < c) = true then c else dbl) &&& 18446744073709551608#64) + 8#64
    (if (raw == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else raw) =
      BitVec.ofNat 64 (pushBackGrowCap len) := by
  dsimp only
  have hmask : (BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64 = BitVec.ofNat 64 cap :=
    long_word0_and_mask heven
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hlim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hva; omega
  rw [hmask]; simp only [hubfm, ↓reduceIte]
  unfold pushBackGrowCap
  have hlt1 : decide (9223372036854775795#64 < BitVec.ofNat 64 cap - 1#64) = false := by
    simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlt2 : decide (((BitVec.ofNat 64 cap - 1#64) <<< 1) < BitVec.ofNat 64 cap) = false := by
    simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
      BitVec.toNat_ofNat]; omega
  rw [hlt1, hlt2]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hand8 : (((BitVec.ofNat 64 cap - 1#64) <<< 1) &&& 18446744073709551608#64) + 8#64 =
      BitVec.ofNat 64 (((2 * len) / 8 + 1) * 8) := by
    have hmask8 : (18446744073709551608#64 : BitVec 64) = ~~~7#64 := by decide
    have hmul : ((BitVec.ofNat 64 cap - 1#64) <<< 1) = BitVec.ofNat 64 (2 * len) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hmul, hmask8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat]; omega
  rw [hand8]
  have hne24 : (BitVec.ofNat 64 (((2 * len) / 8 + 1) * 8) == 24#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
  rw [hne24]; simp

private theorem sso22_grow_cap_bv (w0 : BitVec 64) :
    let oldCap := if (!(BitVec.truncate 32 44#64).getLsbD 0) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)
      else (w0 &&& 18446744073709551614#64) - 1#64
    let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        oldCap <<< 1
      else (oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    let raw := if decide (9223372036854775795#64 < oldCap) = true then
        18446744073709551608#64
      else ((if decide (dbl < BitVec.zeroExtend 64 (BitVec.truncate 32 23#64)) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 23#64) else dbl) &&&
            18446744073709551608#64) + 8#64
    (if (raw == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else raw) =
      48#64 := by
  dsimp only
  have h44 : (!(BitVec.truncate 32 44#64).getLsbD 0) = true := by decide
  rw [h44]
  simp only [↓reduceIte]
  decide

private theorem word64OfBytesLE_pair0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 0 = a := by
  have hslice : AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by
    simp only [AtomSep.Pure.readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp)
  rw [hslice]
  have hdec : word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 =
      word64OfBytesLE (Arm64.leBytes64 a) 0 := by
    simp only [word64OfBytesLE]; congr 1 <;> simp [List.getElem?_append_left]
  rw [hdec, word64OfBytesLE_leBytes64]

private theorem word64OfBytesLE_pair8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 8 = b := by
  have hslice : AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by
    simp only [AtomSep.Pure.readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp)
  rw [hslice]
  have hdec : word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 8 =
      word64OfBytesLE (Arm64.leBytes64 b) 0 := by
    simp only [word64OfBytesLE]; congr 1 <;> simp [List.getElem?_append_right]
  rw [hdec, word64OfBytesLE_leBytes64]

private theorem u8_to_uninit1 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 := by
  simpa [ptsToU8] using ptsTo_uninit_of_full addr [b]

private def sso22Bytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  [44#8] ++ bs ++ [0#8]

private theorem sso22Bytes_length {bs : List (BitVec 8)} (hlen : bs.length = 22) :
    (sso22Bytes bs).length = 24 := by
  simp [sso22Bytes, hlen]

private theorem sso22_word0_lsb_false {bs : List (BitVec 8)} (hlen : bs.length = 22) :
    (Arm64.word64OfBytesLE (sso22Bytes bs) 0).getLsbD 0 = false := by
  have h8 : 8 ≤ (sso22Bytes bs).length := by rw [sso22Bytes_length hlen]; omega
  have h := VerifiedLibraries.Libcxx.Pure.isLongWord_word64OfBytesLE h8
  rw [VerifiedLibraries.Libcxx.Pure.isLongWord_eq_getLsbD] at h
  simpa [sso22Bytes, VerifiedLibraries.Libcxx.Pure.isLongTag,
    VerifiedLibraries.Libcxx.Pure.LONG_MASK_BIT] using h

private theorem sso22_ptsTo_eq (strPtr : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 22) :
    ptsTo strPtr .full (sso22Bytes bs) =
      (ptsToU8 strPtr .full 44#8 ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + 23#64) .full 0#8) := by
  unfold sso22Bytes
  rw [List.append_assoc, ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
  simp only [ptsToU8, List.length_singleton, hlen]
  rw [show strPtr + 1#64 + BitVec.ofNat 64 22 = strPtr + 23#64 by bv_omega]

private theorem sso22_split_words (strPtr : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 22) :
    (ptsToU8 strPtr .full 44#8 ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + 23#64) .full 0#8) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (sso22Bytes bs) 0) ∗
     ptsTo (strPtr + 8#64) .full (((sso22Bytes bs).drop 8).take 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (sso22Bytes bs) 16)) := by
  rw [← sso22_ptsTo_eq strPtr hlen]
  have h24 : (sso22Bytes bs).length = 24 := sso22Bytes_length hlen
  have hsplit : sso22Bytes bs =
      ((sso22Bytes bs).take 8) ++ ((((sso22Bytes bs).drop 8).take 8) ++ ((sso22Bytes bs).drop 16)) := by
    have h8 : ((sso22Bytes bs).drop 8).take 8 ++ ((sso22Bytes bs).drop 8).drop 8 =
        (sso22Bytes bs).drop 8 := List.take_append_drop 8 ((sso22Bytes bs).drop 8)
    rw [List.drop_drop] at h8; rw [h8]
    exact (List.take_append_drop 8 (sso22Bytes bs)).symm
  have h16 : (sso22Bytes bs).drop 16 = ((sso22Bytes bs).drop 16).take 8 := by
    rw [List.take_of_length_le (by simp [h24])]
  have hlen1 : ((sso22Bytes bs).take 8).length = 8 := by simp [h24]
  have hlen2 : (((sso22Bytes bs).drop 8).take 8).length = 8 := by simp [h24]
  have hw0 : Arm64.leBytes64 (Arm64.word64OfBytesLE (sso22Bytes bs) 0) = (sso22Bytes bs).take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sso22Bytes bs) (off := 0) (by omega)
  have hw16 : Arm64.leBytes64 (Arm64.word64OfBytesLE (sso22Bytes bs) 16) = (sso22Bytes bs).drop 16 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sso22Bytes bs) (off := 16) (by omega), ← h16]
  calc
    ptsTo strPtr .full (sso22Bytes bs)
        = ptsTo strPtr .full
            (((sso22Bytes bs).take 8) ++ ((((sso22Bytes bs).drop 8).take 8) ++ ((sso22Bytes bs).drop 16))) := by
          rw [← hsplit]
    _ = ptsTo strPtr .full ((sso22Bytes bs).take 8) ∗
          ptsTo (strPtr + BitVec.ofNat 64 ((sso22Bytes bs).take 8).length) .full
            ((((sso22Bytes bs).drop 8).take 8) ++ ((sso22Bytes bs).drop 16)) :=
          ptsTo_append (by simp [h24])
    _ = ptsTo strPtr .full ((sso22Bytes bs).take 8) ∗
          ptsTo (strPtr + 8#64) .full (((sso22Bytes bs).drop 8).take 8) ∗
          ptsTo (strPtr + 16#64) .full ((sso22Bytes bs).drop 16) := by
          rw [hlen1, show BitVec.ofNat 64 8 = 8#64 by decide, ptsTo_append (by simp [h24]), hlen2,
              show strPtr + 8#64 + BitVec.ofNat 64 8 = strPtr + 16#64 by bv_omega]
    _ = ptsToU64 strPtr .full (Arm64.word64OfBytesLE (sso22Bytes bs) 0) ∗
          ptsTo (strPtr + 8#64) .full (((sso22Bytes bs).drop 8).take 8) ∗
          ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (sso22Bytes bs) 16) := by
          unfold ptsToU64; rw [hw0, hw16]

private theorem sso22_to_uninit_words (strPtr : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 22) :
    (ptsToU8 strPtr .full 44#8 ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + 23#64) .full 0#8) ⊢
    |==> (ptsToUninit strPtr 8 ∗ ptsToUninit (strPtr + 8#64) 8 ∗ ptsToUninit (strPtr + 16#64) 8) := by
  rw [← sso22_ptsTo_eq strPtr hlen]
  refine Entails.trans (ptsTo_uninit_of_full strPtr (sso22Bytes bs)) ?_
  rw [sso22Bytes_length hlen]
  have h1 := ptsToUninit_add (addr := strPtr) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := strPtr + 8#64) (m := 8) (n := 8) (by omega)
  rw [show (8 + 16 : Nat) = 24 by omega] at h1
  rw [show (8 + 8 : Nat) = 16 by omega, show strPtr + 8#64 + 8#64 = strPtr + 16#64 by bv_omega] at h2
  rw [h1, h2]; exact Entails.refl _

private theorem long_full_buf_to_uninit {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hfull : bs.length + 1 = cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) ⊢
      |==> ptsToUninit dataPtr cap := by
  have h64 : bs.length + 1 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  have heq : (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) =
      ptsTo dataPtr .full (bs ++ [0#8]) := by
    rw [ptsTo_append (by simpa using h64)]; rfl
  rw [heq]
  have hlen : (bs ++ [0#8]).length = cap := by simp [hfull]
  simpa [hlen] using ptsTo_uninit_of_full dataPtr (bs ++ [0#8])

private theorem uninit_split_push_back {ptr : BitVec 64} {len newCap : Nat}
    (hlen : len + 2 ≤ newCap) (h64 : newCap ≤ 2 ^ 64) :
    ptsToUninit ptr newCap =
      (ptsToUninit ptr len ∗
       ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 2)) (newCap - (len + 2))) := by
  have h1 := ptsToUninit_add (addr := ptr) (m := len) (n := newCap - len) (by omega)
  have h2 := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 len) (m := 1) (n := newCap - (len + 1)) (by omega)
  have h3 := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 (len + 1)) (m := 1) (n := newCap - (len + 2)) (by omega)
  rw [show len + (newCap - len) = newCap by omega] at h1
  rw [show 1 + (newCap - (len + 1)) = newCap - len by omega,
      show ptr + BitVec.ofNat 64 len + 1#64 = ptr + BitVec.ofNat 64 (len + 1) by bv_omega] at h2
  rw [show 1 + (newCap - (len + 2)) = newCap - (len + 1) by omega,
      show ptr + BitVec.ofNat 64 (len + 1) + 1#64 = ptr + BitVec.ofNat 64 (len + 2) by bv_omega] at h3
  rw [h1, h2, h3]

private theorem reaches_pull_code_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (B ∗ regsOwn rb ∗ (A ∗ C)) post) :
    Reaches onExit pc (A ∗ B ∗ regsOwn rb ∗ C) post :=
  Reaches.mono_pre (by sep_perm) h

/-! ## 2. Public Specifications -/

/-- Owning `std::string` at `strPtr` that has at least 1 byte of free capacity (so `push_back`
    completes strictly in place without heap allocation or deallocation). -/
@[expose] def LibcxxStringHasRoomAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  (⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Any `LibcxxStringAt` with `bs.length < 22` automatically has room for an in-place `push_back`
    (since SSO holds up to 22 bytes and Long strings always have `cap ≥ 24`). -/
theorem libcxxStringAt_hasRoom_of_lt_22 {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} (hlt : bs.length < 22) :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringHasRoomAt block strPtr bs := by
  refine libcxxStringAt_cases ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left hlt (Entails.refl _)
  · intro cap dataPtr
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    unfold LibcxxStringLongAt
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left h (Entails.refl _))

/-- Zero-callee, zero-heap AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)`
    when existing capacity suffices (`stackNeed := 80`). -/
@[expose] def libcxxStringPushBackInplaceSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb => LibcxxStringHasRoomAt block rb.x0 bs
  post := fun rb _ => LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8])

#derive_abi_frames libcxxStringPushBackInplaceSpec

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)` covering both
    the in-place fast path and heap-growing slow path (`_Znwm`, `memmove`, `_ZdlPvm`).
    When `bs.length < 22`, the allocation budget preconditions hold vacuously and the heap
    budget is preserved unchanged. -/
@[expose] def libcxxStringPushBackSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 80) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newCap := pushBackGrowCap bs.length
    ⌜22 ≤ bs.length →
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := pushBackGrowCap bs.length
    let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
    let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
    LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8]) ∗
    (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')

#derive_abi_frames libcxxStringPushBackSpec

/-! ## 3. Shared Epilogue & Branch Proofs -/

private def PushBackSavedRest (rb0 rb : MachineRegs) : Prop :=
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem pushBackSavedRest_refl (rb : MachineRegs) : PushBackSavedRest rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Saved 80-byte callee-saved register frame laid down by the `push_back` prologue (`+0x00..+0x20`). -/
private def PushBackFrame (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 80#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 80#64 + 16#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 80#64 + 32#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 80#64 + 48#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 80#64 + 64#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

/-- Shared epilogue (`+0x108..+0x128`): writes `c` at `dst`, writes NUL at `dst + 1`,
    restores all 5 callee-saved register pairs, frees the 80-byte stack frame, and returns. -/
private theorem push_back_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {dst : BitVec 64} {remStack : Nat} {Rest R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 80 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 80#64)
    (hdst : rb.x22 + rb.x21 = dst)
    (hc : rb.x19.truncate 8 = rb0.x1.truncate 8)
    (hrest : PushBackSavedRest rb0 rb)
    (hrest_pre : Rest ⊢
      PushBackFrame rb0 ∗ StackBelow (rb0.sp - 80#64) remStack ∗
      ptsToUninit dst 1 ∗ ptsToUninit (dst + 1#64) 1 ∗ R)
    (hpack : (ptsToU8 dst .full (rb0.x1.truncate 8) ∗ ptsToU8 (dst + 1#64) .full 0#8 ∗ R) ⊢
      |==> postR) :
    Reaches onExit (pl.atomAddr std_1_basic_string_push_backAtom.id + 0x108#64)
      (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗ regsOwn rb ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗ postR) := by
  refine Reaches.mono_pre (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hrest_pre)) ?_
  unfold PushBackFrame
  have hsp_rb : rb.sp.toNat % 16 = 0 := by
    rw [hsp_cur]
    have : (rb0.sp - 80#64).toNat = rb0.sp.toNat - 80 := by bv_omega
    omega
  sym_steps 8
  sym_stack_free
  have hret_eq :
      (ptsTo dst .full [rb.x19.truncate 8] ∗ ptsTo (dst + 1#64) .full [0#8] ∗ R) ⊢ |==> postR := by
    rw [hc]; exact hpack
  sep_apply hret_eq
  rw [Nat.add_comm remStack 80]
  simp only [word64OfBytesLE_pair0, word64OfBytesLE_pair8]
  rw [show rb.sp + 80#64 = rb0.sp by rw [hsp_cur]; bv_omega]
  have hx27 : rb.x27 = rb0.x27 := hrest.1
  have hx28 : rb.x28 = rb0.x28 := hrest.2.1
  have hd8 : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hrest.2.2.1
  have hd9 : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hrest.2.2.2.1
  have hd10 : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hrest.2.2.2.2.1
  have hd11 : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hrest.2.2.2.2.2.1
  have hd12 : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hrest.2.2.2.2.2.2.1
  have hd13 : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hrest.2.2.2.2.2.2.2.1
  have hd14 : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hrest.2.2.2.2.2.2.2.2.1
  have hd15 : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hrest.2.2.2.2.2.2.2.2.2
  sym_ret

/-- SSO fast path (`bs.length < 22`): steps `+0x00..+0x2c -> +0xe8..+0xf8 -> epilogue`. -/
private theorem push_back_sso_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)} {remStack : Nat} {R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hlt : bs.length < 22)
    (hR : R ⊢ |==> postR) :
    Reaches onExit (pl.atomAddr std_1_basic_string_push_backAtom.id)
      (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
       regsOwn rb0 ∗
       StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringSsoAt rb0.x0 bs ∗
       R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗ postR) := by
  sym_stack_alloc 80
  sep_apply libcxxStringSsoAt_push_back_prepare (strPtr := rb0.x0) hlt
  sym_steps 9
  sym_branch htag
  · exfalso; rw [sso_tag_byte_getLsbD0 (by omega : bs.length ≤ 22)] at htag; cases htag
  sym_steps 1
  sym_branch hne
  · sym_steps 5
    sep_apply u8_to_uninit1 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) 0#8
    refine reaches_pull_code_regs ?_
    refine push_back_epilogue_ok
      (rb0 := rb0)
      (dst := rb0.x0 + BitVec.ofNat 64 (bs.length + 1))
      (remStack := remStack)
      (R := ptsToU8 rb0.x0 .full
          (BitVec.truncate 8
            (BitVec.zeroExtend 64
              (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) + BitVec.truncate 32 2#64))) ∗
        ptsTo (rb0.x0 + 1#64) .full bs ∗
        ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1)) ∗
        R)
      (postR := LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗ postR)
      hsp0 (by omega) rfl ?_ (trunc8_mov_w19 rb0.x1) (pushBackSavedRest_refl rb0) ?_ ?_
    · have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      simp only [hubfm, ↓reduceIte]; rw [sso_lsr_eq (by omega)]; bv_omega
    · rw [show rb0.x0 + BitVec.ofNat 64 (bs.length + 2) =
          (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) + 1#64 by bv_omega,
          show (80 + remStack - 80 : Nat) = remStack by omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 48#64 by bv_omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 32#64 by bv_omega]
      unfold PushBackFrame; sep_frame
    · rw [show (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) + 1#64 =
          rb0.x0 + BitVec.ofNat 64 (bs.length + 2) by bv_omega, sso_add2_trunc8 hlt]
      have hpack := libcxxStringAt_sso_push_back block (strPtr := rb0.x0) (rb0.x1.truncate 8) hlt
      refine Entails.trans ?_
        (bupd_frame_l (LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8])) postR)
      refine Entails.trans ?_ (sepConj_mono hpack hR)
      sep_frame
  · exfalso
    simp only [bne_eq_false_iff_eq] at hne
    have := congrArg BitVec.toNat hne; simp at this; omega

/-- Long fast path (`bs.length + 1 < cap`): steps `+0x00..+0x24 -> +0x3c..+0x4c -> +0xfc..+0x104 -> epilogue`. -/
private theorem push_back_long_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    {remStack : Nat} {R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hroom : bs.length + 1 < cap)
    (hR : R ⊢ |==> postR) :
    Reaches onExit (pl.atomAddr std_1_basic_string_push_backAtom.id)
      (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
       regsOwn rb0 ∗
       StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗
       R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗ postR) := by
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ R)) ?_
  sep_apply libcxxStringLongAt_push_back_prepare (block := block)
    (strPtr := rb0.x0) (bs := bs) (cap := cap) (dataPtr := dataPtr) hroom
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length + 1 < cap ∧ dataPtr ≠ 0#64 ∧
            dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full bs ∗
         ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
         block dataPtr cap ∗ R)) ?_
  refine Reaches.pure_left fun ⟨heven, hcap, hroom', hne, hva⟩ => ?_
  have hcap_lt : cap < 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  sym_stack_alloc 80
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps 9
  sym_branch htag
  · sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps 4
    sym_branch hne_cap
    · sym_steps 3
      sep_apply u8_to_uninit1 (dataPtr + BitVec.ofNat 64 bs.length) 0#8
      refine reaches_pull_code_regs ?_
      refine push_back_epilogue_ok
        (rb0 := rb0)
        (dst := dataPtr + BitVec.ofNat 64 bs.length)
        (remStack := remStack)
        (R := ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
          ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full bs ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
          block dataPtr cap ∗ R)
        (postR := LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗ postR)
        hsp0 (by omega) rfl rfl (trunc8_mov_w19 rb0.x1) (pushBackSavedRest_refl rb0) ?_ ?_
      · rw [show dataPtr + BitVec.ofNat 64 (bs.length + 1) =
            (dataPtr + BitVec.ofNat 64 bs.length) + 1#64 by bv_omega,
            show (80 + remStack - 80 : Nat) = remStack by omega,
            show rb0.sp - 80#64 + 16#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 48#64 by bv_omega,
            show rb0.sp - 80#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 32#64 by bv_omega]
        unfold PushBackFrame; sep_frame
      · rw [show (dataPtr + BitVec.ofNat 64 bs.length) + 1#64 =
            dataPtr + BitVec.ofNat 64 (bs.length + 1) by bv_omega,
            show BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) by bv_omega]
        have hpack := libcxxStringAt_long_push_back (block := block)
          (strPtr := rb0.x0) (bs := bs) (cap := cap) (dataPtr := dataPtr)
          (rb0.x1.truncate 8) heven hcap hroom' hne hva
        refine Entails.trans ?_
          (bupd_frame_l (LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8])) postR)
        refine Entails.trans ?_ (sepConj_mono hpack hR)
        sep_frame
    · exfalso
      simp only [bne_eq_false_iff_eq] at hne_cap
      rw [long_word0_and_mask heven] at hne_cap
      have := congrArg BitVec.toNat hne_cap
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
  · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at htag; cases htag

/-- SSO growth path (`bs.length = 22`): promotes SSO string to a 48-byte Long buffer via
    `_Znwm(48)` and `memmove(newDataPtr, strPtr + 1, 22)` without calling `_ZdlPvm`. -/
private theorem push_back_sso_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hlen : bs.length = 22)
    (hreq : 48 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs)) :
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr std_1_basic_string_push_backAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringSsoAt rb0.x0 bs ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗
        (∃ₛ phys' slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost 48 ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost 48 ≤ slots'⌝ ∗
          heap phys' slots')) := by
  intro remStack
  have hnew_le : newStack ≤ 80 + remStack - 80 := by
    have hmax : newStack ≤ Nat.max newStack deleteStack := Nat.le_max_left newStack deleteStack
    unfold remStack; omega
  refine Reaches.dupl_pers ?_
  sep_apply hcode
  unfold LibcxxStringSsoAt
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜bs.length ≤ 22⌝ ∗
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗ ctx ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun _ => ?_
  simp only [hlen, Nat.sub_self, ptsToUninit_zero,
    show BitVec.ofNat 8 (22 * 2) = 44#8 by decide,
    show BitVec.ofNat 64 (22 + 1) = 23#64 by decide]
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ptsTo (rb0.x0 + 1#64) .full bs ∗
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗ ctx ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsToU8 rb0.x0 .full 44#8 ∗
         ptsToU8 (rb0.x0 + 23#64) .full 0#8 ∗
         heap physAvail slotsAvail)) ?_
  refine Reaches_ptsTo_va_bound (by intro hnil; simp [hnil] at hlen) fun hva_src => ?_
  have hva_src64 : (rb0.x0 + 1#64).toNat + 22 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  sym_stack_alloc 80
  sym_steps 9
  sym_branch
  sym_steps 1
  sym_branch
  sym_steps 3
  sep_rw [sso22_split_words rb0.x0 hlen]
  sym_steps 20
  rw [sso22_grow_cap_bv (Arm64.word64OfBytesLE (sso22Bytes bs) 0)]
  sym_call hnew
  revert rb_ret hcs; intro rb1 hcs1
  sym_steps 5
  sep_rw [← sso22_split_words rb0.x0 hlen]
  have hsplit_new : ptsToUninit rb1.x0 (max (48#64).toNat 1) =
      (ptsToUninit rb1.x0 22 ∗ ptsToUninit (rb1.x0 + 22#64) 1 ∗
       ptsToUninit (rb1.x0 + 23#64) 1 ∗ ptsToUninit (rb1.x0 + 24#64) 24) := by
    simpa using uninit_split_push_back (ptr := rb1.x0) (len := 22) (newCap := 48) (by omega) (by omega)
  sep_rw [hsplit_new]
  refine Reaches_ptsToUninit_va_bound (by omega) fun hva_new22 => ?_
  have h64_new22 : rb1.x0.toNat + 22 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  rw [sso22_word0_lsb_false hlen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym_call hmemmove
  revert rb_ret hcs; intro rb2 hcs2
  sym_branch htbz
  · sep_apply sso22_to_uninit_words rb0.x0 hlen
    sym_steps 6
    have hrest2 : PushBackSavedRest rb0
        { rb2 with
          x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) + 1#64,
          x19 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))),
          x20 := rb0.x0, x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 22#64),
          x22 := rb1.x0,
          x23 := Arm64.word64OfBytesLE (sso22Bytes bs) 0 &&& 18446744073709551614#64,
          x24 := 48#64, x25 := Arm64.word64OfBytesLE (sso22Bytes bs) 16,
          x26 := Arm64.word64OfBytesLE (sso22Bytes bs) 0,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } :=
      ⟨rfl, rfl,
       hcs2.d8_eq.trans hcs1.d8_eq, hcs2.d9_eq.trans hcs1.d9_eq,
       hcs2.d10_eq.trans hcs1.d10_eq, hcs2.d11_eq.trans hcs1.d11_eq,
       hcs2.d12_eq.trans hcs1.d12_eq, hcs2.d13_eq.trans hcs1.d13_eq,
       hcs2.d14_eq.trans hcs1.d14_eq, hcs2.d15_eq.trans hcs1.d15_eq⟩
    refine push_back_epilogue_ok
      (rb0 := rb0)
      (dst := rb1.x0 + 22#64)
      (remStack := remStack)
      (R := ⌜rb1.x0 ≠ 0#64 ∧ rb1.x0.toNat % 16 = 0 ∧
          rb1.x0.toNat + max 48 1 ≤ USER_VA_LIMIT ∧
          rb1.x0.toNat + max 48 1 ≤ 18446744073709551616⌝ ∗
        ptsToU64 rb0.x0 .full 49#64 ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) + 1#64) ∗
        ptsToU64 (rb0.x0 + 16#64) .full rb1.x0 ∗
        ptsTo rb1.x0 .full bs ∗
        ptsToUninit (rb1.x0 + 24#64) 24 ∗
        block rb1.x0 (max 48 1) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (max 48 1))
             (slotsAvail - Mallocng.Pure.mallocSlotsCost (max 48 1)))
      (postR := LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗
        (∃ₛ phys' slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost 48 ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost 48 ≤ slots'⌝ ∗
          heap phys' slots'))
      hsp0 (by omega) rfl (by bv_omega) (trunc8_mov_w19 rb0.x1) hrest2 ?_ ?_
    · rw [show rb1.x0 + 23#64 = (rb1.x0 + 22#64) + 1#64 by bv_omega,
          show (80 + remStack - 80 : Nat) = remStack by omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 48#64 by bv_omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 32#64 by bv_omega]
      unfold PushBackFrame ptsToU64; sep_frame
    · refine Entails.trans (by sep_perm :
          _ ⊢ ⌜rb1.x0 ≠ 0#64 ∧ rb1.x0.toNat % 16 = 0 ∧
                rb1.x0.toNat + max 48 1 ≤ USER_VA_LIMIT ∧
                rb1.x0.toNat + max 48 1 ≤ 18446744073709551616⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hne_new, _, hva_new, _⟩ => ?_
      rw [show rb1.x0 + 22#64 + 1#64 = rb1.x0 + 23#64 by bv_omega,
          show (49#64 : BitVec 64) = (BitVec.ofNat 64 48 ||| 1#64) by decide,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) + 1#64 = BitVec.ofNat 64 (22 + 1) by decide]
      have hpack := libcxxStringAt_long_push_back (block := block)
        (strPtr := rb0.x0) (bs := bs) (cap := 48) (dataPtr := rb1.x0)
        (rb0.x1.truncate 8) (by decide) (by omega) (by omega) hne_new (by simpa using hva_new)
      refine Entails.trans ?_ (bupd_intro _)
      have hw :
          heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
               (slotsAvail - Mallocng.Pure.mallocSlotsCost 48) ⊢
          (∃ₛ phys' slots',
            ⌜physAvail - Mallocng.Pure.mallocPhysCost 48 ≤ phys' ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost 48 ≤ slots'⌝ ∗
            heap phys' slots') := by
        refine Entails.trans ?_ (sepExists_intro _ (physAvail - Mallocng.Pure.mallocPhysCost 48))
        refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
        exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)
      refine Entails.trans ?_ (sepConj_mono hpack hw)
      simp only [hlen]; sep_frame
  · exfalso
    rw [sso22_word0_lsb_false hlen] at htbz
    cases htbz

/-- Long growth path (`bs.length + 1 = cap`): allocates `newCap = pushBackGrowCap bs.length`
    via `_Znwm`, copies `bs` via `memmove`, frees old buffer via `_ZdlPvm`, and writes `c` + NUL. -/
private theorem push_back_long_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hfull : bs.length + 1 = cap)
    (hreq : pushBackGrowCap bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length) ≤ slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (freeBlockBudgetSpec heap block dataPtr cap
        (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
        deleteStack)) :
    let newCap := pushBackGrowCap bs.length
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr std_1_basic_string_push_backAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗
        (∃ₛ phys' slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
          heap phys' slots')) := by
  intro newCap remStack
  have hnew_le : newStack ≤ 80 + remStack - 80 := by
    have hmax : newStack ≤ Nat.max newStack deleteStack := Nat.le_max_left newStack deleteStack
    unfold remStack; omega
  have hdel_le : deleteStack ≤ 80 + remStack - 80 := by
    have hmax : deleteStack ≤ Nat.max newStack deleteStack := Nat.le_max_right newStack deleteStack
    unfold remStack; omega
  refine Reaches.dupl_pers ?_
  sep_apply hcode
  unfold LibcxxStringLongAt
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
            dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗ ctx ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun ⟨heven, hcap, _hlen_lt, hne, hva⟩ => ?_
  have hlen_ge22 : 22 ≤ bs.length := by omega
  have hcap_va : cap ≤ USER_VA_LIMIT := by omega
  have hcap_small : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hcap_va; omega
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hnewCap_mod2 : newCap % 2 = 0 := pushBackGrowCap_mod2 bs.length
  have hnewCap_ge48 : 48 ≤ newCap := pushBackGrowCap_ge_48 hlen_ge22
  have hnewCap_gt : bs.length + 1 < newCap := pushBackGrowCap_gt_succ hlen_ge22
  have hnewCap_lt64 : newCap < 2 ^ 64 := by unfold newCap pushBackGrowCap; omega
  have hnewCap_max1 : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    simp only [BitVec.toNat_ofNat]; omega
  have hreq' : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    rw [hnewCap_max1]; exact hreq
  have hphys' : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
    rw [hnewCap_max1]; exact hphys
  have hslots' : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
    rw [hnewCap_max1]; exact hslots
  simp only [hfull, Nat.sub_self, ptsToUninit_zero]
  sym_stack_alloc 80
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps 9
  sym_branch htag
  · sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps 4
    sym_branch hne_cap
    · exfalso
      simp only [bne_iff_ne, ne_eq] at hne_cap
      rw [long_word0_and_mask heven] at hne_cap
      exact hne_cap (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    sym_steps 1
    sym_branch hcmn
    · exfalso
      rw [long_word0_and_mask heven] at hcmn
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hcmn; omega
    sym_steps 21
    have hnewCap_eq := long_grow_cap_bv heven hcap hcap_va hfull
    rw [hnewCap_eq]
    have hcap_sub1 :
        ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64 =
          BitVec.ofNat 64 bs.length := by
      rw [long_word0_and_mask heven]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    sym_call hnew
    revert rb_ret hcs; intro rb1 hcs1
    rw [hnewCap_max1]
    sym_steps 5
    have hsplit_old : ptsTo dataPtr .full (bs ++ [0#8]) =
        (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) := by
      rw [ptsTo_append (by simp; omega)]; rfl
    sep_rw [hsplit_old]
    have hsplit_new := uninit_split_push_back (ptr := rb1.x0) (len := bs.length) (newCap := newCap)
      (by omega) (by omega)
    sep_rw [hsplit_new]
    refine Reaches_ptsToUninit_va_bound (by omega) fun hva_new_len => ?_
    have h64_new_len : rb1.x0.toNat + bs.length ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    have hx21_1 : rb1.x21 = BitVec.ofNat 64 bs.length := by rw [hcs1.x21_eq, hcap_sub1]
    have hx26_1 : rb1.x26 = BitVec.ofNat 64 cap ||| 1#64 := hcs1.x26_eq
    have hsrc_64 : dataPtr.toNat + bs.length ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    have hlsb_cap : (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by simp
    rw [hcap_sub1, hlsb_cap]
    simp only [↓reduceIte]
    have hlen_bv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp only [BitVec.toNat_ofNat]; omega
    sym_call hmemmove
    revert rb_ret hcs; intro rb2 hcs2
    sym_branch
    sym_steps 2
    sep_apply long_full_buf_to_uninit hfull hva
    sym_call hdel
    revert rb_ret hcs; intro rb3 hcs3
    sym_steps 6
    have hrest3 : PushBackSavedRest rb0
        { rb3 with
          x8 := BitVec.ofNat 64 bs.length + 1#64,
          x19 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))),
          x20 := rb0.x0, x21 := BitVec.ofNat 64 bs.length,
          x22 := rb1.x0,
          x23 := (BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64,
          x24 := BitVec.ofNat 64 newCap, x25 := dataPtr,
          x26 := BitVec.ofNat 64 cap ||| 1#64,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } :=
      ⟨rfl, rfl,
       hcs3.d8_eq.trans (hcs2.d8_eq.trans hcs1.d8_eq),
       hcs3.d9_eq.trans (hcs2.d9_eq.trans hcs1.d9_eq),
       hcs3.d10_eq.trans (hcs2.d10_eq.trans hcs1.d10_eq),
       hcs3.d11_eq.trans (hcs2.d11_eq.trans hcs1.d11_eq),
       hcs3.d12_eq.trans (hcs2.d12_eq.trans hcs1.d12_eq),
       hcs3.d13_eq.trans (hcs2.d13_eq.trans hcs1.d13_eq),
       hcs3.d14_eq.trans (hcs2.d14_eq.trans hcs1.d14_eq),
       hcs3.d15_eq.trans (hcs2.d15_eq.trans hcs1.d15_eq)⟩
    refine push_back_epilogue_ok
      (rb0 := rb0)
      (dst := rb1.x0 + BitVec.ofNat 64 bs.length)
      (remStack := remStack)
      (R := ⌜rb1.x0 ≠ 0#64 ∧ rb1.x0.toNat % 16 = 0 ∧
          rb1.x0.toNat + newCap ≤ USER_VA_LIMIT ∧ rb1.x0.toNat + newCap ≤ 18446744073709551616⌝ ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
        ptsToU64 (rb0.x0 + 16#64) .full rb1.x0 ∗
        ptsTo rb1.x0 .full bs ∗
        ptsToUninit (rb1.x0 + BitVec.ofNat 64 (bs.length + 2)) (newCap - (bs.length + 2)) ∗
        block rb1.x0 newCap ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
             (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
      (postR := LibcxxStringAt block rb0.x0 (bs ++ [rb0.x1.truncate 8]) ∗
        (∃ₛ phys' slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
          heap phys' slots'))
      hsp0 (by omega) rfl rfl (trunc8_mov_w19 rb0.x1) hrest3 ?_ ?_
    · rw [show rb1.x0 + BitVec.ofNat 64 (bs.length + 1) =
            (rb1.x0 + BitVec.ofNat 64 bs.length) + 1#64 by bv_omega,
          show (80 + remStack - 80 : Nat) = remStack by omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 48#64 by bv_omega,
          show rb0.sp - 80#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 32#64 by bv_omega]
      unfold PushBackFrame ptsToU64; sep_frame
    · refine Entails.trans (by sep_perm :
          _ ⊢ ⌜rb1.x0 ≠ 0#64 ∧ rb1.x0.toNat % 16 = 0 ∧
                rb1.x0.toNat + newCap ≤ USER_VA_LIMIT ∧ rb1.x0.toNat + newCap ≤ 18446744073709551616⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hne_new, _, hva_new, _⟩ => ?_
      rw [show (rb1.x0 + BitVec.ofNat 64 bs.length) + 1#64 =
            rb1.x0 + BitVec.ofNat 64 (bs.length + 1) by bv_omega,
          show BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) by bv_omega]
      have hpack := libcxxStringAt_long_push_back (block := block)
        (strPtr := rb0.x0) (bs := bs) (cap := newCap) (dataPtr := rb1.x0)
        (rb0.x1.truncate 8) hnewCap_mod2 (by omega) hnewCap_gt hne_new hva_new
      refine Entails.trans ?_ (bupd_intro _)
      have hw :
          heap (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
               (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap) ⊢
          (∃ₛ phys' slots',
            ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
            heap phys' slots') := by
        refine Entails.trans ?_
          (sepExists_intro _ (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap))
        refine Entails.trans ?_
          (sepExists_intro _ (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        exact pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ (Entails.refl _)
      refine Entails.trans ?_ (sepConj_mono hpack hw)
      sep_frame
  · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at htag; cases htag

/-! ## 4. Public `AbiCallOk` Theorems -/

/-- Zero-callee in-place `AbiCallOk` proof for `std_1_basic_string_push_backAtom`. -/
theorem libcxx_string_push_back_inplace_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackInplaceSpec block bs) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [libcxxStringPushBackInplaceSpec, LibcxxStringHasRoomAt]
  have hctx_drop :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 80 ∗
        ((⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap dataPtr))) ⊢
      (((⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs) ∨ₛ
        (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
          ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap dataPtr)) ∗
       (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + 0))) := by
    sep_frame; exact hcode
  refine Reaches.mono_pre hctx_drop ?_
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · refine Reaches.mono_pre (by sep_perm) ?_
    refine Reaches.pure_left fun hlt => ?_
    refine Reaches.mono_pre (by sep_perm :
        (LibcxxStringSsoAt rb0.x0 bs ∗
         CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + 0)) ⊢
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + 0) ∗
         LibcxxStringSsoAt rb0.x0 bs ∗ emp)) ?_
    refine Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
        refine sepExists_mono fun rb' => ?_; sep_frame)
      (push_back_sso_fast_ok (block := block) (R := emp) (postR := emp)
        hsp0 hlt (bupd_intro emp))
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun dataPtr => ?_
    refine Reaches.mono_pre (by sep_perm) ?_
    refine Reaches.pure_left fun hroom => ?_
    refine Reaches.mono_pre (by sep_perm :
        (LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗
         CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + 0)) ⊢
        (CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + 0) ∗
         LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗ emp)) ?_
    refine Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
        refine sepExists_mono fun rb' => ?_; sep_frame)
      (push_back_long_fast_ok (block := block) (R := emp) (postR := emp)
        hsp0 hroom (bupd_intro emp))

/-- Zero-callee in-place `AbiCallOk` proof for `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
theorem libcxx_string_push_back_inplace_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackInplaceSpec block bs) :=
  hsym ▸ libcxx_string_push_back_inplace_atom_ok block bs hcode

/-- Full fast + growth `AbiCallOk` proof for `std_1_basic_string_push_backAtom` (76 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memmove`. -/
theorem libcxx_string_push_back_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [libcxxStringPushBackSpec]
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜22 ≤ bs.length →
            pushBackGrowCap bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length) ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length) ≤ slotsAvail⌝ ∗
        (LibcxxStringAt block rb0.x0 bs ∗
         ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
         heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun hbudget => ?_
  have hheap_keep :
      heap physAvail slotsAvail ⊢
        |==> (∃ₛ phys' slots',
          ⌜(if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length)
            else physAvail) ≤ phys' ∧
           (if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length)
            else slotsAvail) ≤ slots'⌝ ∗
          heap phys' slots') := by
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨?_, ?_⟩ (Entails.refl _)
    · split <;> omega
    · split <;> omega
  have hsplit_str :
      (LibcxxStringAt block rb0.x0 bs ∗
        ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
        heap physAvail slotsAvail) ⊢
      ((LibcxxStringSsoAt rb0.x0 bs ∗
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
          heap physAvail slotsAvail) ∨ₛ
       ((∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
          heap physAvail slotsAvail)) := by
    rw [← sepOr_sepConj_left]; exact Entails.refl _
  refine Reaches.mono_pre hsplit_str ?_
  refine Reaches.or_left ?_ ?_
  · by_cases hlt : bs.length < 22
    · refine Reaches.mono_pre ?_ (push_back_sso_fast_ok (block := block) hsp0 hlt hheap_keep)
      sep_frame; exact hcode
    · have hsso_dup : LibcxxStringSsoAt rb0.x0 bs ⊢ ⌜bs.length ≤ 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs := by
        unfold LibcxxStringSsoAt
        refine pure_sepConj_elim_left fun hle => ?_
        exact pure_sepConj_intro_left hle (pure_sepConj_intro_left hle (Entails.refl _))
      refine Reaches.mono_pre (Entails.trans (sepConj_mono hsso_dup (Entails.refl _)) (by sep_perm :
          (⌜bs.length ≤ 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs) ∗
            ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
            heap physAvail slotsAvail ⊢
          ⌜bs.length ≤ 22⌝ ∗
            ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
            LibcxxStringSsoAt rb0.x0 bs ∗ heap physAvail slotsAvail)) ?_
      refine Reaches.pure_left fun hle => ?_
      have hlen22 : bs.length = 22 := by omega
      have ⟨hreq, hphys, hslots⟩ := hbudget (by omega)
      have hge22 : 22 ≤ bs.length := by omega
      have hcap22 : pushBackGrowCap bs.length = 48 := by rw [hlen22]; exact pushBackGrowCap_22
      rw [hcap22] at hreq hphys hslots
      simp only [hge22, ↓reduceIte, hcap22]
      exact push_back_sso_grow_ok hsp0 hlen22 hreq hphys hslots hcode hven_new hven_memmove hnew hmemmove
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun dataPtr => ?_
    by_cases hroom : bs.length + 1 < cap
    · refine Reaches.mono_pre ?_ (push_back_long_fast_ok (block := block) (dataPtr := dataPtr) hsp0 hroom hheap_keep)
      sep_frame; exact hcode
    · have hlong_dup :
          LibcxxStringLongAt block rb0.x0 bs cap dataPtr ⊢
            ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
            LibcxxStringLongAt block rb0.x0 bs cap dataPtr := by
        unfold LibcxxStringLongAt
        refine pure_sepConj_elim_left fun hinv => ?_
        exact pure_sepConj_intro_left hinv (pure_sepConj_intro_left hinv (Entails.refl _))
      refine Reaches.mono_pre (Entails.trans (sepConj_mono hlong_dup (Entails.refl _)) (by sep_perm :
          (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
            LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
            ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
            heap physAvail slotsAvail ⊢
          ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
            dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
            ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
            LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗ heap physAvail slotsAvail)) ?_
      refine Reaches.pure_left fun hinv => ?_
      have hfull : bs.length + 1 = cap := by omega
      have hge22 : 22 ≤ bs.length := by omega
      have ⟨hreq, hphys, hslots⟩ := hbudget hge22
      simp only [hge22, ↓reduceIte]
      exact push_back_long_grow_ok hsp0 hfull hreq hphys hslots hcode hven_new hven_memmove
        hven_del hnew hmemmove (hfull ▸ hdel dataPtr)

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc"]
theorem libcxx_string_push_back_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_push_back_atom_ok heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

end VerifiedLibraries.Libcxx

end
