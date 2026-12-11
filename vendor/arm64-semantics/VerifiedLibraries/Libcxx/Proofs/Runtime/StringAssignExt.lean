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
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.SymExec.Stepper
import ProofLib.SymExec.InvFrame
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::__assign_external(const char*, size_t)` Proof

Machine-code `AbiCallOk` proofs for `string_std_1_basic_string_assign_externalAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`,
73 insns):
- Fast path (`newBs.length ≤ oldCap` in SSO or Long): copies `newBs` in place via `memmove`,
  updates length and NUL terminator, returns `this` with zero heap allocation.
- Slow growth path (`oldCap < newBs.length`): allocates `newCap = alignAllocSize (max newLen (2 * oldCap))`
  via `_Znwm`, copies `newBs` via `memcpy`, writes NUL terminator, frees any previous Long buffer
  via `_ZdlPvm`, installs the new Long header, and returns `this`.
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust

/-! ## 1. Public Budget Guard & Internal Helpers -/

/-- Allocation budget guard for `basic_string<char>::__assign_external(const char*, size_t)`:
    whenever `newLen > 22` (the only case that can take the heap-growth path), every candidate
    allocation capacity `c ≤ Pure.alignAllocSize (2 * newLen)` fits within `MAX_MALLOC_REQ`
    and the available physical-memory and slot budgets. -/
@[expose] def libcxxStringAssignExtGuard (newLen physAvail slotsAvail : Nat) : Prop :=
  22 < newLen →
    ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newLen) →
      c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail

/-- Any SSO-length string (`newLen ≤ 22`) satisfies `libcxxStringAssignExtGuard` vacuously
    because both SSO (`cap = 22`) and Long (`cap - 1 ≥ 23`) take the zero-allocation fast path. -/
theorem libcxxStringAssignExtGuard_of_sso {newLen physAvail slotsAvail : Nat}
    (hle : newLen ≤ 22) :
    libcxxStringAssignExtGuard newLen physAvail slotsAvail := by
  intro hgt; omega

private def assignExtGrowCap (oldCap newLen : Nat) : Nat :=
  Pure.alignAllocSize (max newLen (2 * oldCap))

private theorem assignExtGrowCap_eq_alignUp8 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    assignExtGrowCap oldCap newLen = ((max newLen (2 * oldCap)) / 8 + 1) * 8 := by
  unfold assignExtGrowCap Pure.alignAllocSize Pure.alignUp8
  have hm : 44 ≤ max newLen (2 * oldCap) := by omega
  have hne : ((max newLen (2 * oldCap) + 1 + 7) / 8) * 8 ≠ 24 := by omega
  simp only [hne, ↓reduceIte]
  omega

private theorem assignExtGrowCap_ge_48 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    48 ≤ assignExtGrowCap oldCap newLen := by
  rw [assignExtGrowCap_eq_alignUp8 hold]; omega

private theorem assignExtGrowCap_even (oldCap newLen : Nat) :
    assignExtGrowCap oldCap newLen % 2 = 0 :=
  Pure.alignAllocSize_even _

private theorem assignExtGrowCap_gt_newLen (oldCap newLen : Nat) :
    newLen < assignExtGrowCap oldCap newLen := by
  have h := Pure.alignAllocSize_ge (max newLen (2 * oldCap))
  unfold assignExtGrowCap; omega

private theorem assignExtGrowCap_le_bound {oldCap newLen : Nat}
    (hold : 22 ≤ oldCap) (hlt : oldCap < newLen) :
    assignExtGrowCap oldCap newLen ≤ Pure.alignAllocSize (2 * newLen) := by
  rw [assignExtGrowCap_eq_alignUp8 hold]
  unfold Pure.alignAllocSize Pure.alignUp8
  have hne : ((2 * newLen + 1 + 7) / 8) * 8 ≠ 24 := by omega
  simp only [hne, ↓reduceIte]
  omega

private theorem ctx_dup_code {ctx A : SepProp} [SepPersistent ctx] (h : ctx ⊢ A) :
    ctx ⊢ (A ∗ ctx) := by
  have hd : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.refl _
  exact Entails.trans hd (sepConj_mono_left ctx h)

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_1_comm (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  have h := bv64_add_ofNat_assoc a 1 n
  rw [Nat.add_comm] at h
  exact h

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hnot : (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 := by decide
  rw [hnot]
  have heq : x &&& ~~~7#64 = BitVec.ofNat 64 ((x.toNat / 8) * 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    match i with
    | 0 => simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    | 1 => simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    | 2 => simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    | k + 3 =>
      have h7 : Nat.testBit 7 (k + 3) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 8 ≤ 2 ^ (k + 3) := by
          have : 2 ^ (k + 3) = 2 ^ k * 8 := by rw [Nat.pow_add]
          have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        have : 7 / 2 ^ (k + 3) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      rw [h7, Bool.not_false, Bool.and_true]
      have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hdiv : ((x.toNat / 8) * 8) / 2 ^ (k + 3) = x.toNat / 2 ^ (k + 3) := by
        rw [hpow, Nat.mul_comm (x.toNat / 8) 8, Nat.mul_div_mul_left _ _ (by omega),
          Nat.div_div_eq_div_mul]
      rw [BitVec.getLsbD_eq_getElem (h := hi), BitVec.getElem_eq_testBit_toNat]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem sso_lsl1_byte {n : BitVec 64} (hle : n.toNat ≤ 22) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 n) <<< 1))) =
      BitVec.ofNat 8 (n.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h1 : (n.toNat % 2 ^ 32 % 2 ^ 64) <<< (1 % 64) = n.toNat * 2 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [h1]
  omega

private theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full a xs)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  rw [← haddr, ← ptsToUninit_add (by omega : xs.length + m ≤ 2 ^ 64), hsum]
  exact Entails.refl _

private theorem u8_to_uninit1 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 :=
  ptsTo_uninit_of_full addr [b]

private theorem u64_to_uninit8 (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using
    ptsTo_uninit_of_full addr (Arm64.leBytes64 v)

private theorem u64_pair_to_uninit16 (addr w0 w1 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) ⊢
      |==> ptsToUninit addr 16 := by
  refine Entails.trans (sepConj_mono (u64_to_uninit8 addr w0) (u64_to_uninit8 (addr + 8#64) w1)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  rw [← ptsToUninit_add (by omega : 8 + 8 ≤ 2 ^ 64)]
  exact Entails.refl _

private theorem long_buf_to_uninit {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length < cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap :=
  ptsTo_merge_uninit (by simp) (by simp; omega) (user_va_le_2_64 (by omega))

private theorem uninit_split_assign {ptr : BitVec 64} {len cap : Nat}
    (hlen : len < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr len ∗
       ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h1 : ptsToUninit ptr cap =
      (ptsToUninit ptr len ∗ ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len)) := by
    have := ptsToUninit_add (addr := ptr) (m := len) (n := cap - len) (by omega)
    rw [show len + (cap - len) = cap from by omega] at this
    exact this
  have h2 : ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len) =
      (ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
    have := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 len)
      (m := 1) (n := cap - (len + 1)) (by omega)
    rw [show 1 + (cap - (len + 1)) = cap - len from by omega,
      bv64_add_ofNat_assoc] at this
    exact this
  rw [h1, h2]

private def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoBytes24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoBytes24 bs slack).length = 24 := by
  unfold ssoBytes24; simp; omega

private theorem ssoBytes24_byte0 {bs slack : List (BitVec 8)} :
    (ssoBytes24 bs slack)[0]'(by simp [ssoBytes24]) = BitVec.ofNat 8 (bs.length * 2) := by
  simp [ssoBytes24]

private theorem ssoBytes24_word0_byte0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    BitVec.extractLsb' 0 8 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) =
      BitVec.ofNat 8 (bs.length * 2) := by
  have hlen24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoBytes24 bs slack) (off := 0) (by omega)
  have h0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0))[0]? =
      some (BitVec.ofNat 8 (bs.length * 2)) := by
    rw [h]; simp [ssoBytes24]
  have h1 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0))[0]? =
      some (BitVec.extractLsb' 0 8 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)) := by
    simp [Arm64.leBytes64]
  exact Option.some.inj (h1.symm.trans h0)

private theorem ssoBytes24_word0_lsb_false {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).getLsbD 0 = false := by
  have hlen24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have h := Pure.isLongWord_word64OfBytesLE (bs := ssoBytes24 bs slack) (by omega)
  rw [Pure.isLongWord_eq_getLsbD, ssoBytes24_byte0, Pure.isLongTag_eq_getLsbD] at h
  rw [h]
  exact sso_tag_byte_getLsbD0 hlen

private theorem ssoBytes24_ptsTo_eq (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo strPtr .full (ssoBytes24 bs slack) =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
  unfold ssoBytes24 ptsToU8
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton]
  have ha1 : strPtr + BitVec.ofNat 64 (1 + bs.length) =
      strPtr + BitVec.ofNat 64 (bs.length + 1) := by rw [Nat.add_comm]
  have ha2 : strPtr + BitVec.ofNat 64 (1 + bs.length + 1) =
      strPtr + BitVec.ofNat 64 (bs.length + 2) := by
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [ha1, ha2]
  sep_perm

private theorem ssoBytes24_split_words (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo strPtr .full (ssoBytes24 bs slack) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) ∗
       ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) := by
  let xs := ssoBytes24 bs slack
  have hlen24 : xs.length = 24 := ssoBytes24_length hlen hslack
  have hsplit : xs = xs.take 8 ++ ((xs.drop 8).take 8 ++ xs.drop 16) := by
    have h1 : xs = xs.take 8 ++ xs.drop 8 := (List.take_append_drop 8 xs).symm
    have h2 : xs.drop 8 = (xs.drop 8).take 8 ++ xs.drop 16 := by
      have := (List.take_append_drop 8 (xs.drop 8)).symm
      rw [List.drop_drop] at this
      exact this
    exact h1.trans (congrArg (xs.take 8 ++ ·) h2)
  have hw0 : Arm64.leBytes64 (Arm64.word64OfBytesLE xs 0) = xs.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) (by omega)
  have hw2 : Arm64.leBytes64 (Arm64.word64OfBytesLE xs 16) = xs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 16) (by omega)
    have hlen_d : (xs.drop 16).length = 8 := by simp [hlen24]
    rw [List.take_of_length_le (by omega)] at h
    exact h
  have ht0 : (xs.take 8).length = 8 := by simp [hlen24]
  have ht1 : ((xs.drop 8).take 8).length = 8 := by simp [hlen24]
  have ht2 : (xs.drop 16).length = 8 := by simp [hlen24]
  have hgoal : ptsTo strPtr .full (xs.take 8 ++ ((xs.drop 8).take 8 ++ xs.drop 16)) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE xs 0) ∗
       ptsTo (strPtr + 8#64) .full ((xs.drop 8).take 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE xs 16)) := by
    rw [ptsTo_append (by simp [ht0, ht1, ht2]),
        ptsTo_append (by simp [ht1, ht2]),
        ht0, ht1, bv64_add_ofNat_assoc]
    simp only [ptsToU64, hw0, hw2]
  rw [← hsplit] at hgoal
  exact hgoal

private theorem sso_tail23_to_uninit (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail ∗
     ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) ⊢
      |==> ptsToUninit (strPtr + 1#64) 23 := by
  have hlen24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have hl1 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail.length = 7 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl2 : (((ssoBytes24 bs slack).drop 8).take 8).length = 8 := by simp [hlen24]
  have h1 : ptsTo (strPtr + 1#64) .full
        (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail ⊢
      |==> ptsToUninit (strPtr + 1#64) 7 := by
    simpa [hl1] using ptsTo_uninit_of_full (strPtr + 1#64)
      (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail
  have h2 : ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ⊢
      |==> ptsToUninit (strPtr + 8#64) 8 := by
    simpa [hl2] using ptsTo_uninit_of_full (strPtr + 8#64) (((ssoBytes24 bs slack).drop 8).take 8)
  have h3 : ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) ⊢
      |==> ptsToUninit (strPtr + 16#64) 8 := u64_to_uninit8 _ _
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  have hm1 : ptsToUninit (strPtr + 8#64) 16 =
      (ptsToUninit (strPtr + 8#64) 8 ∗ ptsToUninit (strPtr + 16#64) 8) := by
    have := ptsToUninit_add (addr := strPtr + 8#64) (m := 8) (n := 8) (by omega)
    rw [bv64_add_ofNat_assoc] at this
    exact this
  have hm2 : ptsToUninit (strPtr + 1#64) 23 =
      (ptsToUninit (strPtr + 1#64) 7 ∗ ptsToUninit (strPtr + 8#64) 16) := by
    have := ptsToUninit_add (addr := strPtr + 1#64) (m := 7) (n := 16) (by omega)
    rw [bv64_add_ofNat_assoc] at this
    exact this
  rw [← hm1, ← hm2]
  exact Entails.refl _

private theorem sso_hdr24_to_uninit16_8 (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail ∗
     ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) ⊢
      |==> (ptsToUninit strPtr 16 ∗ ptsToUninit (strPtr + 16#64) 8) := by
  have hlen24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have hl1 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail.length = 7 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl2 : (((ssoBytes24 bs slack).drop 8).take 8).length = 8 := by simp [hlen24]
  have h0 : ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ⊢ |==> ptsToUninit strPtr 1 :=
    u8_to_uninit1 _ _
  have h1 : ptsTo (strPtr + 1#64) .full
        (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail ⊢
      |==> ptsToUninit (strPtr + 1#64) 7 := by
    simpa [hl1] using ptsTo_uninit_of_full (strPtr + 1#64)
      (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail
  have h2 : ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ⊢
      |==> ptsToUninit (strPtr + 8#64) 8 := by
    simpa [hl2] using ptsTo_uninit_of_full (strPtr + 8#64) (((ssoBytes24 bs slack).drop 8).take 8)
  have h3 : ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) ⊢
      |==> ptsToUninit (strPtr + 16#64) 8 := u64_to_uninit8 _ _
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono ?_
  have hm1 : ptsToUninit strPtr 8 = (ptsToUninit strPtr 1 ∗ ptsToUninit (strPtr + 1#64) 7) :=
    ptsToUninit_add (addr := strPtr) (m := 1) (n := 7) (by omega)
  have hm2 : ptsToUninit strPtr 16 = (ptsToUninit strPtr 8 ∗ ptsToUninit (strPtr + 8#64) 8) :=
    ptsToUninit_add (addr := strPtr) (m := 8) (n := 8) (by omega)
  rw [hm2, hm1]
  sep_perm

private theorem stp_u64_pair_split (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp [ptsToU64, AtomSep.Pure.leBytes64_length]

private theorem assign_ext_grow_cap_bv {oldCap newLen : Nat}
    (hold : 22 ≤ oldCap) (hold_va : oldCap < USER_VA_LIMIT)
    (hlt : oldCap < newLen) (hlen_va : newLen ≤ USER_VA_LIMIT) :
    let x8 : BitVec 64 := BitVec.ofNat 64 oldCap
    let x20 : BitVec 64 := BitVec.ofNat 64 newLen
    let chosen : BitVec 64 := if decide ((x8 <<< 1) < x20) = true then x20 else (x8 <<< 1)
    let raw : BitVec 64 :=
      if decide (9223372036854775795#64 < x8) = true then 18446744073709551608#64
      else (chosen &&& 18446744073709551608#64) + 8#64
    (if (raw == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else raw) =
      BitVec.ofNat 64 (assignExtGrowCap oldCap newLen) := by
  dsimp only
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hx8_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx20_toNat : (BitVec.ofNat 64 newLen).toNat = newLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdbl_toNat : ((BitVec.ofNat 64 oldCap) <<< 1).toNat = 2 * oldCap := by
    rw [BitVec.toNat_shiftLeft, hx8_toNat, Nat.shiftLeft_eq]
    have hpow : (2 : Nat) ^ (1 % 64) = 2 := by decide
    rw [hpow, Nat.mod_eq_of_lt (by omega)]
    omega
  have hlt_x8 : decide (9223372036854775795#64 < BitVec.ofNat 64 oldCap) = false := by
    rw [decide_eq_false_iff_not, BitVec.lt_def, hx8_toNat]
    simp; omega
  simp only [hlt_x8, Bool.false_eq_true, ↓reduceIte]
  let chosen : BitVec 64 :=
    if decide (((BitVec.ofNat 64 oldCap) <<< 1) < BitVec.ofNat 64 newLen) = true then
      BitVec.ofNat 64 newLen
    else (BitVec.ofNat 64 oldCap) <<< 1
  have hchosen_toNat : chosen.toNat = max newLen (2 * oldCap) := by
    show (if decide (((BitVec.ofNat 64 oldCap) <<< 1) < BitVec.ofNat 64 newLen) = true then
      BitVec.ofNat 64 newLen
    else (BitVec.ofNat 64 oldCap) <<< 1).toNat = max newLen (2 * oldCap)
    by_cases hcmp : 2 * oldCap < newLen
    · have htrue : decide (((BitVec.ofNat 64 oldCap) <<< 1) < BitVec.ofNat 64 newLen) = true := by
        rw [decide_eq_true_eq, BitVec.lt_def, hdbl_toNat, hx20_toNat]; exact hcmp
      simp only [htrue, ↓reduceIte, hx20_toNat]; omega
    · have hfalse : decide (((BitVec.ofNat 64 oldCap) <<< 1) < BitVec.ofNat 64 newLen) = false := by
        rw [decide_eq_false_iff_not, BitVec.lt_def, hdbl_toNat, hx20_toNat]; exact hcmp
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hdbl_toNat]; omega
  have hand_toNat : (chosen &&& 18446744073709551608#64).toNat =
      (max newLen (2 * oldCap) / 8) * 8 := by
    have hmask : (18446744073709551608#64 : BitVec 64) = 0xfffffffffffffff8#64 := by decide
    rw [hmask, bv64_and_not7_toNat, hchosen_toNat]
  have hraw_toNat : ((chosen &&& 18446744073709551608#64) + 8#64).toNat =
      ((max newLen (2 * oldCap)) / 8 + 1) * 8 := by
    rw [BitVec.toNat_add, hand_toNat]
    simp only [BitVec.toNat_ofNat]
    have hlt64 : (max newLen (2 * oldCap) / 8) * 8 + 8 % 2 ^ 64 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  have hne24 : (((chosen &&& 18446744073709551608#64) + 8#64) == 24#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h := congrArg BitVec.toNat heq
    rw [hraw_toNat] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  show (if (((chosen &&& 18446744073709551608#64) + 8#64) == 24#64) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 26#64)
    else (chosen &&& 18446744073709551608#64) + 8#64) =
    BitVec.ofNat 64 (assignExtGrowCap oldCap newLen)
  simp only [hne24, Bool.false_eq_true, ↓reduceIte]
  rw [assignExtGrowCap_eq_alignUp8 hold]
  apply BitVec.eq_of_toNat_eq
  rw [hraw_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem heap_pack_exists {heap : Nat → Nat → SepProp} (p s : Nat) :
    heap p s ⊢ (∃ₛ phys' slots', heap phys' slots') :=
  Entails.trans (sepExists_intro (fun slots' => heap p slots') s)
    (sepExists_intro (fun phys' => ∃ₛ slots', heap phys' slots') p)

/-! ## 2. Shared Epilogue & Four Execution Paths -/

private def AssignExtSavedRest (rb0 rb : MachineRegs) : Prop :=
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- Saved 80-byte callee-saved register frame laid down by the `__assign_external` prologue. -/
private def AssignExtFrame (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 80#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 64#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

/-- Shared epilogue (`+0x104..+0x11c`): moves `x19` (`this`) to `x0`, restores all 5 callee-saved
    register pairs, frees the 80-byte stack frame, and returns. -/
private theorem assign_ext_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {remStack : Nat} {Rest postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 80 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 80#64)
    (hx19 : rb.x19 = rb0.x0)
    (hrest : AssignExtSavedRest rb0 rb)
    (hrest_pre : Rest ⊢ |==> (AssignExtFrame rb0 ∗ StackBelow (rb0.sp - 80#64) remStack ∗ postR)) :
    Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id + 0x104#64)
      (CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ regsOwn rb ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗ ⌜rb'.x0 = rb0.x0⌝ ∗ postR) := by
  have hpull : (CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ regsOwn rb ∗ Rest) ⊢
      (CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ regsOwn rb) ∗ Rest := by
    sep_perm
  refine Reaches.bupd_in_pre hpull hrest_pre ?_
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ regsOwn rb ∗
    AssignExtFrame rb0 ∗ StackBelow (rb0.sp - 80#64) remStack ∗ postR) (by sep_perm) ?_
  unfold AssignExtFrame
  have hsp_align : rb.sp.toNat % 16 = 0 := by
    rw [hsp_cur, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  sym_steps to 0x11c
  have hsp_back : rb.sp + 80#64 = rb0.sp := by rw [hsp_cur]; bv_solve
  rw [hsp_back]
  sym_stack_free
  rcases hrest with ⟨hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_ret

/-- SSO fast path (`oldBs` in SSO, `newBs.length ≤ 22`): steps `+0x00..+0x40 -> +0xd0..+0x100 -> epilogue`. -/
private theorem assign_ext_sso_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {rb0 : MachineRegs} {oldBs newBs : List (BitVec 8)} {remStack : Nat} {R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx2 : rb0.x2 = BitVec.ofNat 64 newBs.length)
    (hnew_le : newBs.length ≤ 22)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hR : R ⊢ |==> postR) :
    Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringSsoAt rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗ postR) := by
  unfold LibcxxStringSsoAt
  refine Reaches.mono_pre (P' := ⌜oldBs.length ≤ 22⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
     ptsTo (rb0.x0 + 1#64) .full oldBs ∗
     ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
     ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
     ptsTo rb0.x1 dq newBs ∗ R)) (by sep_perm) ?_
  apply Reaches.pure_left
  intro hold_le
  refine Reaches.mono_pre (P' := ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
     ptsTo (rb0.x0 + 1#64) .full oldBs ∗
     ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
     ptsTo rb0.x1 dq newBs ∗ R)) (by sep_perm) ?_
  apply Reaches.materialize_uninit
  intro slack hslack
  refine Reaches.mono_pre (P' := ptsTo rb0.x0 .full (ssoBytes24 oldBs slack) ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ ptsTo rb0.x1 dq newBs ∗ R))
    (by rw [ssoBytes24_ptsTo_eq rb0.x0 hold_le hslack]; sep_perm) ?_
  apply Reaches_ptsTo_va_bound (by intro h; have := ssoBytes24_length hold_le hslack; simp [h] at this)
  intro hstr_va
  rw [ssoBytes24_length hold_le hslack] at hstr_va
  have hstep_main : rb0.x1.toNat + newBs.length ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
        (ptsTo rb0.x0 .full (ssoBytes24 oldBs slack) ∗
         (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ ptsTo rb0.x1 dq newBs ∗ R))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
          ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗ postR) := by
    intro hsrc64
    let w0 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 0
    have hw0_b0 : BitVec.extractLsb' 0 8 w0 = BitVec.ofNat 8 (oldBs.length * 2) :=
      ssoBytes24_word0_byte0 hold_le hslack
    have hw0_lsb : w0.getLsbD 0 = false := ssoBytes24_word0_lsb_false hold_le hslack
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
      StackBelow rb0.sp (80 + remStack) ∗
      ptsToU64 rb0.x0 .full w0 ∗
      ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
      ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16) ∗
      ptsTo rb0.x1 dq newBs ∗ R) ?_ ?_
    · rw [ssoBytes24_split_words rb0.x0 hold_le hslack]
      have hp1 : (ptsToU64 rb0.x0 .full w0 ∗
          ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
          ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16)) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ ptsTo rb0.x1 dq newBs ∗ R) ⊢
          ctx ∗
          (ptsToU64 rb0.x0 .full w0 ∗
           ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
           ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16) ∗
           regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ ptsTo rb0.x1 dq newBs ∗ R) := by
        sep_perm
      refine Entails.trans hp1 ?_
      refine Entails.trans (sepConj_mono_left _ (ctx_dup_code hcode)) ?_
      sep_perm
    sym_stack_alloc 80
    stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
    sym_steps to 0x0c
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full w0]
    rw [hw0_b0]
    sym_steps to 0x40
    sym_branch hbr
    · sym_steps to 0xe4
      have hreclaim :
          (ptsTo (rb0.x0 + 1#64) .full (Arm64.leBytes64 w0).tail ∗
           ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
           ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16)) ⊢
          |==> (ptsToUninit (rb0.x0 + 1#64) newBs.length ∗
                ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 newBs.length) 1 ∗
                ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 (newBs.length + 1)) (22 - newBs.length)) := by
        refine Entails.trans (sso_tail23_to_uninit rb0.x0 hold_le hslack) ?_
        rw [uninit_split_assign (ptr := rb0.x0 + 1#64) (len := newBs.length) (cap := 23)
          (by omega) (by omega), show 23 - (newBs.length + 1) = 22 - newBs.length from by omega]
        exact Entails.refl _
      sym_bupd hreclaim
      have hdst64 : (rb0.x0 + 1#64).toNat + newBs.length ≤ 2 ^ 64 := by
        have h1 : (rb0.x0 + 1#64).toNat = rb0.x0.toNat + 1 := by
          rw [BitVec.toNat_add]; simp; unfold USER_VA_LIMIT at hstr_va; omega
        unfold USER_VA_LIMIT at hstr_va; omega
      have hx2_toNat : rb0.x2.toNat = newBs.length := by
        rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hmemmove
      sym_steps to 0xec
      sym_branch hbr2
      · exfalso
        have : (BitVec.ofNat 8 (oldBs.length * 2)).getLsbD 0 = false := sso_tag_byte_getLsbD0 hold_le
        bv_solve
      · rw [← hx2]
        sym_steps to 0x104
        refine assign_ext_epilogue_ok hsp0 (by omega) rfl rfl
          ⟨rfl, rfl, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
           hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩ ?_
        have hpack_sso :
            (ptsToU8 rb0.x0 .full
              (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) <<< 1)))) ∗
             ptsTo (rb0.x0 + 1#64) .full newBs ∗
             ptsToU8 (rb0.x0 + 1#64 + rb0.x2) .full 0#8 ∗
             ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 (newBs.length + 1)) (22 - newBs.length)) ⊢
            LibcxxStringAt block rb0.x0 newBs := by
          rw [sso_lsl1_byte (by omega), hx2_toNat, hx2, bv64_add_1_comm, bv64_add_1_comm]
          refine Entails.trans ?_ (libcxxStringAt_of_sso block rb0.x0 newBs)
          unfold LibcxxStringSsoAt
          exact Entails.trans (assert_pure_left (pure_intro hnew_le)) (by sep_perm)
        unfold AssignExtFrame
        refine Entails.trans ?_ (bupd_mono (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hpack_sso))))
        sep_frame; exact Entails.trans (sepConj_elim_right ctx R) hR
    · exfalso
      have hx2_toNat : rb0.x2.toNat = newBs.length := by
        rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlsb : (BitVec.ofNat 8 (oldBs.length * 2)).getLsbD 0 = false :=
        sso_tag_byte_getLsbD0 hold_le
      bv_solve
  by_cases hne : newBs = []
  · apply hstep_main
    subst hne; simp; exact Nat.le_of_lt rb0.x1.isLt
  · refine Reaches.mono_pre (P' := ptsTo rb0.x1 dq newBs ∗
      (ptsTo rb0.x0 .full (ssoBytes24 oldBs slack) ∗
       ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ R)) (by sep_perm) ?_
    apply Reaches_ptsTo_va_bound hne
    intro hsrc_va_lim
    refine Reaches.mono_pre (P' := ptsTo rb0.x0 .full (ssoBytes24 oldBs slack) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗ ptsTo rb0.x1 dq newBs ∗ R))
      (by sep_perm) ?_
    exact hstep_main (user_va_le_2_64 hsrc_va_lim)

/-- Long fast path (`oldBs` in Long with `cap`, `newBs.length < cap`):
    steps `+0x00..+0x40 -> +0xd0..+0x100 -> epilogue`. -/
private theorem assign_ext_long_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {rb0 : MachineRegs} {oldBs newBs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    {remStack : Nat} {R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx2 : rb0.x2 = BitVec.ofNat 64 newBs.length)
    (hnew_lt : newBs.length < cap)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hR : R ⊢ |==> postR) :
    Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr ∗ ptsTo rb0.x1 dq newBs ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗ postR) := by
  unfold LibcxxStringLongAt
  refine Reaches.mono_pre (P' :=
    ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ oldBs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
     ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
     block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ R)) (by sep_perm) ?_
  apply Reaches.pure_left
  rintro ⟨heven, hcap24, hold_lt, hdata_ne, hdata_va⟩
  have hstep_main : rb0.x1.toNat + newBs.length ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
        (CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
         StackBelow rb0.sp (80 + remStack) ∗
         ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
         ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
         block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
          ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗ postR) := by
    intro hsrc64
    have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hcap64 : cap < 2 ^ 64 := by omega
    have hnew64 : newBs.length < 2 ^ 64 := by omega
    have hx2_toNat : rb0.x2.toNat = newBs.length := by
      rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew64]
    have hcap_lsb : (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by simp
    sym_stack_alloc 80
    stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
    sym_steps to 0x0c
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps to 0x40
    sym_branch hbr
    · sym_steps to 0xe4
      have hreclaim :
          (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ⊢
          |==> (ptsToUninit dataPtr newBs.length ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1))) := by
        refine Entails.trans (long_buf_to_uninit hold_lt hdata_va) ?_
        rw [uninit_split_assign hnew_lt (user_va_le_2_64 (by omega))]
        exact Entails.refl _
      sym_bupd hreclaim
      sym_call hmemmove
      sym_steps to 0xec
      sym_branch hbr2
      · rw [← hx2]
        sym_steps to 0x104
        refine assign_ext_epilogue_ok hsp0 (by omega) rfl rfl
          ⟨rfl, rfl, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
           hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩ ?_
        have hpack_long :
            (ptsToU8 rb0.x0 .full (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 cap ||| 1#64)) ∗
             ptsTo (rb0.x0 + 1#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)).tail ∗
             ptsToU64 (rb0.x0 + 8#64) .full rb0.x2 ∗
             ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
             ptsTo dataPtr .full newBs ∗
             ptsToU8 (dataPtr + rb0.x2) .full 0#8 ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) ∗
             block dataPtr cap) ⊢
            LibcxxStringAt block rb0.x0 newBs := by
          rw [← sepConj_assoc, ← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64), hx2]
          have hcat : (ptsTo dataPtr .full newBs ∗
              ptsToU8 (dataPtr + BitVec.ofNat 64 newBs.length) .full 0#8) =
              ptsTo dataPtr .full (newBs ++ [0#8]) := by
            unfold ptsToU8
            exact (ptsTo_append (addr := dataPtr) (dq := .full) (bs1 := newBs) (bs2 := [0#8])
              (by simp; omega)).symm
          refine Entails.trans ?_ (libcxxStringAt_of_long block rb0.x0 newBs cap dataPtr)
          refine Entails.trans ?_ (libcxxStringLongAt_of_alloc heven hcap24 hnew_lt hdata_ne hdata_va)
          rw [← hcat]; sep_perm
        unfold AssignExtFrame
        refine Entails.trans ?_ (bupd_mono (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hpack_long))))
        sep_frame; exact Entails.trans (sepConj_elim_right ctx R) hR
      · exfalso
        have hlsb : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by simp
        bv_solve
    · exfalso
      have hmask : ((BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 cap :=
        long_capWord_mask heven
      have hlsb : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by simp
      bv_solve
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
    StackBelow rb0.sp (80 + remStack) ∗
    ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
    ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
    ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
    ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
    ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
    block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ R) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (ctx_dup_code hcode)) ?_; sep_perm
  by_cases hne : newBs = []
  · apply hstep_main
    subst hne; simp; exact Nat.le_of_lt rb0.x1.isLt
  · refine Reaches.mono_pre (P' := ptsTo rb0.x1 dq newBs ∗
      (CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
       StackBelow rb0.sp (80 + remStack) ∗
       ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
       block dataPtr cap ∗ R)) (by sep_perm) ?_
    apply Reaches_ptsTo_va_bound hne
    intro hsrc_va_lim
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
      StackBelow rb0.sp (80 + remStack) ∗
      ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
      ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
      block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ R) (by sep_perm) ?_
    exact hstep_main (user_va_le_2_64 hsrc_va_lim)

/-- SSO slow growth path (`oldBs` in SSO, `22 < newBs.length`): allocates via `_Znwm`, copies
    `newBs` via `memcpy`, writes NUL, skips `_ZdlPvm` (`tbz w26, #0`), installs Long header. -/
private theorem assign_ext_sso_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {rb0 : MachineRegs} {oldBs newBs : List (BitVec 8)}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx2 : rb0.x2 = BitVec.ofNat 64 newBs.length)
    (hnew_gt : 22 < newBs.length)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs)) :
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringSsoAt rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗
        (∃ₛ phys' slots', heap phys' slots')) := by
  intro remStack
  unfold LibcxxStringSsoAt
  refine Reaches.mono_pre (P' := ⌜oldBs.length ≤ 22⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
     ptsTo (rb0.x0 + 1#64) .full oldBs ∗
     ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
     ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
     ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  apply Reaches.pure_left
  intro hold_le
  refine Reaches.mono_pre (P' := ptsTo rb0.x1 dq newBs ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
     ptsTo (rb0.x0 + 1#64) .full oldBs ∗
     ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
     ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
     heap physAvail slotsAvail)) (by sep_perm) ?_
  apply Reaches_ptsTo_va_bound (by intro h; simp [h] at hnew_gt)
  intro hsrc_va
  refine Reaches.mono_pre
    (P' := ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
       ptsTo (rb0.x0 + 1#64) .full oldBs ∗
       ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
       ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) ?_
  apply Reaches.materialize_uninit
  intro slack hslack
  let w0 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 0
  have hw0_b0 : BitVec.extractLsb' 0 8 w0 = BitVec.ofNat 8 (oldBs.length * 2) :=
    ssoBytes24_word0_byte0 hold_le hslack
  have hw0_lsb : w0.getLsbD 0 = false := ssoBytes24_word0_lsb_false hold_le hslack
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnew_va : newBs.length ≤ USER_VA_LIMIT := by omega
  have hsrc64 : rb0.x1.toNat + newBs.length ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
  have hx2_toNat : rb0.x2.toNat = newBs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let newCap := assignExtGrowCap 22 newBs.length
  have hnewCap_ge48 : 48 ≤ newCap := assignExtGrowCap_ge_48 (by omega)
  have hnewCap_even : newCap % 2 = 0 := assignExtGrowCap_even 22 newBs.length
  have hnewCap_gt : newBs.length < newCap := assignExtGrowCap_gt_newLen 22 newBs.length
  have hnewCap_le : newCap ≤ Pure.alignAllocSize (2 * newBs.length) :=
    assignExtGrowCap_le_bound (by omega) hnew_gt
  obtain ⟨hnewCap_req, hnewCap_phys, hnewCap_slots⟩ := hguard hnew_gt newCap hnewCap_le
  have hnewCap_lt64 : newCap < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hnewCap_req; omega
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
    StackBelow rb0.sp (80 + remStack) ∗
    ptsToU64 rb0.x0 .full w0 ∗
    ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
    ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16) ∗
    ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) ?_ ?_
  · have hcomb : (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) =
        (ptsToU64 rb0.x0 .full w0 ∗
         ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
         ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16)) := by
      rw [← ssoBytes24_ptsTo_eq rb0.x0 hold_le hslack, ssoBytes24_split_words rb0.x0 hold_le hslack]
    have hp1 : (ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack ∗
        ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
        ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) ⊢
        (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full oldBs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
         ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) := by sep_perm
    refine Entails.trans hp1 ?_
    rw [hcomb]
    have hp2 : (ptsToU64 rb0.x0 .full w0 ∗
        ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
        ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16)) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) ⊢
        ctx ∗
        (ptsToU64 rb0.x0 .full w0 ∗
         ptsTo (rb0.x0 + 8#64) .full (((ssoBytes24 oldBs slack).drop 8).take 8) ∗
         ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16) ∗
         regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) := by sep_perm
    refine Entails.trans hp2 ?_
    refine Entails.trans (sepConj_mono_left _ (ctx_dup_code hcode)) ?_
    sep_perm
  sym_stack_alloc 80
  stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
  sym_steps to 0x0c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full w0]
  rw [hw0_b0]
  sym_steps to 0x40
  sym_branch hbr1
  · exfalso
    have hlsb : (BitVec.ofNat 8 (oldBs.length * 2)).getLsbD 0 = false :=
      sso_tag_byte_getLsbD0 hold_le
    bv_solve
  · sym_steps to 0x48
    sym_branch hbr2
    · exfalso; bv_solve
    · sym_steps to 0x94
      have h22 : BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = BitVec.ofNat 64 22 := by decide
      have hcap_bv := assign_ext_grow_cap_bv (oldCap := 22) (newLen := newBs.length)
        (by omega) (by omega) hnew_gt hnew_va
      simp only [h22, hx2]
      rw [hcap_bv]
      have hcap_new : newStack ≤ 80 + remStack - 80 := by
        dsimp [remStack]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
      have hnewCap_max : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCap_lt64]; omega
      have hnewCap_req' : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
        rw [hnewCap_max]; exact hnewCap_req
      have hnewCap_phys' : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
        rw [hnewCap_max]; exact hnewCap_phys
      have hnewCap_slots' : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
        rw [hnewCap_max]; exact hnewCap_slots
      sym_call hnew
      have hcs_new := hcs
      let newPtr := rb_ret.x0
      rw [hnewCap_max]
      refine Reaches.mono_pre (P' :=
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) ?_
      apply Reaches.pure_left
      rintro ⟨hnew_ne, _, hnew_va_ptr, hnew_64_ptr⟩
      sym_steps to 0xa8
      -- Split newly allocated `ptsToUninit newPtr newCap` for `memcpy` + NUL + slack
      sep_rw [uninit_split_assign hnewCap_gt (by omega)]
      have hnew_bv_toNat : (BitVec.ofNat 64 newBs.length).toNat = newBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnew_dst64 : newPtr.toNat + (BitVec.ofNat 64 newBs.length).toNat ≤ 2 ^ 64 := by omega
      sym_call hmemcpy
      have hcs_cp := hcs
      rw [← hx2]
      sym_steps to 0xb0
      sym_branch hbr3
      sym_bupd (sso_hdr24_to_uninit16_8 rb0.x0 hold_le hslack)
      sym_steps to 0x104
      refine assign_ext_epilogue_ok hsp0 (by omega) rfl rfl
        ⟨rfl, rfl, hcs_cp.d8_eq.trans hcs_new.d8_eq, hcs_cp.d9_eq.trans hcs_new.d9_eq,
         hcs_cp.d10_eq.trans hcs_new.d10_eq, hcs_cp.d11_eq.trans hcs_new.d11_eq,
         hcs_cp.d12_eq.trans hcs_new.d12_eq, hcs_cp.d13_eq.trans hcs_new.d13_eq,
         hcs_cp.d14_eq.trans hcs_new.d14_eq, hcs_cp.d15_eq.trans hcs_new.d15_eq⟩ ?_
      -- Pack new Long string + existential heap
      unfold AssignExtFrame
      sep_rw [stp_u64_pair_split rb0.x0]
      have hpack_long :
          (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (rb0.x0 + 8#64) .full rb0.x2 ∗
           ptsTo (rb0.x0 + 16#64) .full (Arm64.leBytes64 newPtr) ∗
           ptsTo newPtr .full newBs ∗
           ptsTo (newPtr + rb0.x2) .full [BitVec.truncate 8 0#64] ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
           block newPtr newCap) ⊢
          LibcxxStringAt block rb0.x0 newBs := by
        rw [hx2]
        have hcat : (ptsTo newPtr .full newBs ∗
            ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [BitVec.truncate 8 0#64]) =
            ptsTo newPtr .full (newBs ++ [0#8]) := by
          have hz : BitVec.truncate 8 0#64 = 0#8 := rfl
          rw [hz]
          exact (ptsTo_append (addr := newPtr) (dq := .full) (bs1 := newBs) (bs2 := [0#8])
            (by simp; omega)).symm
        refine Entails.trans ?_ (libcxxStringAt_of_long block rb0.x0 newBs newCap newPtr)
        refine Entails.trans ?_ (libcxxStringLongAt_of_alloc hnewCap_even (by omega) hnewCap_gt hnew_ne hnew_va_ptr)
        rw [← hcat]; unfold ptsToU64; sep_perm
      refine Entails.trans ?_ (bupd_intro _)
      sep_frame
      have hsplit_post :
          (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (rb0.x0 + 8#64) .full rb0.x2 ∗
           ptsTo (rb0.x0 + 16#64) .full (Arm64.leBytes64 newPtr) ∗
           ptsTo (newPtr + rb0.x2) .full [BitVec.truncate 8 0#64] ∗
           ctx ∗ ptsTo newPtr .full newBs ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
           block newPtr newCap ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
             (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)) ⊢
          (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (rb0.x0 + 8#64) .full rb0.x2 ∗
           ptsTo (rb0.x0 + 16#64) .full (Arm64.leBytes64 newPtr) ∗
           ptsTo newPtr .full newBs ∗
           ptsTo (newPtr + rb0.x2) .full [BitVec.truncate 8 0#64] ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
           block newPtr newCap) ∗
          (ctx ∗ heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)) := by sep_perm
      exact Entails.trans hsplit_post
        (sepConj_mono hpack_long (Entails.trans (sepConj_elim_right ctx _) (heap_pack_exists _ _)))

/-- Long slow growth path (`oldBs` in Long with `cap`, `cap ≤ newBs.length`): allocates via `_Znwm`,
    copies `newBs` via `memcpy`, writes NUL, frees old buffer via `_ZdlPvm`, installs Long header. -/
private theorem assign_ext_long_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {rb0 : MachineRegs} {oldBs newBs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx2 : rb0.x2 = BitVec.ofNat 64 newBs.length)
    (hcap_le : cap ≤ newBs.length)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack)) :
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
       LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr ∗
       ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + remStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 newBs ∗ ptsTo rb0.x1 dq newBs ∗
        (∃ₛ phys' slots', heap phys' slots')) := by
  intro remStack
  unfold LibcxxStringLongAt
  refine Reaches.mono_pre (P' :=
    ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ oldBs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
     ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
     block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  apply Reaches.pure_left
  rintro ⟨heven, hcap24, hold_lt, hdata_ne, hdata_va⟩
  have hnew_gt : 22 < newBs.length := by omega
  refine Reaches.mono_pre (P' := ptsTo rb0.x1 dq newBs ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
     ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
     ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
     block dataPtr cap ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  apply Reaches_ptsTo_va_bound (by intro h; simp [h] at hnew_gt)
  intro hsrc_va
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnew_va : newBs.length ≤ USER_VA_LIMIT := by omega
  have hsrc64 : rb0.x1.toNat + newBs.length ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
  have hcap64 : cap < 2 ^ 64 := by omega
  have hx2_toNat : rb0.x2.toNat = newBs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_lsb : (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by simp
  have hcap_mask : ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) =
      BitVec.ofNat 64 cap := by
    have hff : (18446744073709551614#64 : BitVec 64) = 0xfffffffffffffffe#64 := by decide
    rw [hff]; exact long_capWord_mask heven
  have hcap_sub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hcap64]; omega)]
    simp [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)]
  let newCap := assignExtGrowCap (cap - 1) newBs.length
  have hnewCap_ge48 : 48 ≤ newCap := assignExtGrowCap_ge_48 (by omega)
  have hnewCap_even : newCap % 2 = 0 := assignExtGrowCap_even (cap - 1) newBs.length
  have hnewCap_gt : newBs.length < newCap := assignExtGrowCap_gt_newLen (cap - 1) newBs.length
  have hnewCap_le : newCap ≤ Pure.alignAllocSize (2 * newBs.length) :=
    assignExtGrowCap_le_bound (by omega) (by omega)
  obtain ⟨hnewCap_req, hnewCap_phys, hnewCap_slots⟩ := hguard hnew_gt newCap hnewCap_le
  have hnewCap_lt64 : newCap < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hnewCap_req; omega
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl ∗ ctx ∗ regsOwn rb0 ∗
    StackBelow rb0.sp (80 + remStack) ∗
    ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
    ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
    ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
    ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
    ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
    block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) ?_ ?_
  · have hp : (ptsTo rb0.x1 dq newBs ∗
        ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗ heap physAvail slotsAvail) ⊢
        ctx ∗
        (regsOwn rb0 ∗ StackBelow rb0.sp (80 + remStack) ∗
         ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
         ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
         block dataPtr cap ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail) := by sep_perm
    refine Entails.trans hp ?_
    refine Entails.trans (sepConj_mono_left _ (ctx_dup_code hcode)) ?_
    sep_perm
  sym_stack_alloc 80
  stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
  sym_steps to 0x0c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x40
  sym_branch hbr1
  · exfalso
    have hlsb : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by simp
    bv_solve
  · sym_steps to 0x48
    sym_branch hbr2
    · exfalso; bv_solve
    · sym_steps to 0x94
      have hcap_bv := assign_ext_grow_cap_bv (oldCap := cap - 1) (newLen := newBs.length)
        (by omega) (by omega) (by omega) hnew_va
      simp only [hcap_mask, hcap_sub1, hx2]
      rw [hcap_bv]
      have hcap_new : newStack ≤ 80 + remStack - 80 := by
        dsimp [remStack]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
      have hcap_del : deleteStack ≤ 80 + remStack - 80 := by
        dsimp [remStack]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _
      have hnewCap_max : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCap_lt64]; omega
      have hnewCap_req' : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
        rw [hnewCap_max]; exact hnewCap_req
      have hnewCap_phys' : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
        rw [hnewCap_max]; exact hnewCap_phys
      have hnewCap_slots' : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
        rw [hnewCap_max]; exact hnewCap_slots
      sym_call hnew
      have hcs_new := hcs
      let newPtr := rb_ret.x0
      rw [hnewCap_max]
      refine Reaches.mono_pre (P' :=
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) ?_
      apply Reaches.pure_left
      rintro ⟨hnew_ne, _, hnew_va_ptr, hnew_64_ptr⟩
      sym_steps to 0xa8
      sep_rw [uninit_split_assign hnewCap_gt (by omega)]
      have hnew_bv_toNat : (BitVec.ofNat 64 newBs.length).toNat = newBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnew_dst64 : newPtr.toNat + (BitVec.ofNat 64 newBs.length).toNat ≤ 2 ^ 64 := by omega
      sym_call hmemcpy
      have hcs_cp := hcs
      rw [← hx2]
      sym_steps to 0xb0
      have hlsb32 : (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by
        rw [BitVec.truncate, BitVec.getLsbD_setWidth]; simp
      sym_branch hbr3
      sym_steps to 0xbc
      sym_bupd (long_buf_to_uninit hold_lt hdata_va)
      sym_call (hdel dataPtr cap
        (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
      have hcs_del := hcs
      -- Recombine word 0 + word 1 into `ptsToUninit rb0.x0 16` for `0xc8: stp x8, x20, [x19]`
      sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
      sym_bupd (u64_pair_to_uninit16 rb0.x0 (BitVec.ofNat 64 cap ||| 1#64) (BitVec.ofNat 64 oldBs.length))
      sym_steps to 0x104
      refine assign_ext_epilogue_ok hsp0 (by omega) rfl rfl
        ⟨rfl, rfl,
         hcs_del.d8_eq.trans (hcs_cp.d8_eq.trans hcs_new.d8_eq),
         hcs_del.d9_eq.trans (hcs_cp.d9_eq.trans hcs_new.d9_eq),
         hcs_del.d10_eq.trans (hcs_cp.d10_eq.trans hcs_new.d10_eq),
         hcs_del.d11_eq.trans (hcs_cp.d11_eq.trans hcs_new.d11_eq),
         hcs_del.d12_eq.trans (hcs_cp.d12_eq.trans hcs_new.d12_eq),
         hcs_del.d13_eq.trans (hcs_cp.d13_eq.trans hcs_new.d13_eq),
         hcs_del.d14_eq.trans (hcs_cp.d14_eq.trans hcs_new.d14_eq),
         hcs_del.d15_eq.trans (hcs_cp.d15_eq.trans hcs_new.d15_eq)⟩ ?_
      unfold AssignExtFrame
      sep_rw [stp_u64_pair_split rb0.x0]
      have hpack_long :
          (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (rb0.x0 + 8#64) .full rb0.x2 ∗
           ptsToU64 (rb0.x0 + 16#64) .full newPtr ∗
           ptsTo newPtr .full newBs ∗
           ptsTo (newPtr + rb0.x2) .full [BitVec.truncate 8 0#64] ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
           block newPtr newCap) ⊢
          LibcxxStringAt block rb0.x0 newBs := by
        rw [hx2]
        have hcat : (ptsTo newPtr .full newBs ∗
            ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [BitVec.truncate 8 0#64]) =
            ptsTo newPtr .full (newBs ++ [0#8]) := by
          have hz : BitVec.truncate 8 0#64 = 0#8 := rfl
          rw [hz]
          exact (ptsTo_append (addr := newPtr) (dq := .full) (bs1 := newBs) (bs2 := [0#8])
            (by simp; omega)).symm
        refine Entails.trans ?_ (libcxxStringAt_of_long block rb0.x0 newBs newCap newPtr)
        refine Entails.trans ?_ (libcxxStringLongAt_of_alloc hnewCap_even (by omega) hnewCap_gt hnew_ne hnew_va_ptr)
        rw [← hcat]; sep_perm
      refine Entails.trans ?_ (bupd_intro _)
      sep_frame
      refine Entails.trans ?_
        (sepConj_mono hpack_long
          (Entails.trans (sepConj_elim_right ctx _)
            (heap_pack_exists
              (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))))
      sep_perm

/-! ## 3. Public `AbiCallOk` Theorems -/

/-- Full fast + growth `AbiCallOk` proof for `string_std_1_basic_string_assign_externalAtom`
    (`basic_string<char>::__assign_external(const char*, size_t)`, 73 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memcpy` / `memmove`. -/
theorem libcxx_string_assign_external_ptr_len_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [libcxxStringAssignExternalPtrLenSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
     LibcxxStringAt block rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) ?_
  apply Reaches.pure_left
  intro hx2
  unfold LibcxxStringAt
  sym_split_or
  · refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb0 ∗
      StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
      LibcxxStringSsoAt rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)
      (by sep_perm) ?_
    by_cases hle : newBs.length ≤ 22
    · exact assign_ext_sso_fast_ok hsp0 hx2 hle hcode hven_memmove hmemmove
        (Entails.trans (heap_pack_exists physAvail slotsAvail) (bupd_intro _))
    · exact assign_ext_sso_grow_ok hsp0 hx2 (by omega) hguard hcode hven_new hven_memcpy hnew hmemcpy
  · rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro cap
    rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro dataPtr
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb0 ∗
      StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
      LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr ∗ ptsTo rb0.x1 dq newBs ∗
      heap physAvail slotsAvail) (by sep_perm) ?_
    by_cases hlt : newBs.length < cap
    · exact assign_ext_long_fast_ok hsp0 hx2 hlt hcode hven_memmove hmemmove
        (Entails.trans (heap_pack_exists physAvail slotsAvail) (bupd_intro _))
    · exact assign_ext_long_grow_ok hsp0 hx2 (by omega) hguard hcode hven_new hven_memcpy hven_del
        hnew hmemcpy hdel

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm"]
theorem libcxx_string_assign_external_ptr_len_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_assign_external_ptr_len_atom_ok
    heap block dq oldBs newBs physAvail slotsAvail newStack deleteStack
    hguard hcode hven_new hven_memcpy hven_del hven_memmove hnew hmemcpy hmemmove hdel

end VerifiedLibraries.Libcxx

end
