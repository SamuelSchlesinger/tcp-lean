/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.InvFrame
import ProofLib.SymExec.Stepper

/-!
# LLVM `libc++` `std::__1::basic_string<char>::append(size_t count, char c)` Proof

Machine-code `AbiCallOk` proof over abstract `pl : LinkPlacement` for
`std_1_basic_string_appendAtom` (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`,
87 insns), covering all paths:
- `count = 0` immediate no-op return (`this`);
- SSO in-place fill (`bs.length + count ≤ 22`) via `memset`;
- Long in-place fill (`bs.length + count < cap`) via `memset`;
- SSO-to-Long growth (`_Znwm` → conditional `memmove` → Long header → `memset`);
- Long-to-Long growth (`_Znwm` → conditional `memmove` → `_ZdlPvm` → Long header → `memset`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Growth Budget Guard & Return-Value Specification -/

/-- Sufficient heap-budget guard for `std::__1::basic_string<char>::append(count, c)` that works
    uniformly across SSO and Long strings without exposing internal capacity `cap`:
    - `count = 0` or `bsLen + count ≤ 22` never allocates;
    - otherwise, any grown capacity `c ≤ alignAllocSize (2 * (bsLen + count))` (covering both
      `bsLen + count` and doubled Long capacity `2 * (cap - 1) < 2 * (bsLen + count)`) fits within
      `MAX_MALLOC_REQ` and the available physical-memory and VA-slot budgets. -/
@[expose] def libcxxStringAppendFillGuard (bsLen physAvail slotsAvail : Nat)
    (count : Nat) : Prop :=
  count = 0 ∨
  bsLen + count ≤ 22 ∨
  (Pure.alignAllocSize (2 * (bsLen + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
   ∀ c, c ≤ Pure.alignAllocSize (2 * (bsLen + count)) →
     Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
     Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)

/-- Stronger AAPCS64 contract for `std::__1::basic_string<char>::append(size_t count, char c)`
    that also records the returned `this` pointer (`rb'.x0 = rb.x0`). -/
@[expose] def libcxxStringAppendFillRetSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜countGuard rb.x1.toNat⌝ ∗ LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗
    heapPost

#derive_abi_frames libcxxStringAppendFillRetSpec

/-! ## 2. Internal BitVec, Capacity, & Separation-Logic Helpers -/

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_1_ofNat (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem user_va_lt_two_pow_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n < 2 ^ 64 := by
  unfold USER_VA_LIMIT at h
  omega

private theorem trunc8_mov_w (x : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
           BitVec.zeroExtend 64 (BitVec.truncate 32 x)))) =
      x.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
  omega

private theorem sso_lsl1_trunc8 {n : Nat} :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) <<< 1))) =
      BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private def appendGrowCap (oldCap newLen : Nat) : Nat :=
  Pure.alignAllocSize (max newLen (2 * oldCap))

private theorem appendGrowCap_eq_alignUp8 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    appendGrowCap oldCap newLen = ((max newLen (2 * oldCap)) / 8 + 1) * 8 := by
  unfold appendGrowCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max newLen (2 * oldCap) := by omega
  have hne24 : (max newLen (2 * oldCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right (fun h => absurd h hne24)]
  have hdiv : (max newLen (2 * oldCap) + 1 + 7) / 8 =
      max newLen (2 * oldCap) / 8 + 1 := by omega
  rw [hdiv]

private theorem appendGrowCap_mod2 (oldCap newLen : Nat) :
    appendGrowCap oldCap newLen % 2 = 0 :=
  Pure.alignAllocSize_even _

private theorem appendGrowCap_ge_24 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    24 ≤ appendGrowCap oldCap newLen := by
  rw [appendGrowCap_eq_alignUp8 hold]
  have : 44 ≤ max newLen (2 * oldCap) := by omega
  omega

private theorem appendGrowCap_gt_newLen {oldCap newLen : Nat} :
    newLen < appendGrowCap oldCap newLen := by
  have h := Pure.alignAllocSize_ge (max newLen (2 * oldCap))
  have hle : newLen ≤ max newLen (2 * oldCap) := Nat.le_max_left _ _
  unfold appendGrowCap
  omega

private theorem appendGrowCap_le_bound {oldCap newLen : Nat}
    (hold : 22 ≤ oldCap) (hlt : oldCap < newLen) :
    appendGrowCap oldCap newLen ≤ Pure.alignAllocSize (2 * newLen) := by
  rw [appendGrowCap_eq_alignUp8 hold]
  unfold Pure.alignAllocSize Pure.alignUp8
  have hne24 : (2 * newLen + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right (fun h => absurd h hne24)]
  have hm : max newLen (2 * oldCap) ≤ 2 * newLen := by omega
  omega

private theorem bv64_and_mask8_toNat (x : BitVec 64) :
    (x &&& 18446744073709551608#64).toNat = (x.toNat / 8) * 8 := by
  have hmask : (18446744073709551608#64 : BitVec 64) = ~~~7#64 := rfl
  rw [hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_and, Nat.testBit_and]
  have hnot7 : (~~~7#64 : BitVec 64).toNat = 2 ^ 64 - 8 := rfl
  rw [hnot7]
  by_cases hi64 : i < 64
  · by_cases hi3 : i < 3
    · have h1 : (2 ^ 64 - 8).testBit i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have h2 : ((x.toNat / 8) * 8).testBit i = false := by
        have hmul : (x.toNat / 8) * 8 = (x.toNat / 8) <<< 3 := by
          rw [Nat.shiftLeft_eq]
        rw [hmul, Nat.testBit_shiftLeft]
        simp [show ¬(3 ≤ i) by omega]
      rw [h1, Bool.and_false, h2]
    · have h1 : (2 ^ 64 - 8).testBit i = true := by
        have hsub : 2 ^ 64 - 8 = ((2 ^ 61 - 1) <<< 3) := by decide
        rw [hsub, Nat.testBit_shiftLeft]
        simp only [show 3 ≤ i by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
        simp [show i - 3 < 61 by omega]
      have h2 : ((x.toNat / 8) * 8).testBit i = x.toNat.testBit i := by
        have hmul : (x.toNat / 8) * 8 = (x.toNat / 8) <<< 3 := by
          rw [Nat.shiftLeft_eq]
        rw [hmul, Nat.testBit_shiftLeft]
        simp only [show 3 ≤ i by omega, decide_true, Bool.true_and]
        rw [show (8 : Nat) = 2 ^ 3 by rfl, Nat.testBit_div_two_pow]
        congr 1; omega
      rw [h1, Bool.and_true, h2]
  · have hlt1 : x.toNat < 2 ^ i := by
      have hx := x.isLt
      have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt2 : (x.toNat / 8) * 8 < 2 ^ i := by omega
    rw [Nat.testBit_lt_two_pow hlt1, Bool.false_and, Nat.testBit_lt_two_pow hlt2]

private theorem trunc32_and_ff_lsb (w : BitVec 64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& 1095216660735#64)).getLsbD 0 =
      w.getLsbD 0 := by
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem grow_cap_bv_eval {oldCap newLen : Nat}
    (hold : 22 ≤ oldCap) (hlt : oldCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let oc : BitVec 64 := BitVec.ofNat 64 oldCap
    let nl : BitVec 64 := BitVec.ofNat 64 newLen
    let dbl : BitVec 64 := oc <<< 1
    let pick : BitVec 64 := if decide (dbl < nl) = true then nl else dbl
    let raw : BitVec 64 :=
      if decide (9223372036854775795#64 < oc) = true then 18446744073709551608#64
      else (pick &&& 18446744073709551608#64) + 8#64
    (if (raw == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else raw) =
      BitVec.ofNat 64 (appendGrowCap oldCap newLen) := by
  have hmax_val : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have halign_ge := Pure.alignAllocSize_ge (2 * newLen)
  have hnew_small : 2 * newLen < 2 ^ 40 := by omega
  have hold_small : oldCap < 2 ^ 40 := by omega
  have hm_small : max newLen (2 * oldCap) < 2 ^ 40 := by omega
  have hm_ge : 44 ≤ max newLen (2 * oldCap) := by omega
  dsimp only
  have hdbl : (BitVec.ofNat 64 oldCap <<< 1) = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  rw [hdbl]
  have hpick : (if decide (BitVec.ofNat 64 (2 * oldCap) < BitVec.ofNat 64 newLen) = true
      then BitVec.ofNat 64 newLen else BitVec.ofNat 64 (2 * oldCap)) =
      BitVec.ofNat 64 (max newLen (2 * oldCap)) := by
    by_cases hcmp : 2 * oldCap < newLen
    · have hc : decide (BitVec.ofNat 64 (2 * oldCap) < BitVec.ofNat 64 newLen) = true := by
        simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      simp only [hc, ite_true]
      congr 1; omega
    · have hc : decide (BitVec.ofNat 64 (2 * oldCap) < BitVec.ofNat 64 newLen) = false := by
        simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      simp only [hc, Bool.false_eq_true, ite_false]
      congr 1; omega
  rw [hpick]
  have hraw : ((BitVec.ofNat 64 (max newLen (2 * oldCap)) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (appendGrowCap oldCap newLen) := by
    rw [appendGrowCap_eq_alignUp8 hold]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_and_mask8_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [hraw]
  have hlt_oc : decide (9223372036854775795#64 < BitVec.ofNat 64 oldCap) = false := by
    simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  simp only [hlt_oc, Bool.false_eq_true, ite_false]
  have hne24 : (BitVec.ofNat 64 (appendGrowCap oldCap newLen) == 24#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, appendGrowCap_eq_alignUp8 hold] at ht
    omega
  simp [hne24]

private theorem grow_cap_bv_eval_cond {oc nl : BitVec 64} {oldCap newLen : Nat}
    (hoc : oc = BitVec.ofNat 64 oldCap) (hnl : nl = BitVec.ofNat 64 newLen)
    (hold : 22 ≤ oldCap) (hlt : oldCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let dbl : BitVec 64 := oc <<< 1
    let pick : BitVec 64 := if decide (dbl < nl) = true then nl else dbl
    let raw : BitVec 64 :=
      if decide (9223372036854775795#64 < oc) = true then 18446744073709551608#64
      else (pick &&& 18446744073709551608#64) + 8#64
    (if (raw == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else raw) =
      BitVec.ofNat 64 (appendGrowCap oldCap newLen) := by
  subst hoc hnl
  exact grow_cap_bv_eval hold hlt hmax

private def ssoAll24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoAll24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoAll24 bs slack).length = 24 := by
  simp [ssoAll24]
  omega

private theorem sso_parts_eq_three_u64 {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
  have hall_len : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have hlhs :
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo strPtr .full (ssoAll24 bs slack) := by
    simp only [ssoAll24, ptsToU8]
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 : strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 := rfl
    have h2 : strPtr + BitVec.ofNat 64 (1 + bs.length) = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have h3 : strPtr + BitVec.ofNat 64 (1 + bs.length + 1) =
        strPtr + BitVec.ofNat 64 (bs.length + 2) := by
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1, h2, h3]
    sep_perm
  have hrhs :
      ptsTo strPtr .full (ssoAll24 bs slack) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
    have hsplit : ssoAll24 bs slack =
        Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ++
        Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ++
        Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) := by
      have h0 : Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) =
          (ssoAll24 bs slack).take 8 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
        simp
      have h8 : Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) =
          ((ssoAll24 bs slack).drop 8).take 8 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
      have h16 : Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) =
          ((ssoAll24 bs slack).drop 16).take 8 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
      rw [h0, h8, h16]
      have hd16 : ((ssoAll24 bs slack).drop 16).take 8 = (ssoAll24 bs slack).drop 16 := by
        apply List.take_of_length_le
        simp [hall_len]
      rw [hd16, List.append_assoc]
      have hd8 : ((ssoAll24 bs slack).drop 8).take 8 ++ (ssoAll24 bs slack).drop 16 =
          (ssoAll24 bs slack).drop 8 := by
        have := List.take_append_drop 8 ((ssoAll24 bs slack).drop 8)
        simpa [List.drop_drop] using this
      rw [hd8, List.take_append_drop]
    have hle_len : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := fun _ => rfl
    calc ptsTo strPtr .full (ssoAll24 bs slack)
        = ptsTo strPtr .full
            (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ++
             Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ++
             Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by rw [← hsplit]
      _ = (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
           ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
           ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
          rw [ptsTo_append (by simp [hle_len]), ptsTo_append (by simp [hle_len])]
          simp only [ptsToU64, hle_len, List.length_append]
          have ha8 : BitVec.ofNat 64 8 = 8#64 := rfl
          have ha16 : BitVec.ofNat 64 (8 + 8) = 16#64 := rfl
          rw [ha8, ha16]
          sep_perm
  exact hlhs.trans hrhs

private theorem sso_w0_extract8 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
  have hall_len : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have hle : Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) =
      (ssoAll24 bs slack).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    simp
  have h0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0))[0]'(by simp) =
      ((ssoAll24 bs slack).take 8)[0]'(by simp [hall_len]) := by
    simp [hle]
  have hget : ((ssoAll24 bs slack).take 8)[0]'(by simp [hall_len]) =
      BitVec.ofNat 8 (bs.length * 2) := by
    simp [ssoAll24]
  rw [hget] at h0
  simpa [Arm64.leBytes64] using h0

private theorem sso_w0_lsb_false {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).getLsbD 0 = false := by
  have h8 := sso_w0_extract8 hlen hslack
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD 0) h8
  simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 8 by omega, decide_true,
    Bool.true_and, Nat.add_zero] at hbit
  rw [hbit]
  exact sso_tag_byte_getLsbD0 hlen

private theorem sso_w0_trunc32_lsb_false {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)).getLsbD 0 = false := by
  rw [BitVec.truncate, BitVec.getLsbD_setWidth]
  simpa using sso_w0_lsb_false hlen hslack

private theorem sso_w0_ubfx_1_7 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) >>> 1 &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) = BitVec.ofNat 64 bs.length := by
  have h8 := sso_w0_extract8 hlen hslack
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)).getLsbD i = decide (i < 7) := by
    have hval : Nat.shiftLeft 1 7 - 1 = 2 ^ 7 - 1 := rfl
    rw [hval, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi64]
  rw [hmask]
  by_cases hi : i < 7
  · simp only [hi, decide_true, Bool.and_true]
    have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i + 1)) h8
    simp only [BitVec.getLsbD_extractLsb', show i + 1 < 8 by omega, decide_true,
      Bool.true_and, Nat.zero_add] at hbit
    have hcomm : 1 + i = i + 1 := by omega
    rw [hcomm, hbit]
    simp only [BitVec.getLsbD_ofNat,
      show i + 1 < 8 by omega, decide_true, Bool.true_and,
      hi64, Nat.testBit_succ]
    rw [show bs.length * 2 / 2 = bs.length by omega]
  · simp only [hi, decide_false, Bool.and_false]
    simp only [BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
    have hlt : bs.length < 2 ^ i := by
      have h7 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem long_w0_lsb_true (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by
  simp

private theorem long_w0_trunc32_lsb_true (cap : Nat) :
    (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by
  rw [BitVec.truncate, BitVec.getLsbD_setWidth]
  simp

private theorem long_w0_mask_even {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) = BitVec.ofNat 64 cap := by
  have h := long_capWord_mask heven
  simpa [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 by decide] using h

private theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  have h1 : ptsTo a .full xs ⊢ |==> ptsToUninit a xs.length := ptsTo_uninit_of_full a xs
  have h2 : (ptsTo a .full xs ∗ ptsToUninit b m) ⊢
      |==> (ptsToUninit a xs.length ∗ ptsToUninit b m) :=
    Entails.trans (sepConj_mono h1 (Entails.refl _)) (bupd_frame_r _ _)
  refine h2.trans (bupd_mono ?_)
  subst haddr
  rw [← hsum, ptsToUninit_add (by omega)]
  exact Entails.refl _

private theorem long_inplace_prepare {dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap count : Nat}
    (hpos : 1 ≤ count) (hfit : bs.length + count < cap)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> (ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
              (cap - (bs.length + count + 1))) := by
  have h64 : cap ≤ 2 ^ 64 := by
    have := user_va_lt_two_pow_64 hva
    omega
  rw [ptsTo_append (by simp; omega)]
  have hsplit : ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
      (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
         (cap - (bs.length + count + 1))) := by
    have hrem1 : cap - (bs.length + 1) = (count - 1) + (1 + (cap - (bs.length + count + 1))) := by
      omega
    rw [hrem1, ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
    have ha1 : bs.length + 1 + (count - 1) = bs.length + count := by omega
    rw [ha1]
  rw [hsplit]
  have hmerge :
      (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ⊢
        |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count := by
    apply ptsTo_merge_uninit
    · simp only [List.length_cons, List.length_nil]
      exact bv64_add_ofNat_add dataPtr bs.length 1
    · simp only [List.length_cons, List.length_nil]; omega
    · omega
  have hrearr :
      ((ptsTo dataPtr .full bs ∗
        ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) ∗
       (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
          (cap - (bs.length + count + 1)))) ⊢
      ((ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ∗
       (ptsTo dataPtr .full bs ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
          (cap - (bs.length + count + 1)))) := by sep_perm
  refine hrearr.trans ?_
  refine Entails.trans (sepConj_mono hmerge (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

private theorem sso_inplace_prepare {strPtr : BitVec 64} {bs : List (BitVec 8)} {count : Nat}
    (hpos : 1 ≤ count) (hfit : bs.length + count ≤ 22) :
    (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> (ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) 1 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
              (22 - (bs.length + count))) := by
  have hsplit : ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) =
      (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (count - 1) ∗
       ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) 1 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
         (22 - (bs.length + count))) := by
    have hrem : 22 - bs.length = (count - 1) + (1 + (22 - (bs.length + count))) := by omega
    rw [hrem, ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
    have ha1 : strPtr + BitVec.ofNat 64 (bs.length + 2 + (count - 1)) =
        strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count) := by
      rw [bv64_add_1_ofNat]
      exact congrArg (strPtr + BitVec.ofNat 64 ·) (by omega)
    have ha2 : bs.length + 2 + (count - 1) + 1 = bs.length + count + 2 := by omega
    rw [ha1, ha2]
  rw [hsplit]
  have hmerge :
      (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (count - 1)) ⊢
        |==> ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) count := by
    rw [bv64_add_1_ofNat]
    simp only [ptsToU8]
    apply ptsTo_merge_uninit
    · simp only [List.length_cons, List.length_nil]
      rw [bv64_add_ofNat_add]
    · simp only [List.length_cons, List.length_nil]; omega
    · omega
  have hrearr :
      (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (count - 1) ∗
       ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) 1 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
         (22 - (bs.length + count))) ⊢
      ((ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (count - 1)) ∗
       (ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) 1 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
          (22 - (bs.length + count)))) := by sep_perm
  refine hrearr.trans ?_
  refine Entails.trans (sepConj_mono hmerge (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

private theorem fresh_buf_split {dataPtr : BitVec 64} {sz count newCap : Nat}
    (hfit : sz + count < newCap) (h64 : newCap ≤ 2 ^ 64) :
    ptsToUninit dataPtr newCap =
      (ptsToUninit dataPtr sz ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 sz) count ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (sz + count)) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (sz + count + 1)) (newCap - (sz + count + 1))) := by
  have hsum : newCap = sz + (count + (1 + (newCap - (sz + count + 1)))) := by omega
  calc ptsToUninit dataPtr newCap
      = ptsToUninit dataPtr (sz + (count + (1 + (newCap - (sz + count + 1))))) := by rw [← hsum]
    _ = (ptsToUninit dataPtr sz ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 sz) count ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (sz + count)) 1 ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (sz + count + 1))
           (newCap - (sz + count + 1))) := by
        rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
        rw [bv64_add_ofNat_add, bv64_add_ofNat_add]

private theorem long_tail_repack {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {count cap : Nat} {c : BitVec 8}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hfit : bs.length + count < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + count)) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count c) ∗
     ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + count)) .full [0#8] ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
       (cap - (bs.length + count + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringAt block strPtr (bs ++ List.replicate count c) := by
  have h64 : cap ≤ 2 ^ 64 := by
    have := user_va_lt_two_pow_64 hva
    omega
  have hmerge :
      (ptsTo dataPtr .full bs ∗
       ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count c) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + count)) .full [0#8]) =
      ptsTo dataPtr .full ((bs ++ List.replicate count c) ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    sep_perm
  have hlen : (bs ++ List.replicate count c).length = bs.length + count := by simp
  refine (Entails.trans ?_ (libcxxStringAt_of_long block strPtr _ cap dataPtr))
  refine (Entails.trans ?_ (libcxxStringLongAt_of_alloc heven hcap (by omega) hne hva))
  rw [hlen, ← hmerge]
  sep_perm

private theorem sso_tail_repack (block : BitVec 64 → Nat → SepProp)
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {count : Nat} {c : BitVec 8}
    (hfit : bs.length + count ≤ 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + count) * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsTo (strPtr + BitVec.ofNat 64 (1 + bs.length)) .full (List.replicate count c) ∗
     ptsTo (strPtr + BitVec.ofNat 64 (1 + (bs.length + count))) .full [0#8] ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
       (22 - (bs.length + count))) ⊢
      LibcxxStringAt block strPtr (bs ++ List.replicate count c) := by
  refine (Entails.trans ?_ (libcxxStringAt_of_sso block strPtr _))
  unfold LibcxxStringSsoAt
  have hlen : (bs ++ List.replicate count c).length = bs.length + count := by simp
  have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
      strPtr + BitVec.ofNat 64 (1 + bs.length) := by
    rw [bv64_add_1_ofNat]; exact congrArg (strPtr + BitVec.ofNat 64 ·) (by omega)
  have ha2 : strPtr + BitVec.ofNat 64 (1 + (bs.length + count)) =
      strPtr + BitVec.ofNat 64 (bs.length + count + 1) := by
    exact congrArg (strPtr + BitVec.ofNat 64 ·) (by omega)
  have hmerge :
      (ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (1 + bs.length)) .full (List.replicate count c)) =
      ptsTo (strPtr + 1#64) .full (bs ++ List.replicate count c) := by
    rw [← ha1, ptsTo_append (by simp; omega)]
  rw [hlen, ← hmerge, ha2]
  simp only [ptsToU8]
  have hrearr :
      (ptsTo strPtr .full [BitVec.ofNat 8 ((bs.length + count) * 2)] ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (1 + bs.length)) .full (List.replicate count c) ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 1)) .full [0#8] ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
         (22 - (bs.length + count))) ⊢
      (emp ∗
       (ptsTo strPtr .full [BitVec.ofNat 8 ((bs.length + count) * 2)] ∗
        (ptsTo (strPtr + 1#64) .full bs ∗
         ptsTo (strPtr + BitVec.ofNat 64 (1 + bs.length)) .full (List.replicate count c)) ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 1)) .full [0#8] ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2))
          (22 - (bs.length + count)))) := by sep_perm
  exact hrearr.trans (sepConj_mono (pure_intro hfit) (Entails.refl _))

/-! ## 3. Saved Frame, Epilogue (`0x138`), & Shared Tails (`0x10c`) -/

private theorem heap_to_exists (heap : Nat → Nat → SepProp) (p s : Nat) :
    heap p s ⊢ ∃ₛ phys' slots', heap phys' slots' :=
  Entails.trans (sepExists_intro (fun s' => heap p s') s)
    (sepExists_intro (fun p' => ∃ₛ s', heap p' s') p)

private def savedFrame96 (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 96#64 + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 96#64 + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 96#64 + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 96#64 + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 96#64 + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private theorem epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {stackExtra : Nat} {postBody : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx19 : rb.x19 = rb0.x0)
    (hd8 : BitVec.truncate 64 rb.simd.v8 = BitVec.truncate 64 rb0.simd.v8)
    (hd9 : BitVec.truncate 64 rb.simd.v9 = BitVec.truncate 64 rb0.simd.v9)
    (hd10 : BitVec.truncate 64 rb.simd.v10 = BitVec.truncate 64 rb0.simd.v10)
    (hd11 : BitVec.truncate 64 rb.simd.v11 = BitVec.truncate 64 rb0.simd.v11)
    (hd12 : BitVec.truncate 64 rb.simd.v12 = BitVec.truncate 64 rb0.simd.v12)
    (hd13 : BitVec.truncate 64 rb.simd.v13 = BitVec.truncate 64 rb0.simd.v13)
    (hd14 : BitVec.truncate 64 rb.simd.v14 = BitVec.truncate 64 rb0.simd.v14)
    (hd15 : BitVec.truncate 64 rb.simd.v15 = BitVec.truncate 64 rb0.simd.v15) :
    Reaches onExit (pl.atomAddr std_1_basic_string_appendAtom.id + 0x138#64)
      (ctx ∗ regsOwn rb ∗ savedFrame96 rb0 ∗ StackBelow (rb0.sp - 96#64) stackExtra ∗ postBody)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (96 + stackExtra) ∗
          (⌜rb'.x0 = rb0.x0⌝ ∗ postBody)) := by
  have hrb_eq : rb = { rb with sp := rb0.sp - 96#64, x19 := rb0.x0 } := by
    cases rb; simp only at hx19 hsp; subst hx19 hsp; rfl
  rw [hrb_eq]
  unfold savedFrame96
  sym_steps to 0x154
  sym_stack_free
  sym_ret

private theorem tail_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {bs : List (BitVec 8)}
    {cap stackExtra : Nat} {dataPtr : BitVec 64} {heapPost : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx19 : rb.x19 = rb0.x0)
    (hx20 : rb.x20 = rb0.x1)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length)
    (hx23 : rb.x23 = dataPtr)
    (hx26 : rb.x26 = BitVec.ofNat 64 (bs.length + rb0.x1.toNat))
    (hc : rb.x2.truncate 8 = rb0.x2.truncate 8)
    (hd8 : BitVec.truncate 64 rb.simd.v8 = BitVec.truncate 64 rb0.simd.v8)
    (hd9 : BitVec.truncate 64 rb.simd.v9 = BitVec.truncate 64 rb0.simd.v9)
    (hd10 : BitVec.truncate 64 rb.simd.v10 = BitVec.truncate 64 rb0.simd.v10)
    (hd11 : BitVec.truncate 64 rb.simd.v11 = BitVec.truncate 64 rb0.simd.v11)
    (hd12 : BitVec.truncate 64 rb.simd.v12 = BitVec.truncate 64 rb0.simd.v12)
    (hd13 : BitVec.truncate 64 rb.simd.v13 = BitVec.truncate 64 rb0.simd.v13)
    (hd14 : BitVec.truncate 64 rb.simd.v14 = BitVec.truncate 64 rb0.simd.v14)
    (hd15 : BitVec.truncate 64 rb.simd.v15 = BitVec.truncate 64 rb0.simd.v15)
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hfit : bs.length + rb0.x1.toNat < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr std_1_basic_string_appendAtom.id + 0x10c#64)
      (ctx ∗ regsOwn rb ∗ savedFrame96 rb0 ∗ StackBelow (rb0.sp - 96#64) stackExtra ∗
       ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full bs ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) rb0.x1.toNat ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + rb0.x1.toNat)) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + rb0.x1.toNat + 1))
         (cap - (bs.length + rb0.x1.toNat + 1)) ∗
       block dataPtr cap ∗ heapPost)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (96 + stackExtra) ∗
          (⌜rb'.x0 = rb0.x0⌝ ∗
           LibcxxStringAt block rb0.x0
             (bs ++ List.replicate rb0.x1.toNat (rb0.x2.truncate 8)) ∗
           heapPost)) := by
  have hrb_eq : rb = { rb with
      sp := rb0.sp - 96#64, x19 := rb0.x0, x20 := rb0.x1,
      x21 := BitVec.ofNat 64 bs.length, x23 := dataPtr,
      x26 := BitVec.ofNat 64 (bs.length + rb0.x1.toNat) } := by
    cases rb; simp only at hx19 hx20 hx21 hx23 hx26 hsp
    subst hx19 hx20 hx21 hx23 hx26 hsp; rfl
  rw [hrb_eq]
  have hva64 : (dataPtr + BitVec.ofNat 64 bs.length).toNat + rb0.x1.toNat ≤ 2 ^ 64 := by
    have hlt := user_va_lt_two_pow_64 hva
    have hadd : (dataPtr + BitVec.ofNat 64 bs.length).toNat = dataPtr.toNat + bs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    omega
  sym_steps to 0x118
  sym_call hmemset
  sym_open_inv as ⟨_⟩
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x120
  sym_branch hbr
  · sym_steps to 0x138
    sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    rw [trunc8_mov_w, hc, show (BitVec.truncate 8 0#64) = 0#8 from rfl]
    sep_apply (long_tail_repack (block := block) (strPtr := rb0.x0) (c := rb0.x2.truncate 8)
      heven hcap hfit hne hva)
    refine Reaches.mono_pre (by sep_frame)
      (epilogue_ok hcode hsp0 hsp_bound ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals try rfl
    all_goals simp [hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15,
      hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
      hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq]
  · exfalso
    simp at hbr

private theorem tail_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {bs : List (BitVec 8)}
    {stackExtra : Nat} {heapPost : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx19 : rb.x19 = rb0.x0)
    (hx20 : rb.x20 = rb0.x1)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length)
    (hx23 : rb.x23 = rb0.x0 + 1#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (bs.length + rb0.x1.toNat))
    (hc : rb.x2.truncate 8 = rb0.x2.truncate 8)
    (hd8 : BitVec.truncate 64 rb.simd.v8 = BitVec.truncate 64 rb0.simd.v8)
    (hd9 : BitVec.truncate 64 rb.simd.v9 = BitVec.truncate 64 rb0.simd.v9)
    (hd10 : BitVec.truncate 64 rb.simd.v10 = BitVec.truncate 64 rb0.simd.v10)
    (hd11 : BitVec.truncate 64 rb.simd.v11 = BitVec.truncate 64 rb0.simd.v11)
    (hd12 : BitVec.truncate 64 rb.simd.v12 = BitVec.truncate 64 rb0.simd.v12)
    (hd13 : BitVec.truncate 64 rb.simd.v13 = BitVec.truncate 64 rb0.simd.v13)
    (hd14 : BitVec.truncate 64 rb.simd.v14 = BitVec.truncate 64 rb0.simd.v14)
    (hd15 : BitVec.truncate 64 rb.simd.v15 = BitVec.truncate 64 rb0.simd.v15)
    (hpos : 1 ≤ rb0.x1.toNat) (hfit : bs.length + rb0.x1.toNat ≤ 22) :
    Reaches onExit (pl.atomAddr std_1_basic_string_appendAtom.id + 0x10c#64)
      (ctx ∗ regsOwn rb ∗ savedFrame96 rb0 ∗ StackBelow (rb0.sp - 96#64) stackExtra ∗
       ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (rb0.x0 + 1#64) .full bs ∗
       ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 bs.length) rb0.x1.toNat ∗
       ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 (bs.length + rb0.x1.toNat)) 1 ∗
       ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + rb0.x1.toNat + 2))
         (22 - (bs.length + rb0.x1.toNat)) ∗
       heapPost)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (96 + stackExtra) ∗
          (⌜rb'.x0 = rb0.x0⌝ ∗
           LibcxxStringAt block rb0.x0
             (bs ++ List.replicate rb0.x1.toNat (rb0.x2.truncate 8)) ∗
           heapPost)) := by
  have hrb_eq : rb = { rb with
      sp := rb0.sp - 96#64, x19 := rb0.x0, x20 := rb0.x1,
      x21 := BitVec.ofNat 64 bs.length, x23 := rb0.x0 + 1#64,
      x26 := BitVec.ofNat 64 (bs.length + rb0.x1.toNat) } := by
    cases rb; simp only at hx19 hx20 hx21 hx23 hx26 hsp
    subst hx19 hx20 hx21 hx23 hx26 hsp; rfl
  rw [hrb_eq]
  have ha1 : rb0.x0 + 1#64 + BitVec.ofNat 64 bs.length =
      rb0.x0 + BitVec.ofNat 64 (1 + bs.length) := by
    rw [bv64_add_1_ofNat]; exact congrArg (rb0.x0 + BitVec.ofNat 64 ·) (by omega)
  have ha2 : rb0.x0 + 1#64 + BitVec.ofNat 64 (bs.length + rb0.x1.toNat) =
      rb0.x0 + BitVec.ofNat 64 (1 + (bs.length + rb0.x1.toNat)) := by
    rw [bv64_add_1_ofNat]; exact congrArg (rb0.x0 + BitVec.ofNat 64 ·) (by omega)
  rw [ha1, ha2]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsToUninit_va_bound (ptr := rb0.x0 + BitVec.ofNat 64 (1 + bs.length))
      (len := rb0.x1.toNat) (by omega) fun hva_u => ?_)
  have hva64 : (rb0.x0 + BitVec.ofNat 64 (1 + bs.length)).toNat + rb0.x1.toNat ≤ 2 ^ 64 := by
    have := user_va_lt_two_pow_64 hva_u
    omega
  sym_steps to 0x118
  sym_call hmemset
  sym_open_inv as ⟨_⟩
  sym_steps to 0x120
  sym_branch hbr
  · exfalso
    have hbit := sso_tag_byte_getLsbD0 (n := bs.length) (by omega)
    rw [hbit] at hbr
    contradiction
  · sym_steps to 0x138
    rw [trunc8_mov_w, hc, sso_lsl1_trunc8, show (BitVec.truncate 8 0#64) = 0#8 from rfl]
    sep_apply (sso_tail_repack block hfit)
    refine Reaches.mono_pre (by sep_frame)
      (epilogue_ok hcode hsp0 hsp_bound ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals try rfl
    all_goals simp [hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15,
      hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
      hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq]

/-! ## 4. SSO & Long Branch Proofs (`0x24` .. `0x10c`) -/

private theorem append_fill_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hcnt_ne : rb0.x1 ≠ 0#64)
    (hguard : libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb0.x1.toNat) :
    let sp' := rb0.sp - 96#64
    let rb := { rb0 with x19 := rb0.x0, x29 := sp', sp := sp' }
    Reaches onExit (pl.atomAddr std_1_basic_string_appendAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb ∗ savedFrame96 rb0 ∗
       StackBelow sp' (Nat.max newStack deleteStack) ∗
       LibcxxStringSsoAt rb0.x0 bs ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (96 + Nat.max newStack deleteStack) ∗
          (⌜rb'.x0 = rb0.x0⌝ ∗
           LibcxxStringAt block rb0.x0
             (bs ++ List.replicate rb0.x1.toNat (rb0.x2.truncate 8)) ∗
           ∃ₛ phys' slots', heap phys' slots')) := by
  dsimp only
  sym_open_inv [LibcxxStringSsoAt] as ⟨hlen⟩
  have hpos : 1 ≤ rb0.x1.toNat := by
    have : rb0.x1.toNat ≠ 0 := fun h0 => hcnt_ne (BitVec.eq_of_toNat_eq h0)
    omega
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
      fun slack hslack => ?_)
  sep_rw [sso_parts_eq_three_u64 hlen hslack]
  have hw0_b0 := sso_w0_extract8 hlen hslack
  have hw0_lsb := sso_w0_lsb_false hlen hslack
  have hw0_t32 := sso_w0_trunc32_lsb_false hlen hslack
  have hw0_ubfx := sso_w0_ubfx_1_7 hlen hslack
  sym_steps to 0x2c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x30
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x5c
  sym_branch hbr
  · -- In-place SSO path (`0x00fc` .. `0x010c`)
    sym_steps to 0x10c
    have hfit : bs.length + rb0.x1.toNat ≤ 22 := by
      simp only [hw0_b0, hw0_ubfx, sso_tag_byte_getLsbD0 hlen, Bool.not_false, ite_true,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = 22#64 from rfl] at hbr
      have hsub : (22#64 - BitVec.ofNat 64 bs.length).toNat = 22 - bs.length := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [BitVec.le_def, hsub, decide_eq_true_eq] at hbr
      omega
    sep_rw [← sso_parts_eq_three_u64 hlen hslack]
    sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
    rw [hslack]
    sym_bupd [sso_inplace_prepare hpos hfit]
    sep_apply (heap_to_exists heap physAvail slotsAvail)
    refine Reaches.mono_pre (by sep_frame)
      (tail_sso_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpos hfit)
    all_goals try rfl
    · exact hw0_ubfx
    · simp only [trunc32_and_ff_lsb, hw0_lsb, Bool.false_eq_true, ite_false]
    · rw [hw0_ubfx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · -- Growth path: SSO → Long (`0x0060` .. `0x00f8` → `0x010c`)
    have hgt : 22 < bs.length + rb0.x1.toNat := by
      simp only [hw0_b0, hw0_ubfx, sso_tag_byte_getLsbD0 hlen, Bool.not_false, ite_true,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = 22#64 from rfl] at hbr
      have hsub : (22#64 - BitVec.ofNat 64 bs.length).toNat = 22 - bs.length := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [BitVec.le_def, hsub, decide_eq_false_iff_not] at hbr
      omega
    have hbudget :
        Pure.alignAllocSize (2 * (bs.length + rb0.x1.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + rb0.x1.toNat)) →
          Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
      rcases hguard with h0 | hle22 | hb
      · omega
      · omega
      · exact hb
    let newLen := bs.length + rb0.x1.toNat
    let newCap := appendGrowCap 22 newLen
    have hnewCap_le : newCap ≤ Pure.alignAllocSize (2 * newLen) :=
      appendGrowCap_le_bound (by omega) hgt
    have hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hnewCap_le hbudget.1
    have hnewCap_cost := hbudget.2 newCap hnewCap_le
    have hnewCap_even : newCap % 2 = 0 := appendGrowCap_mod2 22 newLen
    have hnewCap_ge24 : 24 ≤ newCap := appendGrowCap_ge_24 (by omega)
    have hnewCap_gt : newLen < newCap := appendGrowCap_gt_newLen
    have hnewLen_lt : newLen + 9 < 2 ^ 64 := by
      have := Pure.alignAllocSize_ge (2 * newLen)
      have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      omega
    sym_steps to 0x68
    sym_branch hbr_ovf
    · exfalso
      rw [hw0_ubfx] at hbr_ovf
      have hadd_toNat : (BitVec.ofNat 64 bs.length + rb0.x1).toNat = newLen := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp [hadd_toNat] at hbr_ovf
      omega
    · sym_steps to 0xb4
      have hoc_eq :
          (if (!(BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)) &&&
               1095216660735#64)).getLsbD 0) = true
           then BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)
           else (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0 &&& 18446744073709551614#64) - 1#64) =
          BitVec.ofNat 64 22 := by
        simp only [trunc32_and_ff_lsb, hw0_lsb, Bool.not_false, ite_true]
        rfl
      have hnl_eq :
          (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0 >>> 1 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) + rb0.x1 =
          BitVec.ofNat 64 newLen := by
        rw [hw0_ubfx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hcap_eq := grow_cap_bv_eval_cond hoc_eq hnl_eq (by omega) hgt hbudget.1
      rw [hcap_eq]
      have hnewCap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
        rw [BitVec.toNat_ofNat]; have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
      have hmax_req : max (BitVec.ofNat 64 (appendGrowCap 22 newLen)).toNat 1 = newCap := by
        change max (BitVec.ofNat 64 newCap).toNat 1 = newCap
        omega
      have hphys_ok :
          Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
        rw [hmax_req]; exact hnewCap_cost.1
      have hslots_ok :
          Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
        rw [hmax_req]; exact hnewCap_cost.2
      sym_call hnew
      have hcs_new := hcs
      sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
      simp only [hmax_req] at hptr_va hptr_64 ⊢
      rw [hw0_ubfx]
      sep_rw [fresh_buf_split (sz := bs.length) (count := rb0.x1.toNat) (newCap := newCap)
        hnewCap_gt (by have := user_va_lt_two_pow_64 hptr_va; omega)]
      sym_steps to 0xc0
      sym_branch hbr_sz
      · -- `bs.length = 0` (`memmove` skipped!)
        have hsz0 : bs.length = 0 := by
          have heq := beq_iff_eq.mp hbr_sz
          have ht := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at ht
          omega
        have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hsz0
        sym_steps to 0xd8
        sym_branch hbr_long
        -- SSO: `tbz w27, #0` auto-pruned fallthrough; taken skips `_ZdlPvm` to `0x00e8`
        sym_steps to 0x10c
        sep_apply (heap_to_exists heap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        have hpts_nil : ptsToUninit rb_ret.x0 bs.length = ptsTo rb_ret.x0 .full bs := by
          rw [hbs_nil]; simp
        sep_rw [hpts_nil]
        refine Reaches.mono_pre (by sep_frame)
          (tail_long_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hnewCap_even hnewCap_ge24 hnewCap_gt hptr_ne hptr_va)
        all_goals try rfl
        all_goals try (simp [hcs_new.d8_eq, hcs_new.d9_eq, hcs_new.d10_eq, hcs_new.d11_eq,
          hcs_new.d12_eq, hcs_new.d13_eq, hcs_new.d14_eq, hcs_new.d15_eq]; done)
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · -- `bs.length ≠ 0` (`memmove` copies `bs` from `strPtr + 1` to `newDataPtr`)
        have hsz_pos : 0 < bs.length := by
          have hne := beq_eq_false_iff_ne.mp hbr_sz
          exact Nat.pos_of_ne_zero fun h0 => hne (by rw [h0])
        sep_rw [← sso_parts_eq_three_u64 hlen hslack]
        refine Reaches.mono_pre
          (by rw [← sepConj_assoc, sepConj_comm (ptsToU8 _ _ _), sepConj_assoc]; exact Entails.refl _)
          (Reaches_ptsTo_va_bound (ptr := rb0.x0 + 1#64) (dq := .full) (bs := bs)
            (List.ne_nil_of_length_pos hsz_pos) fun hsrc_va => ?_)
        sym_steps to 0xd4
        have hdst64 : rb_ret.x0.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [BitVec.toNat_ofNat]; have := user_va_lt_two_pow_64 hptr_va; omega
        have hsrc64 : (rb0.x0 + 1#64).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [BitVec.toNat_ofNat]; have := user_va_lt_two_pow_64 hsrc_va; omega
        sym_call hmemmove
        have hcs_mm := hcs
        sym_open_inv as ⟨_⟩
        sep_rw [sso_parts_eq_three_u64 hlen hslack]
        sym_steps to 0xd8
        sym_branch hbr_long
        -- SSO: `tbz w27, #0` auto-pruned fallthrough; taken skips `_ZdlPvm` to `0x00e8`
        sym_steps to 0x10c
        sep_apply (heap_to_exists heap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        refine Reaches.mono_pre (by sep_frame)
          (tail_long_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hnewCap_even hnewCap_ge24 hnewCap_gt hptr_ne hptr_va)
        all_goals try rfl
        all_goals try (simp [hcs_mm.d8_eq, hcs_new.d8_eq, hcs_mm.d9_eq, hcs_new.d9_eq,
          hcs_mm.d10_eq, hcs_new.d10_eq, hcs_mm.d11_eq, hcs_new.d11_eq,
          hcs_mm.d12_eq, hcs_new.d12_eq, hcs_mm.d13_eq, hcs_new.d13_eq,
          hcs_mm.d14_eq, hcs_new.d14_eq, hcs_mm.d15_eq, hcs_new.d15_eq]; done)
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem append_fill_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 : MachineRegs} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    {physAvail slotsAvail newStack deleteStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hcnt_ne : rb0.x1 ≠ 0#64)
    (hguard : libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb0.x1.toNat) :
    let sp' := rb0.sp - 96#64
    let rb := { rb0 with x19 := rb0.x0, x29 := sp', sp := sp' }
    Reaches onExit (pl.atomAddr std_1_basic_string_appendAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb ∗ savedFrame96 rb0 ∗
       StackBelow sp' (Nat.max newStack deleteStack) ∗
       LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗ heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (96 + Nat.max newStack deleteStack) ∗
          (⌜rb'.x0 = rb0.x0⌝ ∗
           LibcxxStringAt block rb0.x0
             (bs ++ List.replicate rb0.x1.toNat (rb0.x2.truncate 8)) ∗
           ∃ₛ phys' slots', heap phys' slots')) := by
  dsimp only
  sym_open_inv [LibcxxStringLongAt] as ⟨heven, hcap, hlen, hne, hva⟩
  have hcap64 : cap < 2 ^ 64 := by
    have := user_va_lt_two_pow_64 hva; omega
  have hpos : 1 ≤ rb0.x1.toNat := by
    have : rb0.x1.toNat ≠ 0 := fun h0 => hcnt_ne (BitVec.eq_of_toNat_eq h0)
    omega
  have hw0_lsb := long_w0_lsb_true cap
  have hw0_t32 := long_w0_trunc32_lsb_true cap
  have hw0_mask := long_w0_mask_even heven
  have hw0_b0_lsb := long_capWord_byte0_getLsbD0 cap
  sym_steps to 0x2c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x30
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x5c
  sym_branch hbr
  · -- In-place Long path (`0x00fc` .. `0x010c`)
    sym_steps to 0x10c
    have hfit : bs.length + rb0.x1.toNat < cap := by
      rw [hw0_mask] at hbr
      have hsub : (BitVec.ofNat 64 cap - 1#64 - BitVec.ofNat 64 bs.length).toNat =
          cap - 1 - bs.length := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      simp only [BitVec.le_def, hsub, decide_eq_true_eq] at hbr
      omega
    sym_bupd [long_inplace_prepare hpos hfit hva]
    sep_apply (heap_to_exists heap physAvail slotsAvail)
    refine Reaches.mono_pre (by sep_frame)
      (tail_long_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        heven hcap hfit hne hva)
    all_goals try rfl
    · simp only [trunc32_and_ff_lsb, hw0_lsb, ite_true]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · -- Growth path: Long → Long (`0x0060` .. `0x00f8` → `0x010c`)
    have hgt : cap - 1 < bs.length + rb0.x1.toNat := by
      rw [hw0_mask] at hbr
      have hsub : (BitVec.ofNat 64 cap - 1#64 - BitVec.ofNat 64 bs.length).toNat =
          cap - 1 - bs.length := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      simp only [BitVec.le_def, hsub, decide_eq_false_iff_not] at hbr
      omega
    have hbudget :
        Pure.alignAllocSize (2 * (bs.length + rb0.x1.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + rb0.x1.toNat)) →
          Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
      rcases hguard with h0 | hle22 | hb
      · omega
      · omega
      · exact hb
    let newLen := bs.length + rb0.x1.toNat
    let newCap := appendGrowCap (cap - 1) newLen
    have hnewCap_le : newCap ≤ Pure.alignAllocSize (2 * newLen) :=
      appendGrowCap_le_bound (by omega) hgt
    have hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hnewCap_le hbudget.1
    have hnewCap_cost := hbudget.2 newCap hnewCap_le
    have hnewCap_even : newCap % 2 = 0 := appendGrowCap_mod2 (cap - 1) newLen
    have hnewCap_ge24 : 24 ≤ newCap := appendGrowCap_ge_24 (by omega)
    have hnewCap_gt : newLen < newCap := appendGrowCap_gt_newLen
    have hnewLen_lt : newLen + 9 < 2 ^ 64 := by
      have := Pure.alignAllocSize_ge (2 * newLen)
      have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      omega
    sym_steps to 0x68
    sym_branch hbr_ovf
    · exfalso
      have hadd_toNat : (BitVec.ofNat 64 bs.length + rb0.x1).toNat = newLen := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp [hadd_toNat] at hbr_ovf
      omega
    · sym_steps to 0xb4
      have hoc_eq :
          (if (!(BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64)) &&&
               1095216660735#64)).getLsbD 0) = true
           then BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)
           else ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64) =
          BitVec.ofNat 64 (cap - 1) := by
        simp only [trunc32_and_ff_lsb, hw0_lsb, hw0_mask, Bool.not_true, Bool.false_eq_true, ite_false]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hnl_eq : BitVec.ofNat 64 bs.length + rb0.x1 = BitVec.ofNat 64 newLen := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hcap_eq := grow_cap_bv_eval_cond hoc_eq hnl_eq (by omega) hgt hbudget.1
      rw [hcap_eq]
      have hnewCap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
        rw [BitVec.toNat_ofNat]; have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
      have hmax_req : max (BitVec.ofNat 64 (appendGrowCap (cap - 1) newLen)).toNat 1 = newCap := by
        change max (BitVec.ofNat 64 newCap).toNat 1 = newCap
        omega
      have hphys_ok :
          Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
        rw [hmax_req]; exact hnewCap_cost.1
      have hslots_ok :
          Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
        rw [hmax_req]; exact hnewCap_cost.2
      sym_call hnew
      let newPtr := rb_ret.x0
      have hcs_new := hcs
      sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
      simp only [hmax_req] at hptr_va hptr_64 ⊢
      sep_rw [fresh_buf_split (sz := bs.length) (count := rb0.x1.toNat) (newCap := newCap)
        hnewCap_gt (by have := user_va_lt_two_pow_64 hptr_va; omega)]
      sym_steps to 0xc0
      sym_branch hbr_sz
      · -- `bs.length = 0` (`memmove` skipped, then `_ZdlPvm` frees old buffer)
        have hsz0 : bs.length = 0 := by
          have heq := beq_iff_eq.mp hbr_sz
          have ht := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at ht
          omega
        have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hsz0
        sym_steps to 0xd8
        sym_branch hbr_long
        -- Long: `tbz w27, #0` auto-pruned taken arm; fallthrough calls `_ZdlPvm`
        sym_steps to 0xe4
        have hreclaim :
            (ptsTo dataPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
              |==> ptsToUninit dataPtr cap := by
          apply ptsTo_merge_uninit
          · simp
          · simp; omega
          · omega
        sym_bupd [hreclaim]
        sym_call (hdel dataPtr cap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        have hcs_del := hcs
        sym_steps to 0x10c
        sep_apply (heap_to_exists heap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        have hpts_nil : ptsToUninit newPtr bs.length = ptsTo newPtr .full bs := by
          rw [hbs_nil]; simp
        sep_rw [hpts_nil]
        refine Reaches.mono_pre (by sep_frame)
          (tail_long_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hnewCap_even hnewCap_ge24 hnewCap_gt hptr_ne hptr_va)
        all_goals try rfl
        all_goals try (simp [hcs_del.d8_eq, hcs_new.d8_eq, hcs_del.d9_eq, hcs_new.d9_eq,
          hcs_del.d10_eq, hcs_new.d10_eq, hcs_del.d11_eq, hcs_new.d11_eq,
          hcs_del.d12_eq, hcs_new.d12_eq, hcs_del.d13_eq, hcs_new.d13_eq,
          hcs_del.d14_eq, hcs_new.d14_eq, hcs_del.d15_eq, hcs_new.d15_eq]; done)
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · -- `bs.length ≠ 0` (`memmove` copies `bs`, then `_ZdlPvm` frees old buffer)
        sep_rw [ptsTo_append (bs1 := bs) (bs2 := [0#8]) (by simp; omega)]
        sym_steps to 0xd4
        have hdst64 : rb_ret.x0.toNat + bs.length ≤ 2 ^ 64 := by
          have := user_va_lt_two_pow_64 hptr_va; omega
        have hsrc64 : dataPtr.toNat + bs.length ≤ 2 ^ 64 := by
          have := user_va_lt_two_pow_64 hva; omega
        sym_call hmemmove
        have hcs_mm := hcs
        sym_open_inv as ⟨_⟩
        sym_steps to 0xd8
        sym_branch hbr_long
        -- Long: `tbz w27, #0` auto-pruned taken arm; fallthrough calls `_ZdlPvm`
        sym_steps to 0xe4
        have hreclaim :
            (ptsTo dataPtr .full bs ∗
             ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
              |==> ptsToUninit dataPtr cap := by
          have hcomb :
              (ptsTo dataPtr .full bs ∗
               ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) =
              ptsTo dataPtr .full (bs ++ [0#8]) := by
            rw [ptsTo_append (by simp; omega)]
          have hrearr :
              (ptsTo dataPtr .full bs ∗
               ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
               ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
              (ptsTo dataPtr .full (bs ++ [0#8]) ∗
               ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) := by
            rw [← hcomb]; sep_perm
          refine hrearr.trans (ptsTo_merge_uninit ?_ ?_ ?_)
          · simp
          · simp; omega
          · omega
        sym_bupd [hreclaim]
        sym_call (hdel dataPtr cap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        have hcs_del := hcs
        sym_steps to 0x10c
        sep_apply (heap_to_exists heap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        refine Reaches.mono_pre (by sep_frame)
          (tail_long_ok (block := block) hcode hven_memset hmemset hsp0 hsp_bound
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hnewCap_even hnewCap_ge24 hnewCap_gt hptr_ne hptr_va)
        all_goals try rfl
        all_goals try (simp [hcs_del.d8_eq, hcs_mm.d8_eq, hcs_new.d8_eq,
          hcs_del.d9_eq, hcs_mm.d9_eq, hcs_new.d9_eq,
          hcs_del.d10_eq, hcs_mm.d10_eq, hcs_new.d10_eq,
          hcs_del.d11_eq, hcs_mm.d11_eq, hcs_new.d11_eq,
          hcs_del.d12_eq, hcs_mm.d12_eq, hcs_new.d12_eq,
          hcs_del.d13_eq, hcs_mm.d13_eq, hcs_new.d13_eq,
          hcs_del.d14_eq, hcs_mm.d14_eq, hcs_new.d14_eq,
          hcs_del.d15_eq, hcs_mm.d15_eq, hcs_new.d15_eq]; done)
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## 5. Public `AbiCallOk` Theorems (`std_1_basic_string_appendAtom`) -/

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom`
    (`std::__1::basic_string<char>::append(size_t count, char c)`, 87 insns),
    recording the returned `this` pointer (`rb'.x0 = rb.x0`). -/
theorem libcxx_string_append_fill_ret_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [libcxxStringAppendFillRetSpec]
  sym_open_inv as ⟨hguard⟩
  sym_stack_alloc 96
  sym_steps to 0x20
  sym_branch hbr_zero
  · -- `count = 0`: immediate jump to `0x0138` epilogue
    have hcnt0 : rb0.x1 = 0#64 := beq_iff_eq.mp hbr_zero
    have hcnt0_nat : rb0.x1.toNat = 0 := by rw [hcnt0]; rfl
    rw [hcnt0_nat, List.replicate_zero, List.append_nil]
    sep_apply (heap_to_exists heap physAvail slotsAvail)
    refine Reaches.mono_pre (by unfold savedFrame96; sep_frame)
      (epilogue_ok hcode hsp0 hsp_bound ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals rfl
  · -- `count ≠ 0`: case-split `LibcxxStringAt` into SSO and Long
    have hcnt_ne : rb0.x1 ≠ 0#64 := beq_eq_false_iff_ne.mp hbr_zero
    dsimp only [LibcxxStringAt]
    sym_split_or
    · refine Reaches.mono_pre (by unfold savedFrame96; sep_frame)
        (append_fill_sso_ok hcode hven_new hven_memmove hven_memset
          hnew hmemmove hmemset hsp0 hsp_bound hcnt_ne hguard)
    · sym_open_inv as ⟨cap, dataPtr⟩
      refine Reaches.mono_pre (by unfold savedFrame96; sep_frame)
        (append_fill_long_ok hcode hven_new hven_memmove hven_del hven_memset
          hnew hmemmove hdel hmemset hsp0 hsp_bound hcnt_ne hguard)

/-- Symbol-addressed `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`
    recording the returned `this` pointer (`rb'.x0 = rb.x0`). -/
theorem libcxx_string_append_fill_ret_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom` directly targeting
    `libcxxStringAppendFillSpec` (plugs directly into `libcxx_string_resize_atom_ok`). -/
theorem libcxx_string_append_fill_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  refine AbiCallOk.conseq
    (spec := libcxxStringAppendFillRetSpec
      (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
      block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
      (96 + Nat.max newStack deleteStack))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
    (libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
      deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset)
  dsimp only [libcxxStringAppendFillRetSpec, libcxxStringAppendFillSpec]
  sep_frame

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::append(size_t count, char c)`
    directly targeting `libcxxStringAppendFillSpec` (plugs directly into
    `libcxx_string_resize_sym_ok`). -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc"]
theorem libcxx_string_append_fill_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

end VerifiedLibraries.Libcxx

end
