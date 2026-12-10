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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.InvFrame
import ProofLib.SymExec.Stepper

/-!
# LLVM `libc++` `basic_string<char>::reserve` & `append(const char*, size_t)` Proofs

Machine-code `AbiCallOk` contracts over abstract `pl : LinkPlacement` for:
1. `std::__1::basic_string<char>::reserve(size_t)` (`std_1_basic_string_reserveAtom`, 47 insns):
   proves both the zero-allocation no-op path (`requestedCap ≤ currentCap`) and the heap-growth
   path (`_Znwm` → `memmove` → conditional `_ZdlPvm` → Long header update with
   `cap ≥ requestedCap + 1`).
2. `std::__1::basic_string<char>::append(const char*, size_t)`
   (`string_std_1_basic_string_append_s15Atom`, 51 insns):
   proves both the zero-allocation fast in-place path (`bs.length + n ≤ currentUsableCap`,
   covering `n = 0`, SSO, and Long) and the slow growth path delegating to
   `__grow_by_and_replace` (parametric over `libcxxStringGrowByAndReplaceCappedSpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Internal `SepProp` & Arithmetic Helpers -/

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_1_ofNat (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem zeroExtend_trunc32_22 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = 22#64 := rfl

private theorem zeroExtend_trunc32_26 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) = 26#64 := rfl

private theorem sso_lsl1_tag {n : Nat} (_hn : n ≤ 22) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) <<< 1))) =
      BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private def ssoAll24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoAll24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoAll24 bs slack).length = 24 := by
  simp only [ssoAll24, List.length_append, List.length_singleton]
  omega

private theorem sso_to_words {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
  have h24 : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have hL :
      ptsTo strPtr .full (ssoAll24 bs slack) =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    unfold ssoAll24 ptsToU8
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_singleton]
    rw [show strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 from rfl,
        show strPtr + BitVec.ofNat 64 (1 + bs.length) = strPtr + BitVec.ofNat 64 (bs.length + 1) by
          rw [Nat.add_comm],
        show strPtr + BitVec.ofNat 64 (1 + bs.length + 1) = strPtr + BitVec.ofNat 64 (bs.length + 2) by
          congr 2; omega]
    sep_perm
  have hR :
      ptsTo strPtr .full (ssoAll24 bs slack) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
    have hsplit : ssoAll24 bs slack =
        ((ssoAll24 bs slack).drop 0).take 8 ++
        (((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8) := by
      have h1 : ((ssoAll24 bs slack).drop 0).take 8 = (ssoAll24 bs slack).take 8 := by simp
      have h2 : ((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8 =
          (ssoAll24 bs slack).drop 8 := by
        have hd16 : ((ssoAll24 bs slack).drop 16).take 8 = (ssoAll24 bs slack).drop 16 :=
          List.take_of_length_le (by simp [h24])
        rw [hd16, ← List.drop_drop (i := 8) (j := 8)]
        exact List.take_append_drop 8 ((ssoAll24 bs slack).drop 8)
      rw [h1, h2]
      exact (List.take_append_drop 8 (ssoAll24 bs slack)).symm
    have h3 :
        ptsTo strPtr .full
          (((ssoAll24 bs slack).drop 0).take 8 ++
           (((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8)) =
        (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
         ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
         ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
      rw [ptsTo_append (by simp [h24]), ptsTo_append (by simp [h24])]
      have hl0 : (((ssoAll24 bs slack).drop 0).take 8).length = 8 := by simp [h24]
      have hl1 : (((ssoAll24 bs slack).drop 8).take 8).length = 8 := by simp [h24]
      rw [hl0, hl1, bv64_add_ofNat_assoc]
      unfold ptsToU64
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    simpa only [← hsplit] using h3
  exact hL.symm.trans hR

private theorem sso_w0_byte0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
  have h24 : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 0) (by omega)
  have h0 := congrArg (fun l => l[0]?) hle
  simp only [List.getElem?_take_of_lt (by omega : 0 < 8), List.drop_zero] at h0
  have hb0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0))[0]? =
      some ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8) := by
    rw [List.getElem?_eq_getElem (by simp)]
    exact congrArg some (Pure.leBytes64_byte0 _)
  have hs0 : (ssoAll24 bs slack)[0]? = some (BitVec.ofNat 8 (bs.length * 2)) := by
    simp [ssoAll24]
  rw [hb0, hs0] at h0
  exact Option.some.inj h0

private theorem sso_w0_b0_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8).getLsbD 0 = false := by
  rw [sso_w0_byte0 hlen hslack]
  exact sso_tag_byte_getLsbD0 hlen

private theorem sso_w0_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).getLsbD 0 = false := by
  simpa [BitVec.getLsbD_extractLsb'] using sso_w0_b0_lsb0 hlen hslack

private theorem sso_w0_trunc32_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)).getLsbD 0 = false := by
  simpa [BitVec.getLsbD_setWidth] using sso_w0_lsb0 hlen hslack

private theorem sso_w0_ubfx {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) >>> 1 &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) = BitVec.ofNat 64 bs.length := by
  have hb := sso_w0_byte0 hlen hslack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < 7
  · have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)).getLsbD i = true := by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    have h1 : (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).getLsbD (1 + i) =
        ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8).getLsbD (1 + i) := by
      simp [show 1 + i < 8 by omega]
    rw [hmask, Bool.and_true, h1, hb]
    simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      show i < 64 by omega, show 1 + i < 8 by omega, decide_true, Bool.true_and]
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm bs.length 2, Nat.mul_div_mul_left _ _ (by omega)]
  · have hpow : 128 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ i)
      omega
    have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hi, decide_true,
        Bool.true_and]
      rw [show (Nat.shiftLeft 1 7 - 1) = 127 by decide, Nat.div_eq_of_lt (by omega)]; rfl
    have hr : (BitVec.ofNat 64 bs.length).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hi, decide_true,
        Bool.true_and]
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [hmask, Bool.and_false, hr]

private theorem long_w0_lsb0 (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by
  simp

private theorem long_w0_trunc32_lsb0 (cap : Nat) :
    (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by
  simp

private theorem long_w0_mask {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) = BitVec.ofNat 64 cap :=
  long_capWord_mask heven

private theorem alignAllocSize_bv_eq {r : BitVec 64}
    (hgt : 22 < r.toNat) (hmax : Pure.alignAllocSize r.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (if ((r &&& 18446744073709551608#64) + 8#64 == 24#64) = true
     then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64)
     else (r &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignAllocSize r.toNat) := by
  have hmax_val : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  simp only [Pure.alignAllocSize, Pure.alignUp8, hmax_val] at hmax ⊢
  have hr_lt : r.toNat < 20 * 2 ^ 30 := by
    by_cases h24 : ((r.toNat + 1 + 7) / 8) * 8 = 24
    · omega
    · simp only [h24, ↓reduceIte] at hmax; omega
  have haligned : ((r &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (((r.toNat + 1 + 7) / 8) * 8) := by
    apply BitVec.eq_of_toNat_eq
    have hshift : r &&& 18446744073709551608#64 = (r >>> 3) <<< 3 := by
      rw [show (18446744073709551608#64 : BitVec 64) = ~~~7#64 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      match i with
      | 0 | 1 | 2 => simp
      | n + 3 =>
        have h7 : (7#64).getLsbD (n + 3) = false := by
          simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hi, decide_true,
            Bool.true_and]
          have hpow : 8 ≤ 2 ^ (n + 3) := by
            rw [Nat.pow_add]; have := Nat.one_le_pow n 2 (by omega); omega
          rw [Nat.div_eq_of_lt (by omega : 7 < 2 ^ (n + 3))]; rfl
        rw [h7, Bool.not_false, Bool.and_true]
        simp [show n + 3 - 3 = n by omega, show ¬(n + 3 < 3) by omega, Nat.add_comm]
    have hand : (r &&& 18446744073709551608#64).toNat = (r.toNat / 8) * 8 := by
      rw [hshift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq]
      have hlt : r.toNat < 2 ^ 64 := r.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hand]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [haligned, zeroExtend_trunc32_26]
  by_cases h24 : ((r.toNat + 1 + 7) / 8) * 8 = 24
  · simp [h24]
  · have hne : (BitVec.ofNat 64 (((r.toNat + 1 + 7) / 8) * 8) == 24#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at htn
      omega
    simp [h24, hne]

private theorem reaches_stringAt_cases {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsso : bs.length ≤ 22 → ∀ slack : List (BitVec 8), slack.length = 22 - bs.length →
      Reaches onExit pc
        (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
         ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
         ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) ∗ R)
        post)
    (hlong : ∀ cap dataPtr,
      cap % 2 = 0 → 24 ≤ cap → bs.length < cap → dataPtr ≠ 0#64 →
      dataPtr.toNat + cap ≤ USER_VA_LIMIT →
      Reaches onExit pc
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ R)
        post) :
    Reaches onExit pc (LibcxxStringAt block strPtr bs ∗ R) post := by
  unfold LibcxxStringAt
  rw [sepOr_sepConj_left]
  apply Reaches.or_left
  · unfold LibcxxStringSsoAt
    apply Reaches.mono_pre (P' :=
      ⌜bs.length ≤ 22⌝ ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ R))
    · sep_perm
    apply Reaches.pure_left; intro hlen
    apply Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
    intro slack hslack
    apply Reaches.mono_pre (P' :=
      ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
      ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
      ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) ∗ R)
    · sep_rw [sso_to_words hlen hslack]; sep_perm
    exact hsso hlen slack hslack
  · rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro cap
    rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro dataPtr
    unfold LibcxxStringLongAt
    apply Reaches.mono_pre (P' :=
      ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
        dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗ R))
    · sep_perm
    apply Reaches.pure_left
    rintro ⟨heven, hge, hlt, hne, hva⟩
    exact hlong cap dataPtr heven hge hlt hne hva

private theorem long_buf_reclaim_uninit {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length < cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap := by
  have hcap64 : cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have h1 : ptsTo dataPtr .full (bs ++ [0#8]) ⊢ |==> ptsToUninit dataPtr (bs.length + 1) := by
    have h := ptsTo_uninit_of_full dataPtr (bs ++ [0#8])
    rw [List.length_append, List.length_singleton] at h
    exact h
  refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  rw [← ptsToUninit_add (addr := dataPtr) (m := bs.length + 1) (n := cap - (bs.length + 1)) (by omega),
      show bs.length + 1 + (cap - (bs.length + 1)) = cap by omega]
  exact Entails.refl _

private theorem sso_append_prepare {strPtr : BitVec 64} {bs slack : List (BitVec 8)} {n : Nat}
    (hfit : bs.length + n ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
      |==> (ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) n ∗
            ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + n)) 1 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + n + 2)) (22 - (bs.length + n))) := by
  have h1 : ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ⊢
      |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) 1 :=
    ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 1)) [0#8]
  have h2 : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
      |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
    rw [← hslack]
    exact ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 2)) slack
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  apply bupd_mono
  have hmerge :
      (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) =
      ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) (1 + (22 - bs.length)) := by
    rw [ptsToUninit_add (by omega),
        bv64_add_1_ofNat,
        bv64_add_ofNat_assoc]
  rw [hmerge, show 1 + (22 - bs.length) = n + (1 + (22 - (bs.length + n))) by omega,
      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      bv64_add_1_ofNat strPtr bs.length,
      bv64_add_ofNat_assoc strPtr (bs.length + 1) n,
      bv64_add_ofNat_assoc strPtr (bs.length + 1 + n) 1,
      bv64_add_1_ofNat strPtr (bs.length + n),
      show bs.length + 1 + n = bs.length + n + 1 by omega,
      show bs.length + n + 1 + 1 = bs.length + n + 2 by omega]
  exact Entails.refl _

private theorem long_append_prepare {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap n : Nat}
    (hfit : bs.length + n < cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> (ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) n ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + n)) 1 ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + n + 1))
              (cap - (bs.length + n + 1))) := by
  have hcap64 : cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  rw [ptsTo_append (by simp; omega)]
  have h1 : ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 :=
    ptsTo_uninit_of_full (dataPtr + BitVec.ofNat 64 bs.length) [0#8]
  refine Entails.trans (by sep_perm :
    ((ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) ∗ _) ⊢
    (ptsTo dataPtr .full bs ∗ (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗ _))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono h1 (Entails.refl _))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  apply bupd_mono
  have hmerge :
      (ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) =
      ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (1 + (cap - (bs.length + 1))) := by
    rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  rw [hmerge, show 1 + (cap - (bs.length + 1)) = n + (1 + (cap - (bs.length + n + 1))) by omega,
      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact Entails.refl _

private theorem sso_append_pack {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs srcBs : List (BitVec 8)}
    (hfit : bs.length + srcBs.length ≤ 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2))
       (22 - (bs.length + srcBs.length))) ⊢
      LibcxxStringAt block strPtr (bs ++ srcBs) := by
  refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr (bs ++ srcBs))
  unfold LibcxxStringSsoAt
  simp only [List.length_append]
  rw [ptsTo_append (by omega), bv64_add_1_ofNat strPtr (bs.length + srcBs.length)]
  sep_frame

private theorem long_append_pack {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {bs srcBs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hfit : bs.length + srcBs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
       (cap - (bs.length + srcBs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringAt block strPtr (bs ++ srcBs) := by
  have hcap64 : cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr (bs ++ srcBs) cap dataPtr)
  unfold LibcxxStringLongAt
  simp only [List.length_append]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  simp only [List.length_append]
  unfold ptsToU8
  sep_frame

/-! ## 2. `basic_string<char>::reserve(size_t)` -/

/-- AAPCS64 contract for `std::__1::basic_string<char>::reserve(size_t requestedCap)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm`, 47 insns):
    - If `requestedCap` fits within the current usable capacity (`22` in SSO, `cap - 1` in Long),
      returns without allocation or mutation, preserving the string and heap budget.
    - Otherwise allocates `newCap = Pure.alignAllocSize requestedCap` via `_Znwm`, copies
      `bs ++ [0#8]` via `memmove`, frees any old Long buffer via `_ZdlPvm`, and updates the
      string to `LibcxxStringLongAt` with `cap ≥ requestedCap + 1`. -/
@[expose] def libcxxStringReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + max newStack deleteStack
  pre := fun rb =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ((⌜rb.x1.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜rb.x1.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringReserveSpec

/-- Forget the post-`reserve` capacity guarantee to obtain a plain `LibcxxStringAt`. -/
theorem libcxxStringReservePost_to_stringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {reqCap : Nat} :
    ((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜reqCap + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ⊢
      LibcxxStringAt block strPtr bs := by
  apply sepOr_elim
  · refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr bs); sep_frame
  · apply sepExists_elim; intro cap
    apply sepExists_elim; intro dataPtr
    refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr); sep_frame

private theorem reserve_post_sso_pack {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {reqCap physAvail slotsAvail newCap : Nat}
    (hreq : reqCap ≤ 22) (hlen : bs.length ≤ 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
     heap physAvail slotsAvail) ⊢
    |==> (((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
           (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
             ⌜reqCap + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) ∗
          (∃ₛ ph sl : Nat,
            ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
            heap ph sl)) := by
  refine Entails.trans ?_ (bupd_intro _)
  have h1 :
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      ((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
       (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
         ⌜reqCap + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) := by
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    unfold LibcxxStringSsoAt; sep_frame
  have h2 :
      heap physAvail slotsAvail ⊢
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
        heap ph sl) := by
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    sep_frame
  refine Entails.trans ?_ (sepConj_mono h1 h2)
  sep_perm

private theorem reserve_post_long_pack {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {reqCap cap physAvail slotsAvail newCap phys' slots' : Nat}
    (hge : reqCap + 1 ≤ cap) (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hp : physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys')
    (hs : slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots') :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap ∗
     heap phys' slots') ⊢
    |==> (((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
           (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
             ⌜reqCap + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) ∗
          (∃ₛ ph sl : Nat,
            ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
            heap ph sl)) := by
  refine Entails.trans ?_ (bupd_intro _)
  have hlong := libcxxStringLongAt_of_alloc (block := block) (strPtr := strPtr)
    heven hcap hlen hne hva
  have h1 :
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap) ⊢
      ((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
       (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
         ⌜reqCap + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) := by
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hlong)
    sep_frame
  have h2 :
      heap phys' slots' ⊢
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
        heap ph sl) := by
    refine Entails.trans ?_ (sepExists_intro _ phys')
    refine Entails.trans ?_ (sepExists_intro _ slots')
    sep_frame
  refine Entails.trans ?_ (sepConj_mono h1 h2)
  sep_perm

private theorem reserve_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hmax : Pure.alignAllocSize rb0.x1.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize rb0.x1.toNat) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize rb0.x1.toNat) ≤ slotsAvail)
    (hcmn_ok : rb0.x1.toNat + 9 < 2 ^ 64)
    (hlen : bs.length ≤ 22) (slack : List (BitVec 8)) (hslack : slack.length = 22 - bs.length)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8]))) :
    Reaches onExit (pl.atomAddr std_1_basic_string_reserveAtom.id)
      (ptsToU64 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) ∗
       (ctx ∗ CodeAtomLoaded std_1_basic_string_reserveAtom pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (80 + max newStack deleteStack) ∗ heap physAvail slotsAvail))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (80 + max newStack deleteStack) ∗
        ((⌜rb0.x1.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜rb0.x1.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap dataPtr)) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize rb0.x1.toNat) ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize rb0.x1.toNat) ≤ slots'⌝ ∗
          heap phys' slots')) := by
  have hmemmove_f16 : (memmoveUninitSpec .full (bs ++ [0#8])).FrameX16 :=
    memcpyUninitSpec_frameX16 .full (bs ++ [0#8])
  have hmemmove_f30 : (memmoveUninitSpec .full (bs ++ [0#8])).FrameX30 :=
    memcpyUninitSpec_frameX30 .full (bs ++ [0#8])
  have hb0 := sso_w0_b0_lsb0 hlen hslack
  have hlsb := sso_w0_lsb0 hlen hslack
  have htr := sso_w0_trunc32_lsb0 hlen hslack
  have hubfx := sso_w0_ubfx hlen hslack
  sym_stack_alloc 80
  sym_steps to 0x1c
  sym_branch hcmn
  · exfalso
    have hc := of_decide_eq_true hcmn
    omega
  sym_steps to 0x24
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x28
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x44
  simp only [zeroExtend_trunc32_22]
  sym_branch hnoop
  · -- SSO no-op path (`rb0.x1.toNat ≤ 22`)
    have hreq_le : rb0.x1.toNat ≤ 22 := by
      have hle := of_decide_eq_true hnoop
      rw [BitVec.le_def, BitVec.toNat_ofNat] at hle; omega
    sym_steps to 0xb4
    sym_stack_free
    sep_rw [← sso_to_words hlen hslack]
    sym_bupd (ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack)
    rw [hslack]
    sym_ret
    refine Entails.trans ?_ (reserve_post_sso_pack (heap := heap) (block := block) hreq_le hlen)
    sep_frame
  · -- SSO growth path (`22 < rb0.x1.toNat`)
    have hreq_gt : 22 < rb0.x1.toNat := by
      have hlt := of_decide_eq_false hnoop
      rw [BitVec.le_def, BitVec.toNat_ofNat] at hlt; omega
    let newCap := Pure.alignAllocSize rb0.x1.toNat
    have hnewCap_ge : rb0.x1.toNat + 1 ≤ newCap := Pure.alignAllocSize_ge rb0.x1.toNat
    have hnewCap_even : newCap % 2 = 0 := Pure.alignAllocSize_even rb0.x1.toNat
    have hnewCap_gt24 : 24 < newCap := Pure.alignAllocSize_gt_24 hreq_gt
    have hnewCap_bv := alignAllocSize_bv_eq hreq_gt hmax
    have hx0_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
      have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      rw [BitVec.toNat_ofNat]; omega
    sym_steps to 0x60
    simp only [hnewCap_bv]
    have hmax_req : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hmax
    have hphys_req : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hphys
    have hslots_req : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hslots
    have hmax_newCap : max (BitVec.ofNat 64 (Pure.alignAllocSize rb0.x1.toNat)).toNat 1 = newCap := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]
    sym_call hnew
    simp only [hmax_newCap]
    sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
    sym_steps to 0x84
    simp only [hubfx]
    sep_rw [← sso_to_words hlen hslack]
    have hsrc_append :
        (ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
        ptsTo (rb0.x0 + 1#64) .full (bs ++ [0#8]) := by
      rw [ptsTo_append (by simp; omega)]; unfold ptsToU8; rw [bv64_add_1_ofNat]
    sep_rw [hsrc_append]
    apply Reaches.mono_pre (P' := ptsTo (rb0.x0 + 1#64) .full (bs ++ [0#8]) ∗ _)
    · sep_perm
    apply Reaches_ptsTo_va_bound (by simp)
    intro hsrc_va
    have hlen_bv : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlen_toNat : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [hlen_bv]
    have hdst_split : ∀ p : BitVec 64,
        ptsToUninit p newCap =
        (ptsToUninit p (BitVec.ofNat 64 (bs.length + 1)).toNat ∗
         ptsToUninit (p + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1))) := by
      intro p
      rw [hlen_toNat]
      have h := ptsToUninit_add (addr := p) (m := bs.length + 1) (n := newCap - (bs.length + 1)) (by omega)
      rw [show bs.length + 1 + (newCap - (bs.length + 1)) = newCap by omega] at h
      exact h
    sep_rw [hdst_split]
    have hlen_eq : (bs ++ [0#8]).length = (BitVec.ofNat 64 (bs.length + 1)).toNat := by
      rw [hlen_toNat]; simp
    have hsrc_64 : (rb0.x0 + 1#64).toNat + (BitVec.ofNat 64 (bs.length + 1)).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; simp only [List.length_append, List.length_singleton] at hsrc_va
      unfold USER_VA_LIMIT at hsrc_va; omega
    sym_call hmemmove
    sep_rw [← hsrc_append]
    sep_rw [sso_to_words hlen hslack]
    sym_steps to 0x88
    sym_branch htbz
    sym_steps to 0xb4
    sym_stack_free
    sym_ret
    refine Entails.trans ?_
      (reserve_post_long_pack (heap := heap) (block := block)
        hnewCap_ge hnewCap_even (by omega) (by omega) hptr_ne hptr_va
        (Nat.le_refl _) (Nat.le_refl _))
    sep_frame

private theorem reserve_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hmax : Pure.alignAllocSize rb0.x1.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize rb0.x1.toNat) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize rb0.x1.toNat) ≤ slotsAvail)
    (hcmn_ok : rb0.x1.toNat + 9 < 2 ^ 64)
    (cap : Nat) (dataPtr : BitVec 64)
    (hcap_even : cap % 2 = 0) (hcap_ge24 : 24 ≤ cap) (hlen_lt : bs.length < cap)
    (hdata_ne : dataPtr ≠ 0#64) (hdata_va : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    Reaches onExit (pl.atomAddr std_1_basic_string_reserveAtom.id)
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗
       (ctx ∗ CodeAtomLoaded std_1_basic_string_reserveAtom pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (80 + max newStack deleteStack) ∗ heap physAvail slotsAvail))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (80 + max newStack deleteStack) ∗
        ((⌜rb0.x1.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt rb0.x0 bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜rb0.x1.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap dataPtr)) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize rb0.x1.toNat) ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize rb0.x1.toNat) ≤ slots'⌝ ∗
          heap phys' slots')) := by
  have hmemmove_f16 : (memmoveUninitSpec .full (bs ++ [0#8])).FrameX16 :=
    memcpyUninitSpec_frameX16 .full (bs ++ [0#8])
  have hmemmove_f30 : (memmoveUninitSpec .full (bs ++ [0#8])).FrameX30 :=
    memcpyUninitSpec_frameX30 .full (bs ++ [0#8])
  have hcap_lt64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdata_va; omega
  have hb0 := long_capWord_byte0_getLsbD0 cap
  have hlsb := long_w0_lsb0 cap
  have htr := long_w0_trunc32_lsb0 cap
  have hmask := long_w0_mask hcap_even
  sym_stack_alloc 80
  sym_steps to 0x1c
  sym_branch hcmn
  · exfalso
    have hc := of_decide_eq_true hcmn
    omega
  sym_steps to 0x24
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x28
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x44
  simp only [hmask]
  sym_branch hnoop
  · -- Long no-op path (`rb0.x1.toNat ≤ cap - 1`)
    have hreq_le : rb0.x1.toNat + 1 ≤ cap := by
      have hle := of_decide_eq_true hnoop
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle; omega
    sym_steps to 0xb4
    sym_stack_free
    sym_ret
    refine Entails.trans ?_
      (reserve_post_long_pack (heap := heap) (block := block)
        hreq_le hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
        (Nat.sub_le _ _) (Nat.sub_le _ _))
    sep_frame
  · -- Long growth path (`cap ≤ rb0.x1.toNat`)
    have hreq_gt_cap : cap ≤ rb0.x1.toNat := by
      have hlt := of_decide_eq_false hnoop
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt; omega
    have hreq_gt : 22 < rb0.x1.toNat := by omega
    let newCap := Pure.alignAllocSize rb0.x1.toNat
    have hnewCap_ge : rb0.x1.toNat + 1 ≤ newCap := Pure.alignAllocSize_ge rb0.x1.toNat
    have hnewCap_even : newCap % 2 = 0 := Pure.alignAllocSize_even rb0.x1.toNat
    have hnewCap_gt24 : 24 < newCap := Pure.alignAllocSize_gt_24 hreq_gt
    have hnewCap_bv := alignAllocSize_bv_eq hreq_gt hmax
    have hx0_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
      have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      rw [BitVec.toNat_ofNat]; omega
    sym_steps to 0x60
    simp only [hnewCap_bv]
    have hmax_req : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hmax
    have hphys_req : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hphys
    have hslots_req : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]; exact hslots
    have hmax_newCap : max (BitVec.ofNat 64 (Pure.alignAllocSize rb0.x1.toNat)).toNat 1 = newCap := by
      rw [hx0_toNat, Nat.max_eq_left (by omega)]
    sym_call hnew
    simp only [hmax_newCap]
    sym_open_inv as ⟨hptr_ne, _, hptr_va, hptr_64⟩
    sym_steps to 0x84
    have hlen_bv : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlen_toNat : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [hlen_bv]
    have hdst_split : ∀ p : BitVec 64,
        ptsToUninit p newCap =
        (ptsToUninit p (BitVec.ofNat 64 (bs.length + 1)).toNat ∗
         ptsToUninit (p + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1))) := by
      intro p
      rw [hlen_toNat]
      have h := ptsToUninit_add (addr := p) (m := bs.length + 1) (n := newCap - (bs.length + 1)) (by omega)
      rw [show bs.length + 1 + (newCap - (bs.length + 1)) = newCap by omega] at h
      exact h
    sep_rw [hdst_split]
    have hlen_eq : (bs ++ [0#8]).length = (BitVec.ofNat 64 (bs.length + 1)).toNat := by
      rw [hlen_toNat]; simp
    have hsrc_64 : dataPtr.toNat + (BitVec.ofNat 64 (bs.length + 1)).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; unfold USER_VA_LIMIT at hdata_va; omega
    sym_call hmemmove
    sym_steps to 0x88
    sym_branch htbz
    sym_steps to 0x94
    sym_bupd (long_buf_reclaim_uninit hlen_lt hdata_va)
    sym_call (hdel dataPtr cap
      (physAvail - Mallocng.Pure.mallocPhysCost newCap)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
    sym_steps to 0xb4
    sym_stack_free
    sym_ret
    refine Entails.trans ?_
      (reserve_post_long_pack (heap := heap) (block := block)
        hnewCap_ge hnewCap_even (by omega) (by omega) hptr_ne hptr_va
        (Nat.le_add_right _ (Mallocng.Pure.freePhysRefund cap)) (Nat.le_refl _))
    sep_frame

/-- `std_1_basic_string_reserveAtom` (`basic_string<char>::reserve(size_t)`, 47 insns). -/
theorem libcxx_string_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx
      (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [libcxxStringReserveSpec]
  apply Reaches.mono_pre (P' :=
    ⌜Pure.alignAllocSize rb0.x1.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize rb0.x1.toNat) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize rb0.x1.toNat) ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb0.x0 bs ∗
    (ctx ∗ CodeAtomLoaded std_1_basic_string_reserveAtom pl ∗ regsOwn rb0 ∗
     StackBelow rb0.sp (80 + max newStack deleteStack) ∗ heap physAvail slotsAvail))
  · sep_frame; exact hcode
  apply Reaches.pure_left
  rintro ⟨hmax, hphys, hslots⟩
  have hcmn_ok : rb0.x1.toNat + 9 < 2 ^ 64 := by
    have hge := Pure.alignAllocSize_ge rb0.x1.toNat
    have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    omega
  apply reaches_stringAt_cases
  · intro hlen slack hslack
    exact reserve_sso_ok heap block bs physAvail slotsAvail newStack deleteStack rb0 hsp
      hmax hphys hslots hcmn_ok hlen slack hslack hven_new hven_memmove hnew hmemmove
  · intro cap dataPtr hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
    exact reserve_long_ok heap block bs physAvail slotsAvail newStack deleteStack rb0 hsp
      hmax hphys hslots hcmn_ok cap dataPtr hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
      hven_new hven_memmove hven_del hnew hmemmove hdel

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm"]
theorem libcxx_string_reserve_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm" =
      pl.atomAddr std_1_basic_string_reserveAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm")
      ctx (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_reserve_atom_ok
    heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

/-! ## 3. `basic_string<char>::append(const char*, size_t)` -/

/-- Unified AAPCS64 contract for
    `std::__1::basic_string<char>::append(const char* s, size_t n)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm`, 51 insns):
    - When `bs.length + srcBs.length` fits within the current usable capacity (`22` in SSO,
      `cap - 1` in Long), copies `srcBs` in place via `memmove` (skipped when `srcBs = []`),
      writes the trailing NUL, and updates the length with zero heap allocation.
    - Otherwise delegates to `__grow_by_and_replace`.
    Returns `this` (`rb'.x0 = rb.x0`) and preserves `ptsTo rb.x1 dq srcBs`. -/
@[expose] def libcxxStringAppendSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + growStack
  pre := fun rb =>
    ⌜rb.x2.toNat = srcBs.length ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringAppendSpec

private theorem append_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hn : rb0.x2.toNat = srcBs.length)
    (hguard : 22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))
    (hlen : bs.length ≤ 22) (slack : List (BitVec 8)) (hslack : slack.length = 22 - bs.length)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost) :
    Reaches onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id)
      (ptsToU64 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) ∗
       (ctx ∗ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (48 + growStack) ∗ ptsTo rb0.x1 dq srcBs ∗ heapPre))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (48 + growStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 (bs ++ srcBs) ∗
        ptsTo rb0.x1 dq srcBs ∗ heapPost) := by
  have hmemmove_f16 : (memmoveUninitSpec dq srcBs).FrameX16 :=
    memcpyUninitSpec_frameX16 dq srcBs
  have hmemmove_f30 : (memmoveUninitSpec dq srcBs).FrameX30 :=
    memcpyUninitSpec_frameX30 dq srcBs
  have hb0 := sso_w0_b0_lsb0 hlen hslack
  have hlsb := sso_w0_lsb0 hlen hslack
  have hubfx := sso_w0_ubfx hlen hslack
  sym_stack_alloc 48
  sym_steps to 0x0c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x10
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)]
  sym_steps to 0x4c
  simp only [hubfx, zeroExtend_trunc32_22]
  sym_branch hfast
  · -- SSO fast in-place path (`bs.length + srcBs.length ≤ 22`)
    have hfit : bs.length + srcBs.length ≤ 22 := by
      have hle := of_decide_eq_true hfast
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle
      omega
    sym_steps to 0x78
    sym_branch hzero
    · -- `n = 0` (`srcBs = []`)
      have hsrc_nil : srcBs = [] := by
        have : rb0.x2 = 0#64 := beq_iff_eq.mp hzero
        exact List.eq_nil_of_length_eq_zero (by rw [← hn, this]; rfl)
      sym_steps to 0xc8
      sym_stack_free
      sep_rw [← sso_to_words hlen hslack]
      sym_bupd (ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack)
      rw [hslack]
      sym_ret
      subst hsrc_nil
      simp only [List.append_nil]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono (libcxxStringAt_of_sso block rb0.x0 bs) hheap)
      unfold LibcxxStringSsoAt; sep_frame
    · -- `n > 0`: `memmove`, tag update, NUL store
      have hpos : 0 < srcBs.length := by
        have hne : rb0.x2 ≠ 0#64 := beq_eq_false_iff_ne.mp hzero
        have : rb0.x2.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      apply Reaches.mono_pre (P' := ptsTo rb0.x1 dq srcBs ∗ _)
      · sep_perm
      apply Reaches_ptsTo_va_bound (List.ne_nil_of_length_pos hpos)
      intro hsrc_va
      sym_steps to 0x94
      sep_rw [← sso_to_words hlen hslack]
      sym_bupd (sso_append_prepare hfit hslack)
      apply Reaches.mono_pre (P' :=
        ptsToUninit (rb0.x0 + 1#64 + BitVec.ofNat 64 bs.length) srcBs.length ∗ _)
      · sep_perm
      apply Reaches_ptsToUninit_va_bound hpos
      intro hdst_va
      have huv : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      have hdst_addr : rb0.x0 + 1#64 + BitVec.ofNat 64 bs.length =
          rb0.x0 + BitVec.ofNat 64 (1 + bs.length) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hdst_64 : (rb0.x0 + BitVec.ofNat 64 (1 + bs.length)).toNat + rb0.x2.toNat ≤ 2 ^ 64 := by
        rw [← hdst_addr]; omega
      have hsrc_64 : rb0.x1.toNat + rb0.x2.toNat ≤ 2 ^ 64 := by omega
      have hlen_eq : srcBs.length = rb0.x2.toNat := hn.symm
      rw [hdst_addr, ← hn]
      sym_call hmemmove
      rw [hn, ← hdst_addr]
      sym_steps to 0xa0
      sym_branch htbnz
      · exfalso
        have h0 := sso_tag_byte_getLsbD0 hlen
        simp_all
      · sym_steps to 0xb4
        have hsum_bv : BitVec.ofNat 64 bs.length + rb0.x2 = BitVec.ofNat 64 (bs.length + srcBs.length) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hnul_addr : rb0.x0 + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) =
            rb0.x0 + BitVec.ofNat 64 (1 + (bs.length + srcBs.length)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [hsum_bv, hnul_addr]
        sym_steps to 0xc8
        sym_stack_free
        sym_ret
        rw [← hnul_addr]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepConj_mono (sso_append_pack (block := block) hfit) hheap)
        rw [sso_lsl1_tag hfit]
        sep_frame
  · -- SSO slow growth path (`22 < bs.length + srcBs.length`)
    have hgt : 22 < bs.length + srcBs.length := by
      have hlt := of_decide_eq_false hfast
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt
      omega
    have hsrc_ne : srcBs ≠ [] := by intro h; simp [h] at hgt; omega
    apply Reaches.mono_pre (P' := ptsTo rb0.x1 dq srcBs ∗ _)
    · sep_perm
    apply Reaches_ptsTo_va_bound hsrc_ne
    intro hsrc_va
    have hsum_lt64 : bs.length + srcBs.length < 2 ^ 64 := by
      unfold USER_VA_LIMIT at hsrc_va; omega
    sym_steps to 0x70
    sep_rw [← sso_to_words hlen hslack]
    sym_bupd (ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack)
    rw [hslack]
    have hpack_sso :
        (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
        LibcxxStringCapLeAt block rb0.x0 bs
          (22 + (rb0.x2 - 22#64 + BitVec.ofNat 64 bs.length).toNat) := by
      refine Entails.trans ?_ (libcxxStringCapLeAt_of_sso block rb0.x0 bs _)
      unfold LibcxxStringSsoAt; sep_frame
    sep_apply hpack_sso
    have hdelta : (rb0.x2 - 22#64) + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (bs.length + srcBs.length - 22) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hx12 : 22 + (rb0.x2 - 22#64 + BitVec.ofNat 64 bs.length).toNat =
        bs.length + srcBs.length := by
      rw [hdelta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hxlen : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hguard' : growGuard (22 + (rb0.x2 - 22#64 + BitVec.ofNat 64 bs.length).toNat) := by
      rw [hx12]; exact hguard hgt
    sym_call hgrow
    simp only [hxlen, Nat.add_zero, List.take_length, List.drop_length, List.append_nil]
    sym_steps to 0xc8
    sym_stack_free
    sym_ret

private theorem append_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hn : rb0.x2.toNat = srcBs.length)
    (hguard : 22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))
    (cap : Nat) (dataPtr : BitVec 64)
    (hcap_even : cap % 2 = 0) (hcap_ge24 : 24 ≤ cap) (hlen_lt : bs.length < cap)
    (hdata_ne : dataPtr ≠ 0#64) (hdata_va : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost) :
    Reaches onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id)
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗
       (ctx ∗ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (48 + growStack) ∗ ptsTo rb0.x1 dq srcBs ∗ heapPre))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (48 + growStack) ∗
        ⌜rb'.x0 = rb0.x0⌝ ∗ LibcxxStringAt block rb0.x0 (bs ++ srcBs) ∗
        ptsTo rb0.x1 dq srcBs ∗ heapPost) := by
  have hmemmove_f16 : (memmoveUninitSpec dq srcBs).FrameX16 :=
    memcpyUninitSpec_frameX16 dq srcBs
  have hmemmove_f30 : (memmoveUninitSpec dq srcBs).FrameX30 :=
    memcpyUninitSpec_frameX30 dq srcBs
  have hcap_lt64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdata_va; omega
  have hb0 := long_capWord_byte0_getLsbD0 cap
  have hlsb := long_w0_lsb0 cap
  have hmask := long_w0_mask hcap_even
  sym_stack_alloc 48
  sym_steps to 0x0c
  sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x10
  sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
  sym_steps to 0x4c
  simp only [hmask]
  sym_branch hfast
  · -- Long fast in-place path (`bs.length + srcBs.length < cap`)
    have hfit : bs.length + srcBs.length < cap := by
      have hle := of_decide_eq_true hfast
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_sub,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle
      omega
    sym_steps to 0x78
    sym_branch hzero
    · -- `n = 0` (`srcBs = []`)
      have hsrc_nil : srcBs = [] := by
        have : rb0.x2 = 0#64 := beq_iff_eq.mp hzero
        exact List.eq_nil_of_length_eq_zero (by rw [← hn, this]; rfl)
      sym_steps to 0xc8
      sym_stack_free
      sym_ret
      subst hsrc_nil
      simp only [List.append_nil]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono
        (Entails.trans (libcxxStringLongAt_of_alloc hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va)
          (libcxxStringAt_of_long block rb0.x0 bs cap dataPtr)) hheap)
      sep_frame
    · -- `n > 0`: `memmove`, update word 1, write trailing NUL
      have hpos : 0 < srcBs.length := by
        have hne : rb0.x2 ≠ 0#64 := beq_eq_false_iff_ne.mp hzero
        have : rb0.x2.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      apply Reaches.mono_pre (P' := ptsTo rb0.x1 dq srcBs ∗ _)
      · sep_perm
      apply Reaches_ptsTo_va_bound (List.ne_nil_of_length_pos hpos)
      intro hsrc_va
      sym_steps to 0x94
      sym_bupd (long_append_prepare hfit hdata_va)
      apply Reaches.mono_pre (P' :=
        ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) srcBs.length ∗ _)
      · sep_perm
      apply Reaches_ptsToUninit_va_bound hpos
      intro hdst_va
      have huv : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      have hdst_64 : (dataPtr + BitVec.ofNat 64 bs.length).toNat + rb0.x2.toNat ≤ 2 ^ 64 := by
        omega
      have hsrc_64 : rb0.x1.toNat + rb0.x2.toNat ≤ 2 ^ 64 := by omega
      have hlen_eq : srcBs.length = rb0.x2.toNat := hn.symm
      rw [← hn]
      sym_call hmemmove
      rw [hn]
      sym_steps to 0x98
      sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
      sym_steps to 0xa0
      sep_rw [← ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
      sym_branch htbnz
      have hsum_bv : BitVec.ofNat 64 bs.length + rb0.x2 = BitVec.ofNat 64 (bs.length + srcBs.length) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [hsum_bv]
      sym_steps to 0xc8
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono
        (long_append_pack (block := block) hcap_even hcap_ge24 hfit hdata_ne hdata_va) hheap)
      sep_frame
  · -- Long slow growth path (`cap ≤ bs.length + srcBs.length`)
    have hgt_cap : cap ≤ bs.length + srcBs.length := by
      have hlt := of_decide_eq_false hfast
      rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_sub,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt
      omega
    have hgt : 22 < bs.length + srcBs.length := by omega
    have hsrc_ne : srcBs ≠ [] := by intro h; simp [h] at hgt_cap; omega
    apply Reaches.mono_pre (P' := ptsTo rb0.x1 dq srcBs ∗ _)
    · sep_perm
    apply Reaches_ptsTo_va_bound hsrc_ne
    intro hsrc_va
    have hsum_lt64 : bs.length + srcBs.length < 2 ^ 64 := by
      unfold USER_VA_LIMIT at hdata_va hsrc_va; omega
    sym_steps to 0x70
    have hcap1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hdelta : (rb0.x2 - (BitVec.ofNat 64 cap - 1#64)) + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (bs.length + srcBs.length - (cap - 1)) := by
      rw [hcap1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hx12 : (BitVec.ofNat 64 cap - 1#64).toNat +
        (rb0.x2 - (BitVec.ofNat 64 cap - 1#64) + BitVec.ofNat 64 bs.length).toNat =
        bs.length + srcBs.length := by
      rw [hdelta, hcap1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hpack_long :
        (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap) ⊢
        LibcxxStringCapLeAt block rb0.x0 bs
          ((BitVec.ofNat 64 cap - 1#64).toNat +
            (rb0.x2 - (BitVec.ofNat 64 cap - 1#64) + BitVec.ofNat 64 bs.length).toNat) :=
      Entails.trans (libcxxStringLongAt_of_alloc hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va)
        (libcxxStringCapLeAt_of_long block rb0.x0 bs dataPtr (by rw [hx12]; omega))
    sep_apply hpack_long
    have hxlen : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hguard' : growGuard ((BitVec.ofNat 64 cap - 1#64).toNat +
        (rb0.x2 - (BitVec.ofNat 64 cap - 1#64) + BitVec.ofNat 64 bs.length).toNat) := by
      rw [hx12]; exact hguard hgt
    sym_call hgrow
    simp only [hxlen, Nat.add_zero, List.take_length, List.drop_length, List.append_nil]
    sym_steps to 0xc8
    sym_stack_free
    sym_ret

/-- `string_std_1_basic_string_append_s15Atom`
    (`basic_string<char>::append(const char*, size_t)`, 51 insns). -/
theorem libcxx_string_append_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id) ctx
      (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [libcxxStringAppendSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb0.x2.toNat = srcBs.length ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb0.x0 bs ∗
    (ctx ∗ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl ∗ regsOwn rb0 ∗
     StackBelow rb0.sp (48 + growStack) ∗ ptsTo rb0.x1 dq srcBs ∗ heapPre))
  · sep_frame; exact hcode
  apply Reaches.pure_left
  rintro ⟨hn, hguard⟩
  apply reaches_stringAt_cases
  · intro hlen slack hslack
    exact append_sso_ok heapPre heapPost block dq bs srcBs growGuard growStack rb0 hsp hn hguard
      hlen slack hslack hven_grow hdef_grow hven_memmove hgrow hmemmove hheap
  · intro cap dataPtr hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
    exact append_long_ok heapPre heapPost block dq bs srcBs growGuard growStack rb0 hsp hn hguard
      cap dataPtr hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
      hven_grow hdef_grow hven_memmove hgrow hmemmove hheap

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm"]
theorem libcxx_string_append_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm" =
      pl.atomAddr string_std_1_basic_string_append_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm")
      ctx (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) :=
  hsym ▸ libcxx_string_append_atom_ok
    heapPre heapPost block dq bs srcBs growGuard growStack
    hcode hven_grow hdef_grow hven_memmove hgrow hmemmove hheap

end VerifiedLibraries.Libcxx

end
