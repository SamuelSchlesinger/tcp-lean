/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.Stepper
import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.Pure.Bytes

/-!
# LLVM `libc++` Core `std::string` & Throw-Helper Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore`)

Verifies 12 core LLVM `22.1.8` `libc++` `string.cpp` and `new_helpers.cpp` atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms` compiled under `-fno-exceptions`:

1. **No-exceptions abort/throw helpers** (7 atoms composing with `VerifiedLibraries.CxxAbi`
   `_ZNSt3__122__libcpp_verbose_abortEPKcz`):
   `std_throw_bad_allocAtom`, `std_1_throw_length_errorAtom`, `std_1_throw_out_of_rangeAtom`,
   `std_1_basic_string_common_true_throw_length_errorAtom`,
   `std_1_basic_string_common_true_throw_out_of_rangeAtom`,
   `std_1_basic_string_throw_length_errorAtom`, `std_1_basic_string_throw_out_of_rangeAtom`.
2. **`basic_string<char>::~basic_string()` D2** (`string_std_1_basic_string_basic_stringAtom`,
   8 insns): SSO returns immediately reclaiming `ptsToUninit rb.x0 24`; Long tail-calls `_ZdlPvm`.
3. **`basic_string<char>::operator=(char)`** (`std_1_basic_string_operatorAtom`, 12 insns):
   overwrites any SSO or Long string in place with `[c]` (`stackNeed := 0`).
4. **`basic_string<char>::at(size_t)`** (mutable `std_1_basic_string_atAtom` & const
   `string_std_1_basic_string_atAtom`, 15 insns each): for `pos < bs.length`, returns the exact
   element pointer without trapping (`stackNeed := 0`).
5. **`basic_string<char>::assign(const char*, size_t)`**
   (`string_std_1_basic_string_assign_s12Atom`, 1 insn) & **`basic_string<char>::resize(size_t, char)`**
   (`std_1_basic_string_resizeAtom`, 18 insns): in-place shrink (`n ≤ bs.length`, `stackNeed := 0`)
   and unified shrink/grow delegating to `append(n - bs.length, c)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng

/-! ## 1. Internal `SepProp` & Arithmetic Helpers -/

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sso_lsr_eq {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  refine (sepConj_mono (ptsTo_uninit_of_full a xs) (Entails.refl _)).trans ?_
  refine (bupd_frame_r _ _).trans ?_
  rw [← haddr, ← ptsToUninit_add (by omega), hsum]
  exact Entails.refl _

private theorem sso_tail_to_uninit23 {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 22) :
    (ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> ptsToUninit (strPtr + 1#64) 23 := by
  have h1 : (ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
      ptsTo (strPtr + 1#64) .full (bs ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega)]
    have haddr : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      rw [bv64_add_ofNat_add strPtr 1 bs.length, Nat.add_comm]
    rw [haddr, ptsToU8]
  rw [← sepConj_assoc, h1]
  apply ptsTo_merge_uninit
  · simp only [List.length_append, List.length_singleton]
    rw [bv64_add_ofNat_add strPtr 1 (bs.length + 1)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

private theorem sso_parts_to_uninit24 {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> ptsToUninit strPtr 24 := by
  refine Entails.trans ?_ (libcxxStringAt_sso_to_uninit24 (strPtr := strPtr) (bs := bs))
  dsimp only [LibcxxStringSsoAt]
  sep_frame

private theorem long_parts_to_free_parts {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {dataPtr : BitVec 64}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap) ⊢
      |==> (ptsToUninit strPtr 24 ∗ ptsToUninit dataPtr cap ∗ block dataPtr cap) := by
  refine Entails.trans ?_
    ((libcxxStringAt_long_to_free_parts (block := block) (strPtr := strPtr)
      (bs := bs) (cap := cap) (dataPtr := dataPtr)).trans ?_)
  · dsimp only [LibcxxStringLongAt]; sep_frame
  · apply bupd_mono; sep_frame

private theorem long_buf_to_uninit {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length < cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap := by
  apply ptsTo_merge_uninit
  · simp only [List.length_append, List.length_singleton]
  · simp only [List.length_append, List.length_singleton]; omega
  · have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega

private theorem sso_shrink_prepare {strPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length ≤ 22) (hn : n ≤ bs.length) :
    (ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> (ptsTo (strPtr + 1#64) .full (bs.take n) ∗
            ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 n) 1 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have htake : (bs.take n).length = n := by simp [hn]
  have hdrop : (bs.drop n).length = bs.length - n := by simp
  have hsplit : ptsTo (strPtr + 1#64) .full bs =
      (ptsTo (strPtr + 1#64) .full (bs.take n) ∗
       ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n)) := by
    have h1 := ptsTo_append (addr := strPtr + 1#64) (dq := .full)
      (bs1 := bs.take n) (bs2 := bs.drop n) (by rw [htake, hdrop]; omega)
    rw [List.take_append_drop, htake] at h1
    exact h1
  have htail_eq :
      (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n) ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
      ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) := by
    rw [ptsTo_append (by simp [hdrop]; omega), hdrop, ptsToU8]
    have ha : strPtr + 1#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 (bs.length - n) =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha]
  have hmerge :
      (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 n) (1 + (22 - n)) := by
    apply ptsTo_merge_uninit
    · simp only [List.length_append, List.length_singleton, hdrop]
      rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · simp only [List.length_append, List.length_singleton, hdrop]; omega
    · omega
  rw [hsplit, sepConj_assoc, ← sepConj_assoc (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n)), htail_eq]
  refine (sepConj_mono (Entails.refl _) hmerge).trans ?_
  refine (bupd_frame_l _ _).trans ?_
  rw [ptsToUninit_add (by omega)]
  have ha2 : strPtr + 1#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 1 =
      strPtr + BitVec.ofNat 64 (n + 2) := by
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  rw [ha2]
  exact Entails.refl _

private theorem long_shrink_prepare {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap n : Nat}
    (hlen : bs.length < cap) (hn : n ≤ bs.length)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> (ptsTo dataPtr .full (bs.take n) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 n) 1 ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (n + 1)) (cap - (n + 1))) := by
  have hcap64 : cap ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  have htake : (bs.take n).length = n := by simp [hn]
  have hdrop : (bs.drop n).length = bs.length - n := by simp
  have hsplit : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full (bs.take n) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8])) := by
    have h1 := ptsTo_append (addr := dataPtr) (dq := .full)
      (bs1 := bs.take n) (bs2 := bs.drop n ++ [0#8]) (by simp [htake, hdrop]; omega)
    rw [← List.append_assoc, List.take_append_drop, htake] at h1
    exact h1
  have hmerge :
      (ptsTo (dataPtr + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 n) (1 + (cap - (n + 1))) := by
    apply ptsTo_merge_uninit
    · simp only [List.length_append, List.length_singleton, hdrop]
      rw [bv64_add_ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · simp only [List.length_append, List.length_singleton, hdrop]; omega
    · omega
  rw [hsplit, sepConj_assoc]
  refine (sepConj_mono (Entails.refl _) hmerge).trans ?_
  refine (bupd_frame_l _ _).trans ?_
  rw [ptsToUninit_add (by omega), bv64_add_ofNat_add]
  exact Entails.refl _

private def ssoAllBytes (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem sso_bytes24_borrow_hdr {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full (((ssoAllBytes bs slack).drop 1).take 7) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytes bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytes bs slack) 16)) := by
  let all := ssoAllBytes bs slack
  let w1 := Arm64.word64OfBytesLE all 8
  let w2 := Arm64.word64OfBytesLE all 16
  have hall_len : all.length = 24 := by
    simp only [all, ssoAllBytes, List.length_append, List.length_singleton]; omega
  have hleft :
      ptsTo strPtr .full all =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    have h1 : all =
        ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]) ++ slack := rfl
    have h2 : ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]) =
        ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ [0#8] := rfl
    rw [h1, ptsTo_append (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [h2, ptsTo_append (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [ptsTo_append (by simp only [List.length_singleton]; omega)]
    have ha1 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)]).length =
        strPtr + 1#64 := rfl
    have ha2 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ bs).length =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      simp only [List.length_append, List.length_singleton, Nat.add_comm]
    have ha3 : strPtr +
        BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]).length =
        strPtr + BitVec.ofNat 64 (bs.length + 2) := by
      simp only [List.length_append, List.length_singleton]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha1, ha2, ha3]
    simp only [ptsToU8]
    sep_perm
  have hsplit_all :
      all = [BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++
        Arm64.leBytes64 w1 ++ Arm64.leBytes64 w2 := by
    have hw1 : Arm64.leBytes64 w1 = (all.drop 8).take 8 :=
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)
    have hw2 : Arm64.leBytes64 w2 = (all.drop 16).take 8 :=
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)
    rw [hw1, hw2]
    have h0 : all.take 1 = [BitVec.ofNat 8 (bs.length * 2)] := by simp [all, ssoAllBytes]
    have h1 : all.take 1 ++ (all.drop 1).take 7 = all.take 8 := by rw [← List.take_add]
    have h2 : all.take 8 ++ (all.drop 8).take 8 = all.take 16 := by rw [← List.take_add]
    have h3 : all.take 16 ++ (all.drop 16).take 8 = all.take 24 := by rw [← List.take_add]
    rw [← h0, h1, h2, h3, List.take_of_length_le (by omega)]
  have hmid_len : ((all.drop 1).take 7).length = 7 := by simp [hall_len]
  have hw1_len : (Arm64.leBytes64 w1).length = 8 := byteLen_leBytes64 w1
  have hw2_len : (Arm64.leBytes64 w2).length = 8 := byteLen_leBytes64 w2
  have hright :
      ptsTo strPtr .full all =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full ((all.drop 1).take 7) ∗
       ptsToU64 (strPtr + 8#64) .full w1 ∗
       ptsToU64 (strPtr + 16#64) .full w2) := by
    have h0 : ptsTo strPtr .full all =
        ptsTo strPtr .full
          ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++
            Arm64.leBytes64 w1 ++ Arm64.leBytes64 w2) := congrArg (ptsTo strPtr .full) hsplit_all
    rw [h0]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hmid_len, hw1_len, hw2_len]; omega)]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hmid_len, hw1_len]; omega)]
    rw [ptsTo_append (by simp only [List.length_singleton, hmid_len]; omega)]
    have hb1 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)]).length =
        strPtr + 1#64 := rfl
    have hb8 : strPtr +
        BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7).length =
        strPtr + 8#64 := by simp only [List.length_append, List.length_singleton, hmid_len]
    have hb16 : strPtr +
        BitVec.ofNat 64
          ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++ Arm64.leBytes64 w1).length =
        strPtr + 16#64 := by
      simp only [List.length_append, List.length_singleton, hmid_len, hw1_len]
    rw [hb1, hb8, hb16]
    simp only [ptsToU8, ptsToU64]
    sep_perm
  exact hleft.symm.trans hright

/-! ## 2. No-Exceptions Abort & Throw Helpers (7 Atoms) -/

/-- `std::__throw_bad_alloc()` (`_ZSt17__throw_bad_allocv`, 5 insns). -/
theorem std_throw_bad_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hven : pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_throw_bad_allocAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hva
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZSt17__throw_bad_allocv"]
theorem std_throw_bad_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZSt17__throw_bad_allocv" = pl.atomAddr std_throw_bad_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hven : pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZSt17__throw_bad_allocv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_throw_bad_alloc_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__throw_length_error(const char*)` (6 insns). -/
theorem std_1_throw_length_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hva
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNSt3__120__throw_length_errorB9nqn220108EPKc"]
theorem std_1_throw_length_error_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_1_throw_length_error_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__throw_out_of_range(const char*)` (6 insns). -/
theorem std_1_throw_out_of_range_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hva
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc"]
theorem std_1_throw_out_of_range_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_1_throw_out_of_range_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__basic_string_common<true>::__throw_length_error()` (5 insns). -/
theorem basic_string_common_throw_length_error_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hcallee
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv"]
theorem basic_string_common_throw_length_error_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv" =
      pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_common_throw_length_error_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_common_throw_length_error_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_common_throw_length_error_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_length_error_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::__basic_string_common<true>::__throw_out_of_range()` (5 insns). -/
theorem basic_string_common_throw_out_of_range_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hcallee
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv"]
theorem basic_string_common_throw_out_of_range_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv" =
      pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_common_throw_out_of_range_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_common_throw_out_of_range_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_common_throw_out_of_range_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_out_of_range_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::basic_string<char>::__throw_length_error()` (5 insns). -/
theorem basic_string_throw_length_error_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hcallee
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"]
theorem basic_string_throw_length_error_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" =
      pl.atomAddr std_1_basic_string_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_throw_length_error_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_throw_length_error_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_throw_length_error_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_length_error_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::basic_string<char>::__throw_out_of_range()` (5 insns). -/
theorem basic_string_throw_out_of_range_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [cxxAbortCallSpec]; sym_stack_alloc 16; sym_steps; sym_call hcallee
  exact Reaches.mono_pre (by sep_perm) (Reaches.false_left _ _ _)

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev"]
theorem basic_string_throw_out_of_range_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev" =
      pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_throw_out_of_range_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_throw_out_of_range_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_throw_out_of_range_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_out_of_range_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-! ## 3. `basic_string<char>::~basic_string()` D2 -/

/-- Parametric deallocation contract for `_ZdlPvm(ptr, cap)` (`operator delete(void*, size_t)`). -/
@[expose] def cxxDeleteBlockSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap ∗ heapPre
  post := fun _ _ => heapPost

#derive_abi_frames cxxDeleteBlockSpec

/-- AAPCS64 contract for `std::__1::basic_string<char>::~basic_string()` D2
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev`):
    reclaims `ptsToUninit rb.x0 24` and frees the heap buffer in Long mode. -/
@[expose] def libcxxStringDtorSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (freeStack : Nat := 0) : AbiSpec where
  stackNeed := freeStack
  pre := fun rb => LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ => ptsToUninit rb.x0 24 ∗ heapPost

#derive_abi_frames libcxxStringDtorSpec

/-- Budget-aware AAPCS64 contract for `~basic_string()` D2 composing directly with `mallocng`'s
    `freeBlockBudgetSpec`. -/
@[expose] def libcxxStringDtorBudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (freeStack : Nat := 0) : AbiSpec :=
  libcxxStringDtorSpec (heap physAvail slotsAvail)
    (∃ₛ phys', ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail) block bs freeStack

#derive_abi_frames libcxxStringDtorBudgetSpec

/-- `string_std_1_basic_string_basic_stringAtom` (`~basic_string()` D2, 8 insns). -/
theorem libcxx_string_dtor_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (freeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_stringAtom.id) ctx
      (libcxxStringDtorSpec heapPre heapPost block bs freeStack) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [libcxxStringDtorSpec, LibcxxStringAt]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    sym_steps
    sym_branch hbr
    · exfalso; rw [sso_tag_byte_getLsbD0 hlen] at hbr; cases hbr
    · sym_bupd [sso_parts_to_uninit24 (strPtr := rb0.x0) (bs := bs) hlen]
      sep_apply hheap
      sym_ret
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps
      sym_bupd [long_parts_to_free_parts (block := block) heven hcap hlen hne hva]
      sym_call (hdel dataPtr cap)
    · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at hbr; cases hbr

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev"]
theorem libcxx_string_dtor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (freeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev" =
      pl.atomAddr string_std_1_basic_string_basic_stringAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev")
      ctx (libcxxStringDtorSpec heapPre heapPost block bs freeStack) :=
  hsym ▸ libcxx_string_dtor_atom_ok heapPre heapPost block bs freeStack hcode hven hdel hheap

/-- Budget-aware specialization composing with `operator_delete_sized_sym_ok` and
    `Mallocng.freeBlockBudgetSpec`. -/
theorem libcxx_string_dtor_budget_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail freeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAvail slotsAvail freeStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_stringAtom.id) ctx
      (libcxxStringDtorBudgetSpec heap block bs physAvail slotsAvail freeStack) := by
  refine libcxx_string_dtor_atom_ok
    (heap physAvail slotsAvail)
    (∃ₛ phys', ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail)
    block bs freeStack hcode hven ?_ ?_
  · intro ptr cap
    refine AbiCallOk.conseq
      (spec := freeBlockBudgetSpec heap block ptr cap physAvail slotsAvail freeStack)
      (Nat.le_refl _)
      (fun _ => by dsimp only [freeBlockBudgetSpec, cxxDeleteBlockSpec]; exact Entails.refl _)
      (fun _ _ => ?_) (hdel ptr cap)
    dsimp only [freeBlockBudgetSpec, cxxDeleteBlockSpec]
    refine Entails.trans ?_
      (sepExists_intro (fun phys' => ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail)
        (physAvail + Pure.freePhysRefund cap))
    sep_frame
  · refine Entails.trans ?_
      (sepExists_intro (fun phys' => ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail) physAvail)
    sep_frame

/-! ## 4. `basic_string<char>::operator=(char)` -/

/-- AAPCS64 contract for `std::__1::basic_string<char>::operator=(char)` (`stackNeed := 0`):
    overwrites any SSO or Long string in place with `[c]` and returns `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignCharSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => LibcxxStringAt block rb.x0 bs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 [rb.x1.truncate 8]

#derive_abi_frames libcxxStringAssignCharSpec

/-- `std_1_basic_string_operatorAtom` (`operator=(char)`, 12 insns). -/
theorem libcxx_string_assign_char_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_operatorAtom.id) ctx
      (libcxxStringAssignCharSpec block bs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [libcxxStringAssignCharSpec, LibcxxStringAt]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    sym_steps
    sym_branch hbr
    · exfalso; rw [sso_tag_byte_getLsbD0 hlen] at hbr; cases hbr
    · sym_bupd [sso_tail_to_uninit23 (strPtr := rb0.x0) (bs := bs) hlen]
      sep_rw [ptsToUninit_add (addr := rb0.x0 + 1#64) (m := 1) (n := 22) (by omega)]
      sep_rw [ptsToUninit_add (addr := rb0.x0 + 1#64 + 1#64) (m := 1) (n := 21) (by omega)]
      sym_steps
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (libcxxStringAt_of_sso block rb0.x0 [rb0.x1.truncate 8])
      dsimp only [LibcxxStringSsoAt, ptsToU8]
      have ha3 : rb0.x0 + 1#64 + 1#64 + 1#64 = rb0.x0 + BitVec.ofNat 64 (1 + 2) := by bv_solve
      have ha2 : rb0.x0 + 1#64 + 1#64 = rb0.x0 + BitVec.ofNat 64 (1 + 1) := by bv_solve
      rw [ha3, ha2]
      sep_frame
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_bupd [long_buf_to_uninit (dataPtr := dataPtr) (bs := bs) (cap := cap) hlen hva]
      have hcap64 : cap ≤ 2 ^ 64 := by
        have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
        omega
      have hsplit_u : ptsToUninit dataPtr cap =
          (ptsToUninit dataPtr 1 ∗ ptsToUninit (dataPtr + 1#64) 1 ∗
           ptsToUninit (dataPtr + 2#64) (cap - 2)) := by
        have h1 := ptsToUninit_add (addr := dataPtr) (m := 1) (n := cap - 1) (by omega)
        have h2 := ptsToUninit_add (addr := dataPtr + 1#64) (m := 1) (n := cap - 2) (by omega)
        have hcap1 : 1 + (cap - 1) = cap := by omega
        have hcap2 : 1 + (cap - 2) = cap - 1 := by omega
        have ha : dataPtr + 1#64 + 1#64 = dataPtr + 2#64 := by bv_solve
        rw [hcap1] at h1; rw [hcap2, ha] at h2; rw [h1, h2]
      sep_rw [hsplit_u]
      sym_steps
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_
        (libcxxStringAt_of_long block rb0.x0 [rb0.x1.truncate 8] cap dataPtr)
      dsimp only [LibcxxStringLongAt]
      have h2b : (ptsTo dataPtr .full [rb0.x1.truncate 8] ∗
          ptsTo (dataPtr + 1#64) .full [0#8]) =
          ptsTo dataPtr .full ([rb0.x1.truncate 8] ++ [0#8]) := by
        rw [ptsTo_append (by simp)]; rfl
      sep_rw [h2b]
      have ha2 : dataPtr + 2#64 = dataPtr + BitVec.ofNat 64 (1 + 1) := by bv_solve
      rw [ha2]
      sep_frame
      exact ⟨heven, hcap, by omega, hne, hva⟩
    · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at hbr; cases hbr

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc"]
theorem libcxx_string_assign_char_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc" =
      pl.atomAddr std_1_basic_string_operatorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc")
      ctx (libcxxStringAssignCharSpec block bs) :=
  hsym ▸ libcxx_string_assign_char_atom_ok block bs hcode

/-! ## 5. `basic_string<char>::at(size_t)` (Mutable & Const) -/

/-- AAPCS64 in-bounds contract for `std::__1::basic_string<char>::at(size_t pos)`
    (both mutable and `const` overloads, `stackNeed := 0`). -/
@[expose] def libcxxStringAtSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat < bs.length⌝ ∗ LibcxxStringAt block rb.x0 bs
  post := fun rb rb' =>
    (⌜rb'.x0 = rb.x0 + 1#64 + rb.x1⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
    (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
      ⌜rb'.x0 = dataPtr + rb.x1⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)

#derive_abi_frames libcxxStringAtSpec

/-- `std_1_basic_string_atAtom` (mutable `char& at(size_t)`, 15 insns). -/
theorem libcxx_string_at_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block bs) := by
  sym_open_inv as ⟨hpos⟩
  dsimp only [LibcxxStringAt]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    sep_rw [sso_bytes24_borrow_hdr hlen hslack]
    sym_steps
    sym_branch hbr
    · exfalso
      rw [sso_tag_byte_getLsbD0 hlen] at hbr
      simp only [Bool.not_false, ↓reduceIte,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen] at hbr
      bv_solve
    · sym_steps
      sep_rw [(sso_bytes24_borrow_hdr hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack]
      sym_or_left
      sym_ret
      · intro h0; exfalso
        have h := sso_tag_byte_getLsbD0 hlen
        rw [show (BitVec.ofNat 8 (bs.length * 2))[0] =
            (BitVec.ofNat 8 (bs.length * 2)).getLsbD 0 from rfl, h] at h0
        cases h0
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [LibcxxStringSsoAt]; sep_frame
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · exfalso
      rw [long_capWord_byte0_getLsbD0 cap] at hbr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      bv_solve
    · sym_steps
      sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_or_right
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_
        (sepExists_intro (fun c => ∃ₛ d, ⌜_⌝ ∗ LibcxxStringLongAt block rb0.x0 bs c d) cap)
      refine Entails.trans ?_
        (sepExists_intro (fun d => ⌜_⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap d) dataPtr)
      dsimp only [LibcxxStringLongAt]
      sep_frame

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm"]
theorem libcxx_string_at_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
      pl.atomAddr std_1_basic_string_atAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm")
      ctx (libcxxStringAtSpec block bs) :=
  hsym ▸ libcxx_string_at_atom_ok block bs hcode

/-- `string_std_1_basic_string_atAtom` (const `const char& at(size_t) const`, 15 insns). -/
theorem libcxx_string_at_const_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block bs) := by
  sym_open_inv as ⟨hpos⟩
  dsimp only [LibcxxStringAt]
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    sep_rw [sso_bytes24_borrow_hdr hlen hslack]
    sym_steps
    sym_branch hbr
    · exfalso
      rw [sso_tag_byte_getLsbD0 hlen] at hbr
      simp only [Bool.not_false, ↓reduceIte,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen] at hbr
      bv_solve
    · sym_steps
      sep_rw [(sso_bytes24_borrow_hdr hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack]
      sym_or_left
      sym_ret
      · intro h0; exfalso
        have h := sso_tag_byte_getLsbD0 hlen
        rw [show (BitVec.ofNat 8 (bs.length * 2))[0] =
            (BitVec.ofNat 8 (bs.length * 2)).getLsbD 0 from rfl, h] at h0
        cases h0
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [LibcxxStringSsoAt]; sep_frame
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · exfalso
      rw [long_capWord_byte0_getLsbD0 cap] at hbr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      bv_solve
    · sym_steps
      sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_or_right
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_
        (sepExists_intro (fun c => ∃ₛ d, ⌜_⌝ ∗ LibcxxStringLongAt block rb0.x0 bs c d) cap)
      refine Entails.trans ?_
        (sepExists_intro (fun d => ⌜_⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap d) dataPtr)
      dsimp only [LibcxxStringLongAt]
      sep_frame

@[fn_spec "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm"]
theorem libcxx_string_at_const_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
      pl.atomAddr string_std_1_basic_string_atAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm")
      ctx (libcxxStringAtSpec block bs) :=
  hsym ▸ libcxx_string_at_const_atom_ok block bs hcode

/-! ## 6. `basic_string<char>::assign(const char*, size_t)` & `basic_string<char>::resize(size_t, char)` -/

/-- `string_std_1_basic_string_assign_s12Atom` (`assign(const char*, size_t)`, 1 insn):
    polymorphic `b __assign_external(const char*, size_t)` tail-call trampoline. -/
theorem libcxx_string_assign_ptr_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s12Atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  sym_call hcallee

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm"]
theorem libcxx_string_assign_ptr_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm" =
      pl.atomAddr string_std_1_basic_string_assign_s12Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm")
      ctx spec :=
  hsym ▸ libcxx_string_assign_ptr_len_atom_ok hcode hven hdef hcallee

/-- Parametric AAPCS64 contract for `std::__1::basic_string<char>::append(size_t count, char c)`. -/
@[expose] def libcxxStringAppendFillSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜countGuard rb.x1.toNat⌝ ∗ LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗ heapPost

#derive_abi_frames libcxxStringAppendFillSpec

/-- Zero-stack, zero-callee AAPCS64 contract for shrinking `basic_string<char>::resize(n, c)`
    when `n ≤ bs.length` (`stackNeed := 0`). -/
@[expose] def libcxxStringResizeShrinkSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat ≤ bs.length⌝ ∗ LibcxxStringAt block rb.x0 bs
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 (bs.take rb.x1.toNat)

#derive_abi_frames libcxxStringResizeShrinkSpec

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::resize(size_t n, char c)`:
    shrinks in place when `n ≤ bs.length` and delegates to `append(n - bs.length, c)` when
    `bs.length < n`. -/
@[expose] def libcxxStringResizeSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (appendStack : Nat := 0) : AbiSpec where
  stackNeed := appendStack
  pre := fun rb =>
    ⌜bs.length < rb.x1.toNat → countGuard (rb.x1.toNat - bs.length)⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0
      (if rb.x1.toNat ≤ bs.length then bs.take rb.x1.toNat
       else bs ++ List.replicate (rb.x1.toNat - bs.length) (rb.x2.truncate 8)) ∗
    heapPost

#derive_abi_frames libcxxStringResizeSpec

private theorem sso_pack_shrunk {block : BitVec 64 → Nat → SepProp}
    {strPtr nBv : BitVec 64} {tagByte : BitVec 8} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hle : nBv.toNat ≤ bs.length)
    (htag : tagByte = BitVec.ofNat 8 (nBv.toNat * 2)) :
    (ptsTo strPtr .full [tagByte] ∗
     ptsTo (strPtr + 1#64) .full (bs.take nBv.toNat) ∗
     ptsTo (strPtr + 1#64 + nBv) .full [BitVec.truncate 8 0#64] ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (nBv.toNat + 2)) (22 - nBv.toNat)) ⊢
      LibcxxStringAt block strPtr (bs.take nBv.toNat) := by
  refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr (bs.take nBv.toNat))
  dsimp only [LibcxxStringSsoAt, ptsToU8]
  have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
  have ha1 : strPtr + 1#64 + nBv = strPtr + BitVec.ofNat 64 (nBv.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [htake, htag, ha1]
  sep_frame

private theorem sso_lsl1_tag {nBv : BitVec 64} (_hle : nBv.toNat ≤ 22) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 nBv) <<< 1))
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 nBv) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 31 - 1)) <<< 1))))) =
      BitVec.ofNat 8 (nBv.toNat * 2) := by
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, decide_true,
    Bool.and_self, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem long_pack_shrunk {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr nBv : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length < cap)
    (hle : nBv.toNat ≤ bs.length) (hne : dataPtr ≠ 0#64)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full nBv ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs.take nBv.toNat) ∗
     ptsTo (dataPtr + nBv) .full [BitVec.truncate 8 0#64] ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (nBv.toNat + 1)) (cap - (nBv.toNat + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringAt block strPtr (bs.take nBv.toNat) := by
  refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr (bs.take nBv.toNat) cap dataPtr)
  dsimp only [LibcxxStringLongAt]
  have hcap64 : cap ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
  have hx : BitVec.ofNat 64 nBv.toNat = nBv := by simp
  have hjoin : (ptsTo dataPtr .full (bs.take nBv.toNat) ∗
      ptsTo (dataPtr + nBv) .full [0#8]) =
      ptsTo dataPtr .full (bs.take nBv.toNat ++ [0#8]) := by
    rw [ptsTo_append (by rw [htake]; simp; omega), htake, hx]
  have h0 : BitVec.truncate 8 0#64 = 0#8 := rfl
  rw [h0, htake, hx]
  sep_rw [hjoin]
  sep_frame
  exact ⟨heven, hcap, by omega, hne, hva⟩

private theorem sso_parts_to_stringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 22) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      LibcxxStringAt block strPtr bs := by
  refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr bs)
  dsimp only [LibcxxStringSsoAt]; sep_frame

private theorem long_parts_to_stringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : bs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringAt block strPtr bs := by
  refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr)
  dsimp only [LibcxxStringLongAt]; sep_frame

/-- `std_1_basic_string_resizeAtom` (`resize(n, c)`, 18 insns) satisfies
    `libcxxStringResizeSpec` (both in-place shrink and `append`-delegating grow). -/
theorem libcxx_string_resize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (countGuard : Nat → Prop) (appendStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false)
    (happend : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec heapPre heapPost block bs countGuard appendStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx
      (libcxxStringResizeSpec heapPre heapPost block bs countGuard appendStack) := by
  sym_open_inv LibcxxStringAt as ⟨hguard⟩
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    sep_rw [sso_bytes24_borrow_hdr hlen hslack]
    sym_steps
    sym_branch hbr
    · have hle : rb0.x1.toNat ≤ bs.length := by
        rw [sso_tag_byte_getLsbD0 hlen] at hbr
        simp only [Bool.not_false, ↓reduceIte,
          show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen] at hbr
        bv_solve
      sep_rw [(sso_bytes24_borrow_hdr hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack]
      sym_branch htag
      · exfalso; rw [sso_tag_byte_getLsbD0 hlen] at htag; cases htag
      · sym_bupd [sso_shrink_prepare (strPtr := rb0.x0) (bs := bs) (n := rb0.x1.toNat) hlen hle]
        have hx1 : BitVec.ofNat 64 rb0.x1.toNat = rb0.x1 := by simp
        rw [hx1]
        sym_steps
        sep_apply (sso_pack_shrunk (block := block) hlen hle (sso_lsl1_tag (by omega)))
        sep_apply hheap
        simp only [hle, ↓reduceIte]
        sym_ret
        rw [htag]; simp only [Bool.not_false, ↓reduceIte]
        exact (sepConj_elim_right _ _).trans (bupd_intro _)
    · have hgt : bs.length < rb0.x1.toNat := by
        rw [sso_tag_byte_getLsbD0 hlen] at hbr
        simp only [Bool.not_false, ↓reduceIte,
          show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen] at hbr
        bv_solve
      sep_rw [(sso_bytes24_borrow_hdr hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack]
      sym_steps
      have hlen_bv :
          (if (!(BitVec.ofNat 8 (bs.length * 2)).getLsbD 0) = true then
            if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
              (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 >>> 1
            else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
              ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64).sshiftRight 1
            else (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 >>> 1 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)
            else word64OfBytesLE (ssoAllBytes bs slack) 8) = BitVec.ofNat 64 bs.length := by
        rw [sso_tag_byte_getLsbD0 hlen]
        simp only [Bool.not_false, ↓reduceIte,
          show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen]
      rw [hlen_bv]
      have hdiff : (rb0.x1 - BitVec.ofNat 64 bs.length).toNat = rb0.x1.toNat - bs.length := by
        bv_solve
      have hcg : countGuard (rb0.x1 - BitVec.ofNat 64 bs.length).toNat := hdiff ▸ hguard hgt
      sep_apply (sso_parts_to_stringAt (block := block) hlen)
      simp only [show ¬(rb0.x1.toNat ≤ bs.length) by omega, ↓reduceIte, ← hdiff]
      sym_call happend
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · have hle : rb0.x1.toNat ≤ bs.length := by
        rw [long_capWord_byte0_getLsbD0 cap] at hbr
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
        bv_solve
      sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_branch htag
      · sym_bupd [long_shrink_prepare (dataPtr := dataPtr) (bs := bs)
          (cap := cap) (n := rb0.x1.toNat) hlen hle hva]
        have hx1 : BitVec.ofNat 64 rb0.x1.toNat = rb0.x1 := by simp
        rw [hx1]
        sym_steps
        sep_apply (long_pack_shrunk (block := block) heven hcap hlen hle hne hva)
        sep_apply hheap
        simp only [hle, ↓reduceIte]
        sym_ret
        rw [htag]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (sepConj_elim_right _ _).trans (bupd_intro _)
      · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at htag; cases htag
    · have hgt : bs.length < rb0.x1.toNat := by
        rw [long_capWord_byte0_getLsbD0 cap] at hbr
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
        bv_solve
      sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_steps
      have hlen_bv : ∀ e : BitVec 64,
          (if (!((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).getLsbD 0) = true then
            e else BitVec.ofNat 64 bs.length) = BitVec.ofNat 64 bs.length := by
        intro e
        rw [long_capWord_byte0_getLsbD0 cap]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hlen_bv]
      have hdiff : (rb0.x1 - BitVec.ofNat 64 bs.length).toNat = rb0.x1.toNat - bs.length := by
        bv_solve
      have hcg : countGuard (rb0.x1 - BitVec.ofNat 64 bs.length).toNat := hdiff ▸ hguard hgt
      sep_apply (long_parts_to_stringAt (block := block) heven hcap hlen hne hva)
      simp only [show ¬(rb0.x1.toNat ≤ bs.length) by omega, ↓reduceIte, ← hdiff]
      sym_call happend

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc"]
theorem libcxx_string_resize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (countGuard : Nat → Prop) (appendStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
      pl.atomAddr std_1_basic_string_resizeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false)
    (happend : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec heapPre heapPost block bs countGuard appendStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc")
      ctx (libcxxStringResizeSpec heapPre heapPost block bs countGuard appendStack) :=
  hsym ▸ libcxx_string_resize_atom_ok
    heapPre heapPost block bs countGuard appendStack hcode hven hdef happend hheap

/-- Zero-stack, zero-callee specialization of `resize(n, c)` for shrinking (`n ≤ bs.length`). -/
theorem libcxx_string_resize_shrink_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx
      (libcxxStringResizeShrinkSpec block bs) := by
  sym_open_inv LibcxxStringAt as ⟨hle⟩
  sym_split_or
  · sym_open_inv LibcxxStringSsoAt as ⟨hlen⟩
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    sep_rw [sso_bytes24_borrow_hdr hlen hslack]
    sym_steps
    sym_branch hbr
    · sep_rw [(sso_bytes24_borrow_hdr hlen hslack).symm]
      sym_bupd [ptsTo_uninit_of_full (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) slack]
      rw [hslack]
      sym_branch htag
      · exfalso; rw [sso_tag_byte_getLsbD0 hlen] at htag; cases htag
      · sym_bupd [sso_shrink_prepare (strPtr := rb0.x0) (bs := bs) (n := rb0.x1.toNat) hlen hle]
        have hx1 : BitVec.ofNat 64 rb0.x1.toNat = rb0.x1 := by simp
        rw [hx1]
        sym_steps
        sep_apply (sso_pack_shrunk (block := block) hlen hle (sso_lsl1_tag (by omega)))
        sym_ret
        rw [htag]; simp only [Bool.not_false, ↓reduceIte]
        exact (sepConj_elim_right _ _).trans (bupd_intro _)
    · exfalso
      rw [sso_tag_byte_getLsbD0 hlen] at hbr
      simp only [Bool.not_false, ↓reduceIte,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, sso_lsr_eq hlen] at hbr
      bv_solve
  · sym_open_inv LibcxxStringLongAt as ⟨cap, dataPtr, heven, hcap, hlen, hne, hva⟩
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    sep_rw [ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)]
    sym_steps
    sym_branch hbr
    · sep_rw [(ptsToU64_split_byte0 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64)).symm]
      sym_branch htag
      · sym_bupd [long_shrink_prepare (dataPtr := dataPtr) (bs := bs)
          (cap := cap) (n := rb0.x1.toNat) hlen hle hva]
        have hx1 : BitVec.ofNat 64 rb0.x1.toNat = rb0.x1 := by simp
        rw [hx1]
        sym_steps
        sep_apply (long_pack_shrunk (block := block) heven hcap hlen hle hne hva)
        sym_ret
        rw [htag]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (sepConj_elim_right _ _).trans (bupd_intro _)
      · exfalso; rw [long_capWord_byte0_getLsbD0 cap] at htag; cases htag
    · exfalso
      rw [long_capWord_byte0_getLsbD0 cap] at hbr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      bv_solve

theorem libcxx_string_resize_shrink_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
      pl.atomAddr std_1_basic_string_resizeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc")
      ctx (libcxxStringResizeShrinkSpec block bs) :=
  hsym ▸ libcxx_string_resize_shrink_atom_ok block bs hcode

end VerifiedLibraries.Libcxx

end
