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
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.InvFrame
import ProofLib.SymExec.Stepper

/-!
# LLVM `libc++` `basic_string<char>::__grow_by_and_replace` Proof

Machine-code `AbiCallOk` proof over abstract `pl : LinkPlacement` for
`std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`
(`std_1_basic_string_grow_by_and_replaceAtom`, 83 instructions, 6 relocations):

- Computes `newCap = growByAndReplaceCap curCap (old_cap + delta_cap)` where `curCap` is read
  from `*this` (`22` in SSO mode, `cap - 1` in Long mode) and rounded up via `Pure.alignAllocSize`.
- Discharges `_Znwm`, both conditional `memmove` calls (prefix `bs.take n_copy` and suffix
  `bs.drop (n_copy + n_del)`), the conditional `memcpy` call (`srcBs`), and the Long-mode
  `_ZdlPvm` call while proving `__throw_length_error` unreachable under `growByAndReplaceGuard`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust

/-! ## 1. Growth Capacity, Budget Bounds, & Capacity-Bounded Predicate -/

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++`
    `basic_string<char>::__grow_by_and_replace` given current usable capacity `curCap`
    (`22` in SSO mode, `cap - 1` in Long mode) and requested minimum usable capacity `reqCap`
    (`old_cap + delta_cap`): rounds `max reqCap (2 * curCap) + 1` up via `Pure.alignAllocSize`. -/
@[expose] def growByAndReplaceCap (curCap reqCap : Nat) : Nat :=
  Pure.alignAllocSize (max reqCap (2 * curCap))

theorem growByAndReplaceCap_eq {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    growByAndReplaceCap curCap reqCap = (max reqCap (2 * curCap) / 8 + 1) * 8 := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max reqCap (2 * curCap) := by omega
  have hne : (max reqCap (2 * curCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right hne]
  omega

theorem growByAndReplaceCap_even (curCap reqCap : Nat) :
    growByAndReplaceCap curCap reqCap % 2 = 0 :=
  Pure.alignAllocSize_even _

theorem growByAndReplaceCap_ge_48 {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    48 ≤ growByAndReplaceCap curCap reqCap := by
  rw [growByAndReplaceCap_eq hcur]
  omega

theorem growByAndReplaceCap_gt_req (curCap reqCap : Nat) :
    reqCap < growByAndReplaceCap curCap reqCap := by
  have h := Pure.alignAllocSize_ge (max reqCap (2 * curCap))
  unfold growByAndReplaceCap
  omega

theorem growByAndReplaceCap_le_double {curCap reqCap : Nat} (hcur : curCap ≤ reqCap) :
    growByAndReplaceCap curCap reqCap ≤ Pure.alignAllocSize (2 * reqCap) := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hle : max reqCap (2 * curCap) ≤ 2 * reqCap := by omega
  split <;> split <;> omega

/-- Worst-case physical-memory budget consumed by `__grow_by_and_replace` for any string
    whose current usable capacity satisfies `curCap ≤ req`: upper-bounds
    `Mallocng.Pure.mallocPhysCost c` over all `req < c ≤ Pure.alignAllocSize (2 * req)`,
    accounting for the drop in `mallocPhysCost` at `MMAP_THRESHOLD`. -/
@[expose] def growByAndReplaceMaxPhysCost (req : Nat) : Nat :=
  let maxNewCap := Pure.alignAllocSize (2 * req)
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then
    Mallocng.Pure.mallocPhysCost maxNewCap
  else
    max (min 1081344 (131072 + 48 * maxNewCap)) (Mallocng.Pure.mallocPhysCost maxNewCap)

/-- Worst-case VA-slot budget consumed by `__grow_by_and_replace` for any string whose
    current usable capacity satisfies `curCap ≤ req`: `12` when `req ≥ MMAP_THRESHOLD`
    (guaranteed individual `mmap`), `32` otherwise. -/
@[expose] def growByAndReplaceMaxSlotsCost (req : Nat) : Nat :=
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then 12 else 32

/-- Allocation budget guard for `__grow_by_and_replace` given available physical bytes
    `physAvail`, available VA slots `slotsAvail`, and requested minimum usable capacity `req`
    (`rb.x1.toNat + rb.x2.toNat`, with current usable capacity `≤ req`). -/
@[expose] def growByAndReplaceGuard (physAvail slotsAvail req : Nat) : Prop :=
  Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  growByAndReplaceMaxPhysCost req ≤ physAvail ∧
  growByAndReplaceMaxSlotsCost req ≤ slotsAvail

theorem mallocPhysCost_le_growByAndReplaceMaxPhysCost {req c : Nat}
    (hgt : req < c) (hle : c ≤ Pure.alignAllocSize (2 * req)) :
    Mallocng.Pure.mallocPhysCost c ≤ growByAndReplaceMaxPhysCost req := by
  unfold growByAndReplaceMaxPhysCost Mallocng.Pure.mallocPhysCost
  have hpage : ∀ a b : Nat, a ≤ b → Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
    intro a b hab
    unfold Arm64.Process.pageAlignUp Obj.pageSize
    omega
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq]
    have hc : ¬ c < Mallocng.Pure.MMAP_THRESHOLD := by omega
    have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
    rw [ite_eq_right hc, ite_eq_right hm]
    have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
    omega
  · rw [ite_eq_right hreq]
    by_cases hc : c < Mallocng.Pure.MMAP_THRESHOLD
    · rw [ite_eq_left hc]
      have h1 : min 1081344 (131072 + 48 * c) ≤
          min 1081344 (131072 + 48 * Pure.alignAllocSize (2 * req)) := by omega
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · rw [ite_eq_right hc]
      have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
      rw [ite_eq_right hm]
      have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem mallocSlotsCost_le_growByAndReplaceMaxSlotsCost {req c : Nat} (hgt : req < c) :
    Mallocng.Pure.mallocSlotsCost c ≤ growByAndReplaceMaxSlotsCost req := by
  unfold growByAndReplaceMaxSlotsCost Mallocng.Pure.mallocSlotsCost
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq, ite_eq_right (by omega)]
    exact Nat.le_refl _
  · rw [ite_eq_right hreq]
    split <;> omega

/-- Owning LLVM `libc++` `std::string` at `strPtr` whose current usable capacity (`22` in SSO
    mode, `cap - 1` in Long mode) is at most `capBound`.
    Required by `__grow_by_and_replace`, which reads `this->capacity()` from `*this` and allocates
    `alignAllocSize (max (old_cap + delta_cap) (2 * this->capacity()))`. -/
@[expose] def LibcxxStringCapLeAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) : SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

theorem libcxxStringCapLeAt_of_sso (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringCapLeAt block strPtr bs capBound :=
  sepOr_intro_left _ _

theorem libcxxStringCapLeAt_of_long (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {cap capBound : Nat} (dataPtr : BitVec 64)
    (hle : cap - 1 ≤ capBound) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      LibcxxStringCapLeAt block strPtr bs capBound := by
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  exact pure_sepConj_intro_left hle Entails.rfl

theorem libcxxStringCapLeAt_to_stringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringCapLeAt block strPtr bs capBound ⊢ LibcxxStringAt block strPtr bs := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  exact libcxxStringAt_of_long block strPtr bs cap dataPtr

theorem libcxxStringCapLeAt_mono (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {b1 b2 : Nat} (hle : b1 ≤ b2) :
    LibcxxStringCapLeAt block strPtr bs b1 ⊢ LibcxxStringCapLeAt block strPtr bs b2 := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun h => ?_
  exact libcxxStringCapLeAt_of_long block strPtr bs dataPtr (Nat.le_trans h hle)

/-! ## 2. Public `AbiSpec` Contracts -/

/-- Budgeted AAPCS64 contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(oldCap, deltaCap, oldSz, nCopy, nDel, nAdd, pNew)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc`,
    83 insns). Guarantees the resulting string is Long with `cap' > rb.x1 + rb.x2` and preserves
    the exact worst-case heap budget slack. -/
@[expose] def libcxxStringGrowByAndReplaceBudgetSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max newStack deleteStack
  pre := fun rb =>
    let req := rb.x1.toNat + rb.x2.toNat
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ req ∧
      22 < req ∧
      req < 2 ^ 64 ∧
      growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs req ∗
    ptsTo rb.x7 dq srcBs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let req := rb.x1.toNat + rb.x2.toNat
    let newBs := bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)
    (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
      ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb.x0 newBs cap' dataPtr') ∗
    ptsTo rb.x7 dq srcBs ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
        slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringGrowByAndReplaceBudgetSpec

/-- Parametric AAPCS64 contract for `__grow_by_and_replace` over caller-chosen `heapPre`/`heapPost`
    and `growGuard : Nat → Prop`, using `LibcxxStringCapLeAt` to bound the existing usable capacity
    by `rb.x1.toNat + rb.x2.toNat` (satisfied automatically at every `basic_string::append` call
    site, where `old_cap = this->capacity() < bs.length + srcBs.length = rb.x1 + rb.x2`). -/
@[expose] def libcxxStringGrowByAndReplaceCappedSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
      22 < rb.x1.toNat + rb.x2.toNat ∧
      rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
      growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0
      (bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringGrowByAndReplaceCappedSpec

/-! ## 3. Internal Arithmetic, BitVec, & SSO Word Helpers -/

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_sub_add_const (a : BitVec 64) (m n : Nat) (h : n ≤ m) :
    (a - BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a - BitVec.ofNat 64 (m - n) := by
  have hm : BitVec.ofNat 64 m = BitVec.ofNat 64 (m - n) + BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [hm]
  bv_omega

private theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 18446744073709551608#64).toNat = (x.toNat / 8) * 8 := by
  have hmask : (18446744073709551608#64 : BitVec 64) = ~~~7#64 := by decide
  rw [hmask]
  have h : (x &&& ~~~7#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    match i with
    | 0 => simp [hi]
    | 1 => simp [hi]
    | 2 => simp [hi]
    | k + 3 =>
      have hk : (7#64 : BitVec 64).getLsbD (k + 3) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 8 ≤ 2 ^ (k + 3) := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ k + 3)
          simpa using this
        have hdiv : 7 % 2 ^ 64 / 2 ^ (k + 3) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      have hge : ¬ (k + 3 < 3) := by omega
      have hadd : k + 3 - 3 = k := by omega
      have hcomm : 3 + k = k + 3 := by omega
      simp [hi, hge, hadd, hcomm]
      intro _; exact hk
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hlt : (x.toNat / 8) * 8 < 2 ^ 64 := by
    have := x.isLt; omega
  simpa [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hlt

private def ssoAll24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoAll24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoAll24 bs slack).length = 24 := by
  simp only [ssoAll24, List.length_append, List.length_singleton]
  omega

private theorem leBytes64_len (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := by
  simp [Arm64.leBytes64]

private theorem sso_to_words {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
  have hall_len : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have h1 :
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo strPtr .full (ssoAll24 bs slack) := by
    simp only [ssoAll24, ptsToU8]
    rw [ptsTo_append (by simp; omega)]
    rw [ptsTo_append (by simp; omega)]
    rw [ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_singleton, Nat.add_comm 1 bs.length]
    have h2 : bs.length + 1 + 1 = bs.length + 2 := by omega
    rw [h2, sepConj_assoc, sepConj_assoc]
  rw [h1]
  have h24 : ssoAll24 bs slack =
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    apply List.ext_getElem
    · simp [hall_len]
    · intro i hi1 hi2
      have hi : i < 24 := by omega
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by simp [hall_len]; omega),
            List.getElem_append_left (by simp [hall_len]; omega)]
        simp [List.getElem_take]
      · by_cases h16 : i < 16
        · rw [List.getElem_append_left (by simp [hall_len]; omega),
              List.getElem_append_right (by simp [hall_len]; omega)]
          simp only [List.length_take, List.length_drop, hall_len, Nat.sub_zero,
            show min 8 24 = 8 from rfl]
          have hidx : 8 + (i - 8) = i := by omega
          simp [List.getElem_take, List.getElem_drop, hidx]
        · rw [List.getElem_append_right (by simp [hall_len]; omega)]
          simp only [List.length_append, List.length_take, List.length_drop, hall_len,
            Nat.sub_zero, show min 8 24 = 8 from rfl, show min 8 (24 - 8) = 8 from rfl]
          have hidx : 16 + (i - (8 + 8)) = i := by omega
          simp [List.getElem_take, List.getElem_drop, hidx]
  conv => lhs; rw [h24]
  rw [ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_append, leBytes64_len, ptsToU64, sepConj_assoc]

private theorem sso_w0_byte0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
  have hall : (ssoAll24 bs slack).length = 24 := ssoAll24_length hlen hslack
  have hslice := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 0) (by omega)
  have h0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0))[0]'(by simp) =
      ((ssoAll24 bs slack).drop 0 |>.take 8)[0]'(by simp [hall]) := by
    simp [hslice]
  have hbyte0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0))[0]'(by simp) =
      (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8 :=
    Pure.leBytes64_byte0 _
  rw [hbyte0] at h0
  simpa [ssoAll24] using h0

private theorem sso_w0_b0_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8).getLsbD 0 = false := by
  rw [sso_w0_byte0 hlen hslack]
  exact sso_tag_byte_getLsbD0 hlen

private theorem sso_w0_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).getLsbD 0 = false := by
  have h := sso_w0_b0_lsb0 hlen hslack
  rw [BitVec.getLsbD_extractLsb'] at h
  simpa using h

private theorem sso_w0_trunc32_lsb0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)).getLsbD 0 = false := by
  rw [BitVec.getLsbD_setWidth]
  have h := sso_w0_lsb0 hlen hslack
  simpa [BitVec.getLsbD] using h

private theorem long_w0_lsb0 (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64).getLsbD 0 = true := by
  simp

private theorem long_w0_trunc32_lsb0 (cap : Nat) :
    (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64)).getLsbD 0 = true := by
  rw [BitVec.getLsbD_setWidth]
  simp

private theorem long_w0_mask {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) = BitVec.ofNat 64 cap := by
  have hmask : (18446744073709551614#64 : BitVec 64) = ~~~1#64 := by decide
  rw [hmask]
  exact long_capWord_mask heven

/-- Exact bitvector equivalence for `__grow_by_and_replace`'s capacity calculation (`+0x68..+0x98`)
    for any `curCap` with `22 ≤ curCap ≤ req` and `alignAllocSize (2 * req) ≤ MAX_MALLOC_REQ`. -/
private theorem grow_cap_bv_eq {curCap req : Nat}
    (hcur22 : 22 ≤ curCap) (hcur_le : curCap ≤ req)
    (hmax : Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let x8 := BitVec.ofNat 64 req
    let x9 := BitVec.ofNat 64 curCap
    let x10 := x9 <<< 1
    let mx := if decide (x10 < x8) = true then x8 else x10
    let rounded := (mx &&& 18446744073709551608#64) + 8#64
    let sat := if decide (9223372036854775795#64 < x9) = true then
      18446744073709551608#64 else rounded
    (if (sat == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else sat) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) := by
  have hreq_small : req < 2 ^ 40 := by
    have hge := Pure.alignAllocSize_ge (2 * req)
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax
    omega
  have hcur_small : curCap < 2 ^ 40 := by omega
  have h2cur_small : 2 * curCap < 2 ^ 64 := by omega
  have hx9_toNat : (BitVec.ofNat 64 curCap).toNat = curCap := Nat.mod_eq_of_lt (by omega)
  have hx10_eq : (BitVec.ofNat 64 curCap <<< 1) = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hx9_toNat, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hmx_eq :
      (if decide ((BitVec.ofNat 64 curCap <<< 1) < BitVec.ofNat 64 req) = true then
        BitVec.ofNat 64 req else BitVec.ofNat 64 curCap <<< 1) =
      BitVec.ofNat 64 (max req (2 * curCap)) := by
    rw [hx10_eq]
    by_cases hlt : 2 * curCap < req
    · have hbv : (BitVec.ofNat 64 (2 * curCap) < BitVec.ofNat 64 req) := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2cur_small, Nat.mod_eq_of_lt (by omega)]
        exact hlt
      simp [hbv, Nat.max_eq_left (by omega : 2 * curCap ≤ req)]
    · have hbv : ¬ (BitVec.ofNat 64 (2 * curCap) < BitVec.ofNat 64 req) := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2cur_small, Nat.mod_eq_of_lt (by omega)]
        exact hlt
      simp [hbv, Nat.max_eq_right (by omega : req ≤ 2 * curCap)]
  have hnot_sat : decide (9223372036854775795#64 < BitVec.ofNat 64 curCap) = false := by
    rw [decide_eq_false_iff_not, BitVec.lt_def, hx9_toNat]
    change ¬ (9223372036854775795 < curCap)
    omega
  have hrounded_eq :
      ((BitVec.ofNat 64 (max req (2 * curCap)) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) := by
    rw [growByAndReplaceCap_eq hcur22]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : max req (2 * curCap) < 2 ^ 64)]
    change ((max req (2 * curCap) / 8 * 8 + 8) % 2 ^ 64) =
      ((max req (2 * curCap) / 8 + 1) * 8) % 2 ^ 64
    congr 1; omega
  have hne24 : (BitVec.ofNat 64 (growByAndReplaceCap curCap req) == 24#64) = false := by
    have hge48 := growByAndReplaceCap_ge_48 (reqCap := req) hcur22
    have hlt64 : growByAndReplaceCap curCap req < 2 ^ 64 := by
      rw [growByAndReplaceCap_eq hcur22]; omega
    rw [beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hnat
    change growByAndReplaceCap curCap req = 24 at hnat
    omega
  dsimp only
  rw [hmx_eq, hrounded_eq, hnot_sat]
  simp only [Bool.false_eq_true, ↓reduceIte, hne24]

private theorem new_bs_length {bs srcBs : List (BitVec 8)} {nCopy nDel : Nat}
    (hnd : nCopy + nDel ≤ bs.length) :
    (bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)).length =
      bs.length - nDel + srcBs.length := by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem ptsTo_merge_to_uninit {a : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length < cap) (h64 : cap ≤ 2 ^ 64) :
    (ptsTo a .full (bs ++ [0#8]) ∗
     ptsToUninit (a + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit a cap := by
  have hlen1 : (bs ++ [0#8]).length = bs.length + 1 := by simp
  have h1 : ptsTo a .full (bs ++ [0#8]) ⊢ |==> ptsToUninit a (bs.length + 1) := by
    rw [← hlen1]
    exact ptsTo_uninit_of_full a (bs ++ [0#8])
  refine Entails.trans (sepConj_mono_left _ h1) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  have hadd : ptsToUninit a cap =
      (ptsToUninit a (bs.length + 1) ∗
       ptsToUninit (a + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) := by
    have hsum : (bs.length + 1) + (cap - (bs.length + 1)) = cap := by omega
    rw [← ptsToUninit_add (by omega), hsum]
  rw [hadd]
  exact Entails.rfl

private theorem pack_new_buf {newPtr : BitVec 64} {bs srcBs : List (BitVec 8)}
    {nCopy nDel : Nat} (hnd : nCopy + nDel ≤ bs.length)
    (h64 : bs.length - nDel + srcBs.length + 1 ≤ 2 ^ 64) :
    (ptsTo newPtr .full (bs.take nCopy) ∗
     ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
     ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
     ptsToU8 (newPtr + BitVec.ofNat 64 (bs.length - nDel + srcBs.length)) .full 0#8) =
    ptsTo newPtr .full ((bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)) ++ [0#8]) := by
  have hlt1 : (bs.take nCopy).length = nCopy := List.length_take_of_le (by omega)
  have hlt2 : (bs.take nCopy ++ srcBs).length = nCopy + srcBs.length := by
    simp [hlt1]
  have hlt3 : (bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)).length =
      bs.length - nDel + srcBs.length := new_bs_length hnd
  rw [ptsTo_append (by rw [hlt3]; simp; omega)]
  rw [ptsTo_append (by simp [hlt2, List.length_drop]; omega)]
  rw [ptsTo_append (by simp [hlt1]; omega)]
  rw [hlt1, hlt2, hlt3]
  simp only [ptsToU8, sepConj_assoc]

/-! ## 4. Shared Frame, Epilogue, & Modular Copy Continuations -/

/-- Saved 112-byte stack frame laid down by the `__grow_by_and_replace` prologue (`+0x00..+0x28`,
    plus `[sp]` written at `+0x54`): `[sp, sp+8)` holds saved `w0Mask`, `[sp+8, sp+16)` holds
    saved `rb0.x7`, and `[sp+16, sp+112)` holds the 6 saved callee-saved register pairs. -/
private def GrowSavedFrame (rb0 : MachineRegs) (w0Mask : BitVec 64) : SepProp :=
  ptsToU64 (rb0.sp - 112#64) .full w0Mask ∗
  ptsToU64 (rb0.sp - 104#64) .full rb0.x7 ∗
  ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 80#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 64#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private def SimdCalleePreserved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem simdCalleePreserved_refl (rb : MachineRegs) : SimdCalleePreserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem simdCalleePreserved_of_calleeSaved {rb0 rb1 rb2 : MachineRegs}
    (h1 : SimdCalleePreserved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    SimdCalleePreserved rb0 rb2 :=
  ⟨h2.d8_eq.trans h1.1, h2.d9_eq.trans h1.2.1, h2.d10_eq.trans h1.2.2.1,
   h2.d11_eq.trans h1.2.2.2.1, h2.d12_eq.trans h1.2.2.2.2.1, h2.d13_eq.trans h1.2.2.2.2.2.1,
   h2.d14_eq.trans h1.2.2.2.2.2.2.1, h2.d15_eq.trans h1.2.2.2.2.2.2.2⟩

private theorem grow_budget_post_pack {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {strPtr newPtr srcPtr : BitVec 64}
    {dq : Dfrac} {newBs srcBs : List (BitVec 8)}
    {req newCap physAvail slotsAvail phys' slots' : Nat}
    (hgt : req < newCap) (heven : newCap % 2 = 0) (hcap24 : 24 ≤ newCap)
    (hlen : newBs.length < newCap) (hne : newPtr ≠ 0#64)
    (hva : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hphys : physAvail - growByAndReplaceMaxPhysCost req ≤ phys')
    (hslots : slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots') :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
     ptsToU64 (strPtr + 16#64) .full newPtr ∗
     ptsTo newPtr .full (newBs ++ [0#8]) ∗
     ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
     block newPtr newCap ∗
     ptsTo srcPtr dq srcBs ∗
     heap phys' slots') ⊢
    |==> ((∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
            ⌜req < cap'⌝ ∗ LibcxxStringLongAt block strPtr newBs cap' dataPtr') ∗
          ptsTo srcPtr dq srcBs ∗
          (∃ₛ ph sl : Nat,
            ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ ph ∧
              slotsAvail - growByAndReplaceMaxSlotsCost req ≤ sl⌝ ∗
            heap ph sl)) := by
  refine Entails.trans ?_ (bupd_intro _)
  have hlong : (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
      ptsToU64 (strPtr + 16#64) .full newPtr ∗
      ptsTo newPtr .full (newBs ++ [0#8]) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
      block newPtr newCap) ⊢
      (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
        ⌜req < cap'⌝ ∗ LibcxxStringLongAt block strPtr newBs cap' dataPtr') := by
    refine Entails.trans ?_ (sepExists_intro _ newCap)
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact pure_sepConj_intro_left hgt (libcxxStringLongAt_of_alloc heven hcap24 hlen hne hva)
  have hheap : heap phys' slots' ⊢
      (∃ₛ ph sl : Nat,
        ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ ph ∧
          slotsAvail - growByAndReplaceMaxSlotsCost req ≤ sl⌝ ∗
        heap ph sl) := by
    refine Entails.trans ?_ (sepExists_intro _ phys')
    refine Entails.trans ?_ (sepExists_intro _ slots')
    exact pure_sepConj_intro_left ⟨hphys, hslots⟩ Entails.rfl
  refine Entails.trans (by sep_perm)
    (sepConj_mono hlong (sepConj_mono Entails.rfl hheap))

/-- Shared epilogue (`+0x11c..+0x144`): writes the 3 Long header words `(newCap | 1, newSz, newPtr)`
    at `[this]`, restores all 6 callee-saved register pairs from the 112-byte stack frame,
    deallocates the frame, and returns to `rb0.x30`. -/
private theorem grow_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {w0Mask w0Old w1Old w2Old newPtr : BitVec 64}
    {newCap newSz remStack : Nat} {R postR : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hx19 : rb.x19 = rb0.x0)
    (hx20 : rb.x20 = BitVec.ofNat 64 newSz)
    (hx26 : rb.x26 = BitVec.ofNat 64 newCap)
    (hx27 : rb.x27 = newPtr)
    (hsimd : SimdCalleePreserved rb0 rb)
    (hpack :
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 newSz) ∗
       ptsToU64 (rb0.x0 + 16#64) .full newPtr ∗
       R) ⊢ |==> postR) :
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0x11c#64)
      (CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl ∗
       regsOwn rb ∗
       GrowSavedFrame rb0 w0Mask ∗
       StackBelow (rb0.sp - 112#64) remStack ∗
       ptsToU64 rb0.x0 .full w0Old ∗
       ptsToU64 (rb0.x0 + 8#64) .full w1Old ∗
       ptsToU64 (rb0.x0 + 16#64) .full w2Old ∗
       R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗ postR) := by
  have hsp_align : (rb0.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb0.sp.toNat; exact hsp_bound)]
    change (rb0.sp.toNat - 112) % 16 = 0; omega
  have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hsp_cur]; exact hsp_align
  have h16 : (rb0.sp - 112#64) + 16#64 = rb0.sp - 96#64 := bv64_sub_add_const rb0.sp 112 16 (by omega)
  have h32 : (rb0.sp - 112#64) + 32#64 = rb0.sp - 80#64 := bv64_sub_add_const rb0.sp 112 32 (by omega)
  have h48 : (rb0.sp - 112#64) + 48#64 = rb0.sp - 64#64 := bv64_sub_add_const rb0.sp 112 48 (by omega)
  have h64 : (rb0.sp - 112#64) + 64#64 = rb0.sp - 48#64 := bv64_sub_add_const rb0.sp 112 64 (by omega)
  have h80 : (rb0.sp - 112#64) + 80#64 = rb0.sp - 32#64 := bv64_sub_add_const rb0.sp 112 80 (by omega)
  have h96 : (rb0.sp - 112#64) + 96#64 = rb0.sp - 16#64 := bv64_sub_add_const rb0.sp 112 96 (by omega)
  have hpair : (ptsToU64 rb0.x0 .full w0Old ∗ ptsToU64 (rb0.x0 + 8#64) .full w1Old) =
      ptsTo rb0.x0 .full (Arm64.leBytes64 w0Old ++ Arm64.leBytes64 w1Old) := by
    rw [ptsTo_append (by simp), ptsToU64, ptsToU64]; rfl
  unfold GrowSavedFrame
  sep_rw [hpair]
  sym_steps to 0x144
  have hsp_back : rb.sp + 112#64 = rb0.sp := by rw [hsp_cur]; bv_omega
  rw [hx26, hx20, hx27, hsp_back]
  have hsplit : ptsTo rb0.x0 .full
        (Arm64.leBytes64 (BitVec.ofNat 64 newCap ||| 1#64) ++
          Arm64.leBytes64 (BitVec.ofNat 64 newSz)) =
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 newSz)) := by
    rw [ptsTo_append (by simp), ptsToU64, ptsToU64]; rfl
  sep_rw [hsplit]
  sym_bupd [hpack]
  sym_stack_free
  rcases hsimd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_ret

/-- Phase 3a (`+0x00b4..+0x00c8`): optional prefix `memmove(newPtr, oldDataPtr, nCopy)`
    (`cbz x21, +0x14`). Shared between SSO and Long paths. -/
private theorem grow_copy1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {oldDataPtr newPtr : BitVec 64}
    {bs : List (BitVec 8)} {nCopy newCap remStack : Nat}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hsp_align : (rb0.sp - 112#64).toNat % 16 = 0)
    (hx21 : rb.x21 = BitVec.ofNat 64 nCopy)
    (hx25 : rb.x25 = oldDataPtr)
    (hx27 : rb.x27 = newPtr)
    (hncopy_le : nCopy ≤ bs.length)
    (hncopy_lt_cap : nCopy ≤ newCap)
    (hnew_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hbs_lt64 : bs.length < 2 ^ 64)
    (hsimd : SimdCalleePreserved rb0 rb)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hcont : ∀ rb1 : MachineRegs,
      CalleeSavedPreserved rb rb1 →
      SimdCalleePreserved rb0 rb1 →
      Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0xc8#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 112#64) remStack ∗
         ptsTo oldDataPtr .full bs ∗
         ptsTo newPtr .full (bs.take nCopy) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) (newCap - nCopy) ∗
         Frame)
        post) :
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0xb4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) remStack ∗
       ptsTo oldDataPtr .full bs ∗
       ptsToUninit newPtr newCap ∗
       Frame)
      post := by
  have hnew_va64 : newPtr.toNat + newCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hnew_va; omega
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre (sepConj_mono_left _ hcode') ?_
  sym_branch hbr
  · -- Taken: `x21 == 0#64`, so `nCopy = 0`; skip `memmove`.
    have hz : nCopy = 0 := by
      have heq : BitVec.ofNat 64 nCopy = 0#64 := by simpa [hx21] using beq_iff_eq.mp hbr
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnat
    subst hz
    have htake : ptsTo newPtr .full (bs.take 0) = emp := by
      simp [List.take_zero]
    have hadd0 : newPtr + BitVec.ofNat 64 0 = newPtr := by simp
    refine Reaches.mono_pre ?_ (hcont rb (CalleeSavedPreserved.refl rb) hsimd)
    rw [htake, hadd0, Nat.sub_zero]
    sep_cancel
  · -- Not taken: `x21 ≠ 0#64`, so `nCopy > 0`; call `memmove(newPtr, oldDataPtr, nCopy)`.
    have hpos : 0 < nCopy := by
      have hne : BitVec.ofNat 64 nCopy ≠ 0#64 := by
        simpa [hx21] using beq_eq_false_iff_ne.mp hbr
      exact Classical.byContradiction fun h0 =>
        hne (by rw [show nCopy = 0 by omega])
    have hsplit_old : ptsTo oldDataPtr .full bs =
        (ptsTo oldDataPtr .full (bs.take nCopy) ∗
         ptsTo (oldDataPtr + BitVec.ofNat 64 nCopy) .full (bs.drop nCopy)) :=
      ptsTo_split_at_eq hncopy_le (by omega)
    have hsplit_new : ptsToUninit newPtr newCap =
        (ptsToUninit newPtr nCopy ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) (newCap - nCopy)) := by
      have hsum : nCopy + (newCap - nCopy) = newCap := by omega
      conv => lhs; rw [← hsum]
      exact ptsToUninit_add (by omega)
    have hne_take : bs.take nCopy ≠ [] := by
      intro h; have := congrArg List.length h
      simp [List.length_take, Nat.min_eq_left hncopy_le] at this; omega
    sep_rw [hsplit_old, hsplit_new]
    refine Reaches.mono_pre (by sep_perm)
      (Reaches_ptsTo_va_bound (ptr := oldDataPtr) (dq := .full) hne_take fun hold_va => ?_)
    have hold_va' : oldDataPtr.toNat + nCopy ≤ 2 ^ 64 := by
      simp only [List.length_take, Nat.min_eq_left hncopy_le] at hold_va
      unfold USER_VA_LIMIT at hold_va; omega
    have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hsp_cur]; exact hsp_align
    have hx21_toNat : rb.x21.toNat = nCopy := by
      rw [hx21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym_steps to 0xc4
    have hdst_uninit : ptsToUninit newPtr nCopy = ptsToUninit rb.x27 rb.x21.toNat := by
      rw [hx27, hx21_toNat]
    have hsrc_pts : ptsTo oldDataPtr .full (bs.take nCopy) = ptsTo rb.x25 .full (bs.take nCopy) := by
      rw [hx25]
    have hpre_len : (bs.take nCopy).length = rb.x21.toNat := by
      simp [List.length_take, Nat.min_eq_left hncopy_le, hx21_toNat]
    have hpre_dst : rb.x27.toNat + rb.x21.toNat ≤ 2 ^ 64 := by rw [hx27, hx21_toNat]; omega
    have hpre_src : rb.x25.toNat + rb.x21.toNat ≤ 2 ^ 64 := by rw [hx25, hx21_toNat]; exact hold_va'
    sep_rw [hdst_uninit, hsrc_pts]
    sym_call (hmemmove (bs.take nCopy))
    sym_bind_regs rb1
    have hcs1 : CalleeSavedPreserved rb rb1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
       hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    refine Reaches.mono_pre ?_ (hcont rb1 hcs1 (simdCalleePreserved_of_calleeSaved hsimd hcs1))
    rw [hx25, hx27, hsp_cur]
    rw [hsplit_old]
    sep_cancel

/-- Phase 3b (`+0x00c8..+0x00dc`): optional `memcpy(newPtr + nCopy, pNew, nAdd)`
    (`cbz x20, +0x14`). Reads saved `rb0.x7` from `[sp, #8]`. Shared between SSO and Long paths. -/
private theorem grow_copy2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {newPtr : BitVec 64}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {nCopy newCap remStack : Nat}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hsp_align : (rb0.sp - 112#64).toNat % 16 = 0)
    (hx20 : rb.x20 = BitVec.ofNat 64 srcBs.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 nCopy)
    (hx27 : rb.x27 = newPtr)
    (hfit : nCopy + srcBs.length ≤ newCap)
    (hnew_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hsimd : SimdCalleePreserved rb0 rb)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hcont : ∀ rb1 : MachineRegs,
      CalleeSavedPreserved rb rb1 →
      SimdCalleePreserved rb0 rb1 →
      Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0xdc#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 112#64) remStack ∗
         ptsToU64 (rb0.sp - 104#64) .full rb0.x7 ∗
         ptsTo rb0.x7 dq srcBs ∗
         ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length))
           (newCap - (nCopy + srcBs.length)) ∗
         Frame)
        post) :
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0xc8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) remStack ∗
       ptsToU64 (rb0.sp - 104#64) .full rb0.x7 ∗
       ptsTo rb0.x7 dq srcBs ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) (newCap - nCopy) ∗
       Frame)
      post := by
  have hnew_va64 : newPtr.toNat + newCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hnew_va; omega
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre (sepConj_mono_left _ hcode') ?_
  sym_branch hbr
  · -- Taken: `x20 == 0#64`, so `srcBs = []`; skip `memcpy`.
    have hlen0 : srcBs.length = 0 := by
      have heq : BitVec.ofNat 64 srcBs.length = 0#64 := by simpa [hx20] using beq_iff_eq.mp hbr
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnat
    have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hemp : ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full [] = emp := ptsTo_nil _ _
    refine Reaches.mono_pre ?_ (hcont rb (CalleeSavedPreserved.refl rb) hsimd)
    simp only [List.length_nil, Nat.add_zero]
    rw [hemp]
    sep_cancel
  · -- Not taken: `srcBs ≠ []`; load `x1 = [sp, #8] = rb0.x7` and call `memcpy`.
    have hne_src : srcBs ≠ [] := by
      intro hnil
      subst hnil
      simp [hx20] at hbr
    refine Reaches.mono_pre (by sep_perm)
      (Reaches_ptsTo_va_bound (ptr := rb0.x7) (dq := dq) hne_src fun hsrc_va => ?_)
    have hsrc_va' : rb0.x7.toNat + srcBs.length ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hsrc_va; omega
    have hsp8 : (rb0.sp - 112#64) + 8#64 = rb0.sp - 104#64 :=
      bv64_sub_add_const rb0.sp 112 8 (by omega)
    have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hsp_cur]; exact hsp_align
    have hdst_toNat : (newPtr + BitVec.ofNat 64 nCopy).toNat = newPtr.toNat + nCopy := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hsplit_new : ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) (newCap - nCopy) =
        (ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length))
           (newCap - (nCopy + srcBs.length))) := by
      have hsum : srcBs.length + (newCap - (nCopy + srcBs.length)) = newCap - nCopy := by omega
      conv => lhs; rw [← hsum]
      rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
    sep_rw [hsplit_new]
    sym_steps to 0xd8
    have hx20_toNat : rb.x20.toNat = srcBs.length := by
      rw [hx20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdst_uninit : ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length =
        ptsToUninit (rb.x27 + rb.x21) rb.x20.toNat := by
      rw [hx27, hx21, hx20_toNat]
    have hpre_len : srcBs.length = rb.x20.toNat := hx20_toNat.symm
    have hpre_dst : (rb.x27 + rb.x21).toNat + rb.x20.toNat ≤ 2 ^ 64 := by
      rw [hx27, hx21, hdst_toNat, hx20_toNat]; omega
    have hpre_src : rb0.x7.toNat + rb.x20.toNat ≤ 2 ^ 64 := by
      rw [hx20_toNat]; exact hsrc_va'
    sep_rw [hdst_uninit]
    sym_call hmemcpy
    sym_bind_regs rb1
    have hcs1 : CalleeSavedPreserved rb rb1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
       hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    refine Reaches.mono_pre ?_ (hcont rb1 hcs1 (simdCalleePreserved_of_calleeSaved hsimd hcs1))
    rw [hx27, hx21, hsp_cur]
    sep_cancel

/-- Phase 3c (`+0x00dc..+0x0100`): optional suffix `memmove(newPtr + nCopy + nAdd,
    oldDataPtr + nCopy + nDel, oldSz - (nCopy + nDel))` (`subs x24; b.eq +0x1c`). -/
private theorem grow_copy3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {oldDataPtr newPtr : BitVec 64}
    {bs : List (BitVec 8)} {nCopy nDel nAdd newCap remStack : Nat}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hsp_align : (rb0.sp - 112#64).toNat % 16 = 0)
    (hx20 : rb.x20 = BitVec.ofNat 64 nAdd)
    (hx21 : rb.x21 = BitVec.ofNat 64 nCopy)
    (hx23 : rb.x23 = BitVec.ofNat 64 nDel)
    (hx24 : rb.x24 = BitVec.ofNat 64 bs.length)
    (hx25 : rb.x25 = oldDataPtr)
    (hx27 : rb.x27 = newPtr)
    (hnd : nCopy + nDel ≤ bs.length)
    (hfit : bs.length - nDel + nAdd ≤ newCap)
    (hnew_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hbs_lt64 : bs.length < 2 ^ 64)
    (hsimd : SimdCalleePreserved rb0 rb)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb0.sp - 112#64 →
      rb1.x19 = rb.x19 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.x22 = rb.x22 →
      rb1.x24 = BitVec.ofNat 64 (bs.length - (nCopy + nDel)) →
      rb1.x26 = rb.x26 →
      rb1.x27 = rb.x27 →
      rb1.x28 = rb.x28 →
      SimdCalleePreserved rb0 rb1 →
      Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0x100#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 112#64) remStack ∗
         ptsTo oldDataPtr .full bs ∗
         ptsTo (newPtr + BitVec.ofNat 64 (nCopy + nAdd)) .full (bs.drop (nCopy + nDel)) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length - nDel + nAdd))
           (newCap - (bs.length - nDel + nAdd)) ∗
         Frame)
        post) :
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0xdc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) remStack ∗
       ptsTo oldDataPtr .full bs ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + nAdd)) (newCap - (nCopy + nAdd)) ∗
       Frame)
      post := by
  have hnew_va64 : newPtr.toNat + newCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hnew_va; omega
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre (sepConj_mono_left _ hcode') ?_
  have hsub_eq : BitVec.ofNat 64 bs.length - (BitVec.ofNat 64 nDel + BitVec.ofNat 64 nCopy) =
      BitVec.ofNat 64 (bs.length - (nCopy + nDel)) := by
    rw [← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    have hle_bv : BitVec.ofNat 64 (nDel + nCopy) ≤ BitVec.ofNat 64 bs.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbs_lt64]
      omega
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  sym_steps to 0xe4
  sym_branch hbr
  · -- Taken: `Z = true`, so `bs.length = nDel + nCopy`; skip second `memmove`.
    have hz : bs.length - (nCopy + nDel) = 0 := by
      have heq : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 nDel + BitVec.ofNat 64 nCopy := by
        simpa [hx21, hx23, hx24] using beq_iff_eq.mp hbr
      rw [← BitVec.ofNat_add] at heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbs_lt64, Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    have hdrop_nil : bs.drop (nCopy + nDel) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp; omega
    have hlen_eq : bs.length - nDel + nAdd = nCopy + nAdd := by omega
    refine Reaches.mono_pre ?_
      (hcont { rb with x8 := rb.x23 + rb.x21, x24 := rb.x24 - (rb.x23 + rb.x21),
                       pstate := subPState rb.x24 (rb.x23 + rb.x21) }
        hsp_cur rfl rfl rfl rfl (by simpa [hx21, hx23, hx24] using hsub_eq) rfl rfl rfl hsimd)
    rw [hdrop_nil, hlen_eq, ptsTo_nil]
    sep_cancel
  · -- Not taken: `bs.length - (nCopy + nDel) > 0`; call second `memmove`.
    have hpos : 0 < bs.length - (nCopy + nDel) := by
      have hne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 nDel + BitVec.ofNat 64 nCopy := by
        simpa [hx21, hx23, hx24] using beq_eq_false_iff_ne.mp hbr
      rw [← BitVec.ofNat_add] at hne
      exact Classical.byContradiction fun h0 =>
        hne (by congr 1; omega)
    let nSec := bs.length - (nCopy + nDel)
    have hsplit_old : ptsTo oldDataPtr .full bs =
        (ptsTo oldDataPtr .full (bs.take (nCopy + nDel)) ∗
         ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) :=
      ptsTo_split_at_eq hnd (by omega)
    have hne_drop : bs.drop (nCopy + nDel) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdst_addr : newPtr + BitVec.ofNat 64 nCopy + BitVec.ofNat 64 nAdd =
        newPtr + BitVec.ofNat 64 (nCopy + nAdd) := bv64_add_ofNat_assoc newPtr nCopy nAdd
    have hsrc_addr : oldDataPtr + BitVec.ofNat 64 nCopy + BitVec.ofNat 64 nDel =
        oldDataPtr + BitVec.ofNat 64 (nCopy + nDel) := bv64_add_ofNat_assoc oldDataPtr nCopy nDel
    have hnew_sz_eq : (nCopy + nAdd) + nSec = bs.length - nDel + nAdd := by omega
    have hsplit_new : ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + nAdd)) (newCap - (nCopy + nAdd)) =
        (ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + nAdd)) nSec ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length - nDel + nAdd))
           (newCap - (bs.length - nDel + nAdd))) := by
      have hsum : nSec + (newCap - (bs.length - nDel + nAdd)) = newCap - (nCopy + nAdd) := by omega
      conv => lhs; rw [← hsum]
      rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc, hnew_sz_eq]
    have hdst_toNat : (newPtr + BitVec.ofNat 64 (nCopy + nAdd)).toNat = newPtr.toNat + (nCopy + nAdd) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    sep_rw [hsplit_old, hsplit_new]
    refine Reaches.mono_pre (by sep_perm)
      (Reaches_ptsTo_va_bound (ptr := oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) (dq := .full)
        hne_drop fun hsrc_va => ?_)
    have hsrc_va' : (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)).toNat + nSec ≤ 2 ^ 64 := by
      simp only [List.length_drop] at hsrc_va
      unfold USER_VA_LIMIT at hsrc_va; omega
    have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hsp_cur]; exact hsp_align
    sym_steps to 0xfc
    have hdst_eq : rb.x27 + rb.x21 + rb.x20 = newPtr + BitVec.ofNat 64 (nCopy + nAdd) := by
      rw [hx27, hx21, hx20, hdst_addr]
    have hsrc_eq : rb.x25 + rb.x21 + rb.x23 = oldDataPtr + BitVec.ofNat 64 (nCopy + nDel) := by
      rw [hx25, hx21, hx23, hsrc_addr]
    have hlen_eq_bv : rb.x24 - (rb.x23 + rb.x21) = BitVec.ofNat 64 nSec := by
      rw [hx24, hx23, hx21, hsub_eq]
    have hlen_toNat : (rb.x24 - (rb.x23 + rb.x21)).toNat = nSec := by
      rw [hlen_eq_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdst_uninit : ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + nAdd)) nSec =
        ptsToUninit (rb.x27 + rb.x21 + rb.x20) (rb.x24 - (rb.x23 + rb.x21)).toNat := by
      rw [hdst_eq, hlen_toNat]
    have hsrc_pts : ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) =
        ptsTo (rb.x25 + rb.x21 + rb.x23) .full (bs.drop (nCopy + nDel)) := by
      rw [hsrc_eq]
    have hpre_len : (bs.drop (nCopy + nDel)).length = (rb.x24 - (rb.x23 + rb.x21)).toNat := by
      rw [List.length_drop, hlen_toNat]
    have hpre_dst : (rb.x27 + rb.x21 + rb.x20).toNat + (rb.x24 - (rb.x23 + rb.x21)).toNat ≤ 2 ^ 64 := by
      rw [hdst_eq, hdst_toNat, hlen_toNat]; omega
    have hpre_src : (rb.x25 + rb.x21 + rb.x23).toNat + (rb.x24 - (rb.x23 + rb.x21)).toNat ≤ 2 ^ 64 := by
      rw [hsrc_eq, hlen_toNat]; exact hsrc_va'
    sep_rw [hdst_uninit, hsrc_pts]
    sym_call (hmemmove (bs.drop (nCopy + nDel)))
    sym_bind_regs rb1
    have hsimd1 : SimdCalleePreserved rb0 rb1 :=
      ⟨hcs.d8_eq.trans hsimd.1, hcs.d9_eq.trans hsimd.2.1, hcs.d10_eq.trans hsimd.2.2.1,
       hcs.d11_eq.trans hsimd.2.2.2.1, hcs.d12_eq.trans hsimd.2.2.2.2.1,
       hcs.d13_eq.trans hsimd.2.2.2.2.2.1, hcs.d14_eq.trans hsimd.2.2.2.2.2.2.1,
       hcs.d15_eq.trans hsimd.2.2.2.2.2.2.2⟩
    refine Reaches.mono_pre ?_
      (hcont rb1 hsp_cur rfl rfl rfl rfl hlen_eq_bv rfl rfl rfl hsimd1)
    rw [hdst_eq, hsrc_eq, hsp_cur]
    rw [hsplit_old]
    sep_cancel

/-- Phase 4 (SSO tail, `+0x100..+0x144`): writes NUL at `newPtr + newSz`, jumps over `_ZdlPvm`
    (`tbz w22, #0, +0x10`), converts the 24 SSO bytes back to 3 words, and invokes `grow_epilogue_ok`. -/
private theorem grow_tail_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {w0Mask newPtr : BitVec 64}
    {dq : Dfrac} {bs slack srcBs : List (BitVec 8)}
    {req newCap physAvail slotsAvail phys' slots' remStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hx19 : rb.x19 = rb0.x0)
    (hx20 : rb.x20 = BitVec.ofNat 64 srcBs.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 rb0.x4.toNat)
    (hx22 : rb.x22 = Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)
    (hx24 : rb.x24 = BitVec.ofNat 64 (bs.length - (rb0.x4.toNat + rb0.x5.toNat)))
    (hx26 : rb.x26 = BitVec.ofNat 64 newCap)
    (hx27 : rb.x27 = newPtr)
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length)
    (hnd : rb0.x4.toNat + rb0.x5.toNat ≤ bs.length)
    (hfit : bs.length - rb0.x5.toNat + srcBs.length ≤ req)
    (hgt : req < newCap) (heven : newCap % 2 = 0) (hcap24 : 24 ≤ newCap)
    (hne : newPtr ≠ 0#64) (hva : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hnewCap64 : newCap ≤ 2 ^ 64)
    (hphys : physAvail - growByAndReplaceMaxPhysCost req ≤ phys')
    (hslots : slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots')
    (hsimd : SimdCalleePreserved rb0 rb) :
    let newBs := bs.take rb0.x4.toNat ++ srcBs ++ bs.drop (rb0.x4.toNat + rb0.x5.toNat)
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0x100#64)
      (CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl ∗
       regsOwn rb ∗
       GrowSavedFrame rb0 w0Mask ∗
       StackBelow (rb0.sp - 112#64) remStack ∗
       ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (rb0.x0 + 1#64) .full bs ∗
       ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       ptsTo newPtr .full (bs.take rb0.x4.toNat) ∗
       ptsTo (newPtr + BitVec.ofNat 64 rb0.x4.toNat) .full srcBs ∗
       ptsTo (newPtr + BitVec.ofNat 64 (rb0.x4.toNat + srcBs.length)) .full
         (bs.drop (rb0.x4.toNat + rb0.x5.toNat)) ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length - rb0.x5.toNat + srcBs.length))
         (newCap - (bs.length - rb0.x5.toNat + srcBs.length)) ∗
       block newPtr newCap ∗
       ptsTo rb0.x7 dq srcBs ∗
       heap phys' slots')
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗
        (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
          ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb0.x0 newBs cap' dataPtr') ∗
        ptsTo rb0.x7 dq srcBs ∗
        (∃ₛ ph sl : Nat,
          ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ ph ∧
            slotsAvail - growByAndReplaceMaxSlotsCost req ≤ sl⌝ ∗
          heap ph sl)) := by
  intro newBs
  let newSz := bs.length - rb0.x5.toNat + srcBs.length
  have hnewBs_len : newBs.length = newSz := new_bs_length hnd
  have hsum_sz : BitVec.ofNat 64 srcBs.length + BitVec.ofNat 64 rb0.x4.toNat +
      BitVec.ofNat 64 (bs.length - (rb0.x4.toNat + rb0.x5.toNat)) = BitVec.ofNat 64 newSz := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; omega
  have hsplit_nul : ptsToUninit (newPtr + BitVec.ofNat 64 newSz) (newCap - newSz) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1))) := by
    have hsum : 1 + (newCap - (newSz + 1)) = newCap - newSz := by omega
    conv => lhs; rw [← hsum]
    rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  sep_rw [hsplit_nul]
  sym_steps to 0x108
  have hnul_addr : rb.x27 + (rb.x20 + rb.x21 + rb.x24) = newPtr + BitVec.ofNat 64 newSz := by
    rw [hx27, hx20, hx21, hx24, hsum_sz]
  have hnul_uninit : ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 =
      ptsToUninit (rb.x27 + (rb.x20 + rb.x21 + rb.x24)) 1 := by
    rw [hnul_addr]
  sep_rw [hnul_uninit]
  sym_steps to 0x10c
  -- `tbz w22, #0, +0x10`: bit 0 of `w22` is `false` (SSO), so jumps directly to `+0x11c`.
  sym_branch htbz
  · -- Taken -> `+0x11c`.
    rw [hnul_addr]
    sym_bind_regs rb_ep
    have hsso_words := sso_to_words (strPtr := rb0.x0) hlen hslack
    have hpack_buf := pack_new_buf (newPtr := newPtr) (bs := bs) (srcBs := srcBs) hnd (by omega)
    have hpack_post := grow_budget_post_pack (heap := heap) (block := block)
      (strPtr := rb0.x0) (newPtr := newPtr) (srcPtr := rb0.x7) (dq := dq)
      (newBs := newBs) (srcBs := srcBs) hgt heven hcap24 (by omega) hne hva hphys hslots
    rw [hnewBs_len] at hpack_post
    refine Reaches.mono_pre ?_
      (grow_epilogue_ok (rb := rb_ep) (w0Mask := w0Mask)
        (w0Old := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)
        (w1Old := Arm64.word64OfBytesLE (ssoAll24 bs slack) 8)
        (w2Old := Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)
        hsp0 hsp_bound hsp_cur hx19
        (by change rb.x20 + rb.x21 + rb.x24 = BitVec.ofNat 64 newSz
            rw [hx20, hx21, hx24, hsum_sz])
        hx26 hx27 hsimd hpack_post)
    sep_rw [hsso_words, hpack_buf]
    sep_perm
  · exfalso
    rw [hx22, sso_w0_lsb0 hlen hslack] at htbz
    exact Bool.noConfusion htbz

/-- Phase 4 (Long tail, `+0x100..+0x144`): writes NUL at `newPtr + newSz`, falls through
    `tbz w22, #0, +0x10`, merges old `dataPtr` to `ptsToUninit`, calls `_ZdlPvm(dataPtr, cap)`,
    and invokes `grow_epilogue_ok`. -/
private theorem grow_tail_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {dataPtr newPtr : BitVec 64}
    {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {req cap newCap physAvail slotsAvail physAfter slotsAfter deleteStack remStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 112#64)
    (hx19 : rb.x19 = rb0.x0)
    (hx20 : rb.x20 = BitVec.ofNat 64 srcBs.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 rb0.x4.toNat)
    (hx22 : rb.x22 = BitVec.ofNat 64 cap ||| 1#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 (bs.length - (rb0.x4.toNat + rb0.x5.toNat)))
    (hx26 : rb.x26 = BitVec.ofNat 64 newCap)
    (hx27 : rb.x27 = newPtr)
    (hx28 : rb.x28 = dataPtr)
    (hcap_lt64 : cap ≤ 2 ^ 64) (hlen_lt : bs.length < cap) (hdata_ne : dataPtr ≠ 0#64)
    (hnd : rb0.x4.toNat + rb0.x5.toNat ≤ bs.length)
    (hfit : bs.length - rb0.x5.toNat + srcBs.length ≤ req)
    (hgt : req < newCap) (heven : newCap % 2 = 0) (hcap24 : 24 ≤ newCap)
    (hne : newPtr ≠ 0#64) (hva : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hnewCap64 : newCap ≤ 2 ^ 64)
    (hdel_le : deleteStack ≤ remStack)
    (hphys : physAvail - growByAndReplaceMaxPhysCost req ≤ physAfter)
    (hslots : slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slotsAfter)
    (hsimd : SimdCalleePreserved rb0 rb)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (freeBlockBudgetSpec heap block dataPtr cap physAfter slotsAfter deleteStack)) :
    let newBs := bs.take rb0.x4.toNat ++ srcBs ++ bs.drop (rb0.x4.toNat + rb0.x5.toNat)
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id + 0x100#64)
      (ctx ∗
       regsOwn rb ∗
       GrowSavedFrame rb0 (BitVec.ofNat 64 cap) ∗
       StackBelow (rb0.sp - 112#64) remStack ∗
       ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full bs ∗
       ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗
       ptsTo newPtr .full (bs.take rb0.x4.toNat) ∗
       ptsTo (newPtr + BitVec.ofNat 64 rb0.x4.toNat) .full srcBs ∗
       ptsTo (newPtr + BitVec.ofNat 64 (rb0.x4.toNat + srcBs.length)) .full
         (bs.drop (rb0.x4.toNat + rb0.x5.toNat)) ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length - rb0.x5.toNat + srcBs.length))
         (newCap - (bs.length - rb0.x5.toNat + srcBs.length)) ∗
       block newPtr newCap ∗
       ptsTo rb0.x7 dq srcBs ∗
       heap physAfter slotsAfter)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗
        (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
          ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb0.x0 newBs cap' dataPtr') ∗
        ptsTo rb0.x7 dq srcBs ∗
        (∃ₛ ph sl : Nat,
          ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ ph ∧
            slotsAvail - growByAndReplaceMaxSlotsCost req ≤ sl⌝ ∗
          heap ph sl)) := by
  intro newBs
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre (sepConj_mono_left _ hcode') ?_
  let newSz := bs.length - rb0.x5.toNat + srcBs.length
  have hnewBs_len : newBs.length = newSz := new_bs_length hnd
  have hsum_sz : BitVec.ofNat 64 srcBs.length + BitVec.ofNat 64 rb0.x4.toNat +
      BitVec.ofNat 64 (bs.length - (rb0.x4.toNat + rb0.x5.toNat)) = BitVec.ofNat 64 newSz := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; omega
  have hsplit_nul : ptsToUninit (newPtr + BitVec.ofNat 64 newSz) (newCap - newSz) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1))) := by
    have hsum : 1 + (newCap - (newSz + 1)) = newCap - newSz := by omega
    conv => lhs; rw [← hsum]
    rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  sep_rw [hsplit_nul]
  sym_steps to 0x108
  have hnul_addr : rb.x27 + (rb.x20 + rb.x21 + rb.x24) = newPtr + BitVec.ofNat 64 newSz := by
    rw [hx27, hx20, hx21, hx24, hsum_sz]
  have hnul_uninit : ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 =
      ptsToUninit (rb.x27 + (rb.x20 + rb.x21 + rb.x24)) 1 := by
    rw [hnul_addr]
  sep_rw [hnul_uninit]
  sym_steps to 0x10c
  -- `tbz w22, #0, +0x10`: bit 0 of `w22` is `true` (Long), so falls through to `_ZdlPvm`.
  sym_branch htbz
  · exfalso
    rw [hx22, long_w0_lsb0] at htbz
    exact Bool.noConfusion htbz
  · -- Not taken -> `+0x110..+0x118`: merge old buffer to `ptsToUninit dataPtr cap` and call `_ZdlPvm`.
    rw [hnul_addr]
    have hold_join : (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) =
        ptsTo dataPtr .full (bs ++ [0#8]) := by
      rw [ptsTo_append (by simp; omega), ptsToU8]
    have hold_uninit := ptsTo_merge_to_uninit (a := dataPtr) (bs := bs) (cap := cap) hlen_lt hcap_lt64
    sep_rw [hold_join]
    sym_bupd [hold_uninit]
    have hsp_align : (rb0.sp - 112#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb0.sp.toNat; exact hsp_bound)]
      change (rb0.sp.toNat - 112) % 16 = 0; omega
    have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hsp_cur]; exact hsp_align
    unfold GrowSavedFrame
    sym_steps to 0x118
    sym_call hdel
    sym_bind_regs rb_del
    have hsimd_del : SimdCalleePreserved rb0 rb_del :=
      ⟨hcs.d8_eq.trans hsimd.1, hcs.d9_eq.trans hsimd.2.1, hcs.d10_eq.trans hsimd.2.2.1,
       hcs.d11_eq.trans hsimd.2.2.2.1, hcs.d12_eq.trans hsimd.2.2.2.2.1,
       hcs.d13_eq.trans hsimd.2.2.2.2.2.1, hcs.d14_eq.trans hsimd.2.2.2.2.2.2.1,
       hcs.d15_eq.trans hsimd.2.2.2.2.2.2.2⟩
    have hpack_buf := pack_new_buf (newPtr := newPtr) (bs := bs) (srcBs := srcBs) hnd (by omega)
    have hpack_post := grow_budget_post_pack (heap := heap) (block := block)
      (strPtr := rb0.x0) (newPtr := newPtr) (srcPtr := rb0.x7) (dq := dq)
      (newBs := newBs) (srcBs := srcBs)
      (physAvail := physAvail) (slotsAvail := slotsAvail)
      (phys' := physAfter + Mallocng.Pure.freePhysRefund cap) (slots' := slotsAfter)
      hgt heven hcap24 (by omega) hne hva (by omega) hslots
    rw [hnewBs_len] at hpack_post
    refine Reaches.mono_pre ?_
      (grow_epilogue_ok (rb := rb_del) (w0Mask := BitVec.ofNat 64 cap)
        (w0Old := BitVec.ofNat 64 cap ||| 1#64)
        (w1Old := BitVec.ofNat 64 bs.length)
        (w2Old := dataPtr)
        hsp0 hsp_bound hsp_cur hx19
        (by change rb.x20 + rb.x21 + rb.x24 = BitVec.ofNat 64 newSz
            rw [hx20, hx21, hx24, hsum_sz])
        hx26 hx27 hsimd_del hpack_post)
    unfold GrowSavedFrame
    rw [hsp_cur]
    sep_rw [hpack_buf]
    sep_cancel

/-! ## 5. SSO & Long Full Entry Proofs (`0x0000..0x0144`) -/

private theorem grow_sso_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hx3 : rb0.x3.toNat = bs.length)
    (hnd : rb0.x4.toNat + rb0.x5.toNat ≤ bs.length)
    (hx6 : rb0.x6.toNat = srcBs.length)
    (hfit : bs.length - rb0.x5.toNat + srcBs.length ≤ rb0.x1.toNat + rb0.x2.toNat)
    (hgt22 : 22 < rb0.x1.toNat + rb0.x2.toNat)
    (hreq64 : rb0.x1.toNat + rb0.x2.toNat < 2 ^ 64)
    (hguard : growByAndReplaceGuard physAvail slotsAvail (rb0.x1.toNat + rb0.x2.toNat))
    (hlen : bs.length ≤ 22) (slack : List (BitVec 8)) (hslack : slack.length = 22 - bs.length)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    let req := rb0.x1.toNat + rb0.x2.toNat
    let newBs := bs.take rb0.x4.toNat ++ srcBs ++ bs.drop (rb0.x4.toNat + rb0.x5.toNat)
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
      (ptsToU64 rb0.x0 .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (rb0.x0 + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16) ∗
       (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + remStack) ∗
        ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗
        (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
          ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb0.x0 newBs cap' dataPtr') ∗
        ptsTo rb0.x7 dq srcBs ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
            slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
          heap phys' slots')) := by
  intro req newBs remStack
  rcases hguard with ⟨hmax_dbl, hphys_guard, hslots_guard⟩
  change Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ at hmax_dbl
  change growByAndReplaceMaxPhysCost req ≤ physAvail at hphys_guard
  change growByAndReplaceMaxSlotsCost req ≤ slotsAvail at hslots_guard
  let newCap := growByAndReplaceCap 22 req
  let w0 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0
  have hnewCap_ge48 : 48 ≤ newCap := growByAndReplaceCap_ge_48 (by omega)
  have hnewCap_even : newCap % 2 = 0 := growByAndReplaceCap_even 22 req
  have hnewCap_gt_req : req < newCap := growByAndReplaceCap_gt_req 22 req
  have hnewCap_le_dbl : newCap ≤ Pure.alignAllocSize (2 * req) :=
    growByAndReplaceCap_le_double (by omega)
  have hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
    Nat.le_trans hnewCap_le_dbl hmax_dbl
  have hnewCap_phys_le : Mallocng.Pure.mallocPhysCost newCap ≤ growByAndReplaceMaxPhysCost req :=
    mallocPhysCost_le_growByAndReplaceMaxPhysCost hnewCap_gt_req hnewCap_le_dbl
  have hnewCap_slots_le : Mallocng.Pure.mallocSlotsCost newCap ≤ growByAndReplaceMaxSlotsCost req :=
    mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hnewCap_gt_req
  have hnewCap_phys : Mallocng.Pure.mallocPhysCost newCap ≤ physAvail :=
    Nat.le_trans hnewCap_phys_le hphys_guard
  have hnewCap_slots : Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail :=
    Nat.le_trans hnewCap_slots_le hslots_guard
  have hreq_small : req < 2 ^ 40 := by
    have hge := Pure.alignAllocSize_ge (2 * req)
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_dbl; omega
  have hnewCap_lt64 : newCap < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hnewCap_max; omega
  have hx12_eq : rb0.x2 + rb0.x1 = BitVec.ofNat 64 req := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hx3_bv : rb0.x3 = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx4_bv : rb0.x4 = BitVec.ofNat 64 rb0.x4.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hx5_bv : rb0.x5 = BitVec.ofNat 64 rb0.x5.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hx6_bv : rb0.x6 = BitVec.ofNat 64 srcBs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hx6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcode')))) ?_
  sym_stack_alloc 112
  have hsp_align : (rb0.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb0.sp.toNat; exact hsp_bound)]
    change (rb0.sp.toNat - 112) % 16 = 0; omega
  stack_frame split (rb0.sp - 112#64) [8, 8, 16, 16, 16, 16, 16, 16]
  sym_steps to 0x2c
  sym_branch hcmn
  · exfalso
    rw [hx12_eq] at hcmn
    have hr : (BitVec.ofNat 64 req).toNat = req := Nat.mod_eq_of_lt (by omega)
    rw [hr, decide_eq_true_eq] at hcmn
    omega
  sym_steps to 0x34
  have hbyte0_split := ptsToU64_split_byte0 rb0.x0 .full w0
  sep_rw [hbyte0_split]
  sym_steps to 0x38
  sep_rw [← hbyte0_split]
  sym_steps to 0xa0
  have hx26_eq :
      let x9 := if (!(w0.extractLsb' 0 8).getLsbD 0) = true
        then BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)
        else (w0 &&& 18446744073709551614#64) - 1#64
      let x10 := x9 <<< 1
      let mx := if decide (x10 < rb0.x2 + rb0.x1) = true then rb0.x2 + rb0.x1 else x10
      let rounded := (mx &&& 18446744073709551608#64) + 8#64
      let sat := if decide (9223372036854775795#64 < x9) = true then
        18446744073709551608#64 else rounded
      (if (sat == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else sat) =
        BitVec.ofNat 64 newCap := by
    have hb0 : (w0.extractLsb' 0 8).getLsbD 0 = false := sso_w0_b0_lsb0 hlen hslack
    have h22 : BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = BitVec.ofNat 64 22 := by decide
    dsimp only
    rw [hb0, Bool.not_false, ite_eq_left rfl, h22, hx12_eq]
    exact grow_cap_bv_eq (curCap := 22) (req := req) (by omega) (by omega) hmax_dbl
  have hnew_req : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCap_lt64]; omega
  have hpre_max : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    rw [hnew_req]; exact hnewCap_max
  have hpre_phys : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
    rw [hnew_req]; exact hnewCap_phys
  have hpre_slots : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
    rw [hnew_req]; exact hnewCap_slots
  have hnew_cap : newStack ≤ 112 + remStack - 112 := by
    rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
  rw [hx26_eq]
  sym_call hnew
  sym_bind_regs rb_new
  have hsimd_new : SimdCalleePreserved rb0 rb_new :=
    ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
     hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  rw [hnew_req]
  sym_open_inv [] as ⟨hnew_ne, _hnew_align, hnew_va, hnew_va64⟩
  -- Step `+0xa4..+0xb4`: `ldr x28, [x19, #16]; tst x22, #1; mov x27, x0; csinc x25, x28, x19, ne`.
  sym_steps to 0xb4
  sym_bind_regs rb_pre1
  have hcsinc_sso :
      (if (w0.getLsbD 0) = true then Arm64.word64OfBytesLE (ssoAll24 bs slack) 16 else rb0.x0 + 1#64) =
        rb0.x0 + 1#64 := by
    rw [sso_w0_lsb0 hlen hslack]; rfl
  have hstack_eq : 112 + remStack - 112 = remStack := by omega
  have hsp8 : (rb0.sp - 112#64) + 8#64 = rb0.sp - 104#64 := bv64_sub_add_const rb0.sp 112 8 (by omega)
  have hsp16 : (rb0.sp - 112#64) + 16#64 = rb0.sp - 96#64 := bv64_sub_add_const rb0.sp 112 16 (by omega)
  have hsp32 : (rb0.sp - 112#64) + 32#64 = rb0.sp - 80#64 := bv64_sub_add_const rb0.sp 112 32 (by omega)
  have hsp48 : (rb0.sp - 112#64) + 48#64 = rb0.sp - 64#64 := bv64_sub_add_const rb0.sp 112 48 (by omega)
  have hsp64 : (rb0.sp - 112#64) + 64#64 = rb0.sp - 48#64 := bv64_sub_add_const rb0.sp 112 64 (by omega)
  have hsp80 : (rb0.sp - 112#64) + 80#64 = rb0.sp - 32#64 := bv64_sub_add_const rb0.sp 112 80 (by omega)
  have hsp96 : (rb0.sp - 112#64) + 96#64 = rb0.sp - 16#64 := bv64_sub_add_const rb0.sp 112 96 (by omega)
  rw [hstack_eq, hsp8, hsp16, hsp32, hsp48, hsp64, hsp80, hsp96]
  -- Convert 3 SSO words back into byte fields so `memmove` sees `ptsTo (rb0.x0 + 1#64) .full bs`.
  have hsso_bytes := (sso_to_words (strPtr := rb0.x0) hlen hslack).symm
  sep_rw [hsso_bytes]
  -- Chain Phase 3a (`copy1`) -> Phase 3b (`copy2`) -> Phase 3c (`copy3`) -> Phase 4 (`tail_sso`).
  refine Reaches.mono_pre (by sep_perm)
    (grow_copy1_ok
      (rb0 := rb0) (rb := rb_pre1) (oldDataPtr := rb0.x0 + 1#64) (newPtr := rb_ret.x0)
      (bs := bs) (nCopy := rb0.x4.toNat) (newCap := newCap) (remStack := remStack)
      rfl hsp_align hx4_bv hcsinc_sso
      rfl (by omega) (by omega) hnew_va (by omega) hsimd_new
      hcode hven_memmove1 hmemmove fun rb1 hcs1 hsimd1 => ?_)
  refine Reaches.mono_pre (by simp only [ptsToU64]; sep_perm)
    (grow_copy2_ok
      (rb0 := rb0) (rb := rb1) (newPtr := rb_ret.x0) (dq := dq) (srcBs := srcBs)
      (nCopy := rb0.x4.toNat) (newCap := newCap) (remStack := remStack)
      hcs1.sp_eq hsp_align
      (hcs1.x20_eq.trans hx6_bv)
      (hcs1.x21_eq.trans hx4_bv)
      hcs1.x27_eq (by omega) hnew_va hsimd1
      hcode hven_memcpy hmemcpy fun rb2 hcs2 hsimd2 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (grow_copy3_ok
      (rb0 := rb0) (rb := rb2) (oldDataPtr := rb0.x0 + 1#64) (newPtr := rb_ret.x0)
      (bs := bs) (nCopy := rb0.x4.toNat) (nDel := rb0.x5.toNat) (nAdd := srcBs.length)
      (newCap := newCap) (remStack := remStack)
      (hcs2.sp_eq.trans hcs1.sp_eq) hsp_align
      (hcs2.x20_eq.trans (hcs1.x20_eq.trans hx6_bv))
      (hcs2.x21_eq.trans (hcs1.x21_eq.trans hx4_bv))
      (hcs2.x23_eq.trans (hcs1.x23_eq.trans hx5_bv))
      (hcs2.x24_eq.trans (hcs1.x24_eq.trans hx3_bv))
      (hcs2.x25_eq.trans (hcs1.x25_eq.trans hcsinc_sso))
      (hcs2.x27_eq.trans hcs1.x27_eq)
      hnd (by omega) hnew_va (by omega) hsimd2
      hcode hven_memmove2 hmemmove fun rb3 hsp3 hx19_3 hx20_3 hx21_3 hx22_3 hx24_3 hx26_3 hx27_3 _hx28_3 hsimd3 => ?_)
  refine Reaches.mono_pre ?_
    (grow_tail_sso_ok (heap := heap) (block := block)
      (rb0 := rb0) (rb := rb3) (w0Mask := w0 &&& 18446744073709551614#64)
      (newPtr := rb_ret.x0) (dq := dq) (bs := bs) (slack := slack) (srcBs := srcBs)
      (req := req) (newCap := newCap) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (phys' := physAvail - Mallocng.Pure.mallocPhysCost newCap)
      (slots' := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
      (remStack := remStack)
      hsp hsp_bound hsp3
      (hx19_3.trans (hcs2.x19_eq.trans hcs1.x19_eq))
      (hx20_3.trans (hcs2.x20_eq.trans (hcs1.x20_eq.trans hx6_bv)))
      (hx21_3.trans (hcs2.x21_eq.trans (hcs1.x21_eq.trans hx4_bv)))
      (hx22_3.trans (hcs2.x22_eq.trans hcs1.x22_eq))
      hx24_3
      (hx26_3.trans (hcs2.x26_eq.trans hcs1.x26_eq))
      (hx27_3.trans (hcs2.x27_eq.trans hcs1.x27_eq))
      hlen hslack hnd hfit hnewCap_gt_req hnewCap_even (by omega)
      hnew_ne hnew_va (by omega) (by omega) (by omega) hsimd3)
  unfold GrowSavedFrame
  simp only [ptsToU64]
  sep_cancel

private theorem grow_long_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hx3 : rb0.x3.toNat = bs.length)
    (hnd : rb0.x4.toNat + rb0.x5.toNat ≤ bs.length)
    (hx6 : rb0.x6.toNat = srcBs.length)
    (hfit : bs.length - rb0.x5.toNat + srcBs.length ≤ rb0.x1.toNat + rb0.x2.toNat)
    (hgt22 : 22 < rb0.x1.toNat + rb0.x2.toNat)
    (hreq64 : rb0.x1.toNat + rb0.x2.toNat < 2 ^ 64)
    (hguard : growByAndReplaceGuard physAvail slotsAvail (rb0.x1.toNat + rb0.x2.toNat))
    (cap : Nat) (dataPtr : BitVec 64)
    (hcap_le : cap - 1 ≤ rb0.x1.toNat + rb0.x2.toNat)
    (hcap_even : cap % 2 = 0) (hcap_ge24 : 24 ≤ cap) (hlen_lt : bs.length < cap)
    (hdata_ne : dataPtr ≠ 0#64) (hdata_va : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    let req := rb0.x1.toNat + rb0.x2.toNat
    let newBs := bs.take rb0.x4.toNat ++ srcBs ++ bs.drop (rb0.x4.toNat + rb0.x5.toNat)
    let remStack := Nat.max newStack deleteStack
    Reaches onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (rb0.x0 + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗
       (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + remStack) ∗
        ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗
        (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
          ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb0.x0 newBs cap' dataPtr') ∗
        ptsTo rb0.x7 dq srcBs ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
            slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
          heap phys' slots')) := by
  intro req newBs remStack
  rcases hguard with ⟨hmax_dbl, hphys_guard, hslots_guard⟩
  change Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ at hmax_dbl
  change growByAndReplaceMaxPhysCost req ≤ physAvail at hphys_guard
  change growByAndReplaceMaxSlotsCost req ≤ slotsAvail at hslots_guard
  let curCap := cap - 1
  let newCap := growByAndReplaceCap curCap req
  let w0 := BitVec.ofNat 64 cap ||| 1#64
  have hcur22 : 22 ≤ curCap := by omega
  have hnewCap_ge48 : 48 ≤ newCap := growByAndReplaceCap_ge_48 hcur22
  have hnewCap_even : newCap % 2 = 0 := growByAndReplaceCap_even curCap req
  have hnewCap_gt_req : req < newCap := growByAndReplaceCap_gt_req curCap req
  have hnewCap_le_dbl : newCap ≤ Pure.alignAllocSize (2 * req) :=
    growByAndReplaceCap_le_double hcap_le
  have hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
    Nat.le_trans hnewCap_le_dbl hmax_dbl
  have hnewCap_phys_le : Mallocng.Pure.mallocPhysCost newCap ≤ growByAndReplaceMaxPhysCost req :=
    mallocPhysCost_le_growByAndReplaceMaxPhysCost hnewCap_gt_req hnewCap_le_dbl
  have hnewCap_slots_le : Mallocng.Pure.mallocSlotsCost newCap ≤ growByAndReplaceMaxSlotsCost req :=
    mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hnewCap_gt_req
  have hnewCap_phys : Mallocng.Pure.mallocPhysCost newCap ≤ physAvail :=
    Nat.le_trans hnewCap_phys_le hphys_guard
  have hnewCap_slots : Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail :=
    Nat.le_trans hnewCap_slots_le hslots_guard
  have hreq_small : req < 2 ^ 40 := by
    have hge := Pure.alignAllocSize_ge (2 * req)
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_dbl; omega
  have hcap_lt64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdata_va; omega
  have hnewCap_lt64 : newCap < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hnewCap_max; omega
  have hx12_eq : rb0.x2 + rb0.x1 = BitVec.ofNat 64 req := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hx3_bv : rb0.x3 = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx4_bv : rb0.x4 = BitVec.ofNat 64 rb0.x4.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hx5_bv : rb0.x5 = BitVec.ofNat 64 rb0.x5.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hx6_bv : rb0.x6 = BitVec.ofNat 64 srcBs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hx6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode' : ctx ⊢ (ctx ∗ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcode'))))))) ?_
  sym_stack_alloc 112
  have hsp_align : (rb0.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb0.sp.toNat; exact hsp_bound)]
    change (rb0.sp.toNat - 112) % 16 = 0; omega
  stack_frame split (rb0.sp - 112#64) [8, 8, 16, 16, 16, 16, 16, 16]
  sym_steps to 0x2c
  sym_branch hcmn
  · exfalso
    rw [hx12_eq] at hcmn
    have hr : (BitVec.ofNat 64 req).toNat = req := Nat.mod_eq_of_lt (by omega)
    rw [hr, decide_eq_true_eq] at hcmn
    omega
  sym_steps to 0x34
  have hbyte0_split := ptsToU64_split_byte0 rb0.x0 .full w0
  sep_rw [hbyte0_split]
  sym_steps to 0x38
  sep_rw [← hbyte0_split]
  sym_steps to 0xa0
  have hw0_mask : (w0 &&& 18446744073709551614#64) = BitVec.ofNat 64 cap := long_w0_mask hcap_even
  have hcap_sub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 curCap := by
    apply BitVec.eq_of_toNat_eq
    have h1le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 cap := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
      omega
    rw [BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64, Nat.mod_eq_of_lt (by omega : curCap < 2 ^ 64)]
  have hx26_eq :
      let x9 := if (!(w0.extractLsb' 0 8).getLsbD 0) = true
        then BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)
        else (w0 &&& 18446744073709551614#64) - 1#64
      let x10 := x9 <<< 1
      let mx := if decide (x10 < rb0.x2 + rb0.x1) = true then rb0.x2 + rb0.x1 else x10
      let rounded := (mx &&& 18446744073709551608#64) + 8#64
      let sat := if decide (9223372036854775795#64 < x9) = true then
        18446744073709551608#64 else rounded
      (if (sat == 24#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) else sat) =
        BitVec.ofNat 64 newCap := by
    have hb0 : (w0.extractLsb' 0 8).getLsbD 0 = true := long_capWord_byte0_getLsbD0 cap
    dsimp only
    rw [hb0, Bool.not_true, ite_eq_right Bool.false_ne_true, hw0_mask, hcap_sub1, hx12_eq]
    exact grow_cap_bv_eq (curCap := curCap) (req := req) hcur22 hcap_le hmax_dbl
  have hnew_req : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCap_lt64]; omega
  have hpre_max : max (BitVec.ofNat 64 newCap).toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    rw [hnew_req]; exact hnewCap_max
  have hpre_phys : Mallocng.Pure.mallocPhysCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ physAvail := by
    rw [hnew_req]; exact hnewCap_phys
  have hpre_slots : Mallocng.Pure.mallocSlotsCost (max (BitVec.ofNat 64 newCap).toNat 1) ≤ slotsAvail := by
    rw [hnew_req]; exact hnewCap_slots
  have hnew_cap : newStack ≤ 112 + remStack - 112 := by
    rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
  rw [hx26_eq]
  sym_call hnew
  sym_bind_regs rb_new
  have hsimd_new : SimdCalleePreserved rb0 rb_new :=
    ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
     hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  rw [hnew_req]
  sym_open_inv [] as ⟨hnew_ne, _hnew_align, hnew_va, hnew_va64⟩
  sym_steps to 0xb4
  sym_bind_regs rb_pre1
  have hcsinc_long :
      (if (w0.getLsbD 0) = true then dataPtr else rb0.x0 + 1#64) = dataPtr := by
    rw [long_w0_lsb0]; rfl
  have hstack_eq : 112 + remStack - 112 = remStack := by omega
  have hsp8 : (rb0.sp - 112#64) + 8#64 = rb0.sp - 104#64 := bv64_sub_add_const rb0.sp 112 8 (by omega)
  have hsp16 : (rb0.sp - 112#64) + 16#64 = rb0.sp - 96#64 := bv64_sub_add_const rb0.sp 112 16 (by omega)
  have hsp32 : (rb0.sp - 112#64) + 32#64 = rb0.sp - 80#64 := bv64_sub_add_const rb0.sp 112 32 (by omega)
  have hsp48 : (rb0.sp - 112#64) + 48#64 = rb0.sp - 64#64 := bv64_sub_add_const rb0.sp 112 48 (by omega)
  have hsp64 : (rb0.sp - 112#64) + 64#64 = rb0.sp - 48#64 := bv64_sub_add_const rb0.sp 112 64 (by omega)
  have hsp80 : (rb0.sp - 112#64) + 80#64 = rb0.sp - 32#64 := bv64_sub_add_const rb0.sp 112 80 (by omega)
  have hsp96 : (rb0.sp - 112#64) + 96#64 = rb0.sp - 16#64 := bv64_sub_add_const rb0.sp 112 96 (by omega)
  rw [hstack_eq, hsp8, hsp16, hsp32, hsp48, hsp64, hsp80, hsp96]
  have hsplit_old_nul : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) := by
    rw [ptsTo_append (by simp; omega), ptsToU8]
  sep_rw [hsplit_old_nul]
  refine Reaches.mono_pre (by sep_perm)
    (grow_copy1_ok
      (rb0 := rb0) (rb := rb_pre1) (oldDataPtr := dataPtr) (newPtr := rb_ret.x0)
      (bs := bs) (nCopy := rb0.x4.toNat) (newCap := newCap) (remStack := remStack)
      rfl hsp_align hx4_bv hcsinc_long
      rfl (by omega) (by omega) hnew_va (by omega) hsimd_new
      hcode hven_memmove1 hmemmove fun rb1 hcs1 hsimd1 => ?_)
  refine Reaches.mono_pre (by simp only [ptsToU64]; sep_perm)
    (grow_copy2_ok
      (rb0 := rb0) (rb := rb1) (newPtr := rb_ret.x0) (dq := dq) (srcBs := srcBs)
      (nCopy := rb0.x4.toNat) (newCap := newCap) (remStack := remStack)
      hcs1.sp_eq hsp_align
      (hcs1.x20_eq.trans hx6_bv)
      (hcs1.x21_eq.trans hx4_bv)
      hcs1.x27_eq (by omega) hnew_va hsimd1
      hcode hven_memcpy hmemcpy fun rb2 hcs2 hsimd2 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (grow_copy3_ok
      (rb0 := rb0) (rb := rb2) (oldDataPtr := dataPtr) (newPtr := rb_ret.x0)
      (bs := bs) (nCopy := rb0.x4.toNat) (nDel := rb0.x5.toNat) (nAdd := srcBs.length)
      (newCap := newCap) (remStack := remStack)
      (hcs2.sp_eq.trans hcs1.sp_eq) hsp_align
      (hcs2.x20_eq.trans (hcs1.x20_eq.trans hx6_bv))
      (hcs2.x21_eq.trans (hcs1.x21_eq.trans hx4_bv))
      (hcs2.x23_eq.trans (hcs1.x23_eq.trans hx5_bv))
      (hcs2.x24_eq.trans (hcs1.x24_eq.trans hx3_bv))
      (hcs2.x25_eq.trans (hcs1.x25_eq.trans hcsinc_long))
      (hcs2.x27_eq.trans hcs1.x27_eq)
      hnd (by omega) hnew_va (by omega) hsimd2
      hcode hven_memmove2 hmemmove fun rb3 hsp3 hx19_3 hx20_3 hx21_3 hx22_3 hx24_3 hx26_3 hx27_3 hx28_3 hsimd3 => ?_)
  refine Reaches.mono_pre ?_
    (grow_tail_long_ok (ctx := ctx) (heap := heap) (block := block)
      (rb0 := rb0) (rb := rb3) (dataPtr := dataPtr) (newPtr := rb_ret.x0)
      (dq := dq) (bs := bs) (srcBs := srcBs)
      (req := req) (cap := cap) (newCap := newCap)
      (physAvail := physAvail) (slotsAvail := slotsAvail)
      (physAfter := physAvail - Mallocng.Pure.mallocPhysCost newCap)
      (slotsAfter := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
      (deleteStack := deleteStack) (remStack := remStack)
      hsp hsp_bound hsp3
      (hx19_3.trans (hcs2.x19_eq.trans hcs1.x19_eq))
      (hx20_3.trans (hcs2.x20_eq.trans (hcs1.x20_eq.trans hx6_bv)))
      (hx21_3.trans (hcs2.x21_eq.trans (hcs1.x21_eq.trans hx4_bv)))
      (hx22_3.trans (hcs2.x22_eq.trans hcs1.x22_eq))
      hx24_3
      (hx26_3.trans (hcs2.x26_eq.trans hcs1.x26_eq))
      (hx27_3.trans (hcs2.x27_eq.trans hcs1.x27_eq))
      (hx28_3.trans (hcs2.x28_eq.trans hcs1.x28_eq))
      (by omega) hlen_lt hdata_ne hnd hfit hnewCap_gt_req hnewCap_even (by omega)
      hnew_ne hnew_va (by omega) (Nat.le_max_right _ _) (by omega) (by omega) hsimd3
      hcode hven_del (hdel dataPtr cap _ _))
  unfold GrowSavedFrame
  rw [hw0_mask]
  simp only [ptsToU64]
  sep_cancel

/-! ## 6. Public Atom & `@[fn_spec]` Symbol Theorems -/

/-- Budgeted `AbiCallOk` theorem for `std_1_basic_string_grow_by_and_replaceAtom`
    (`basic_string<char>::__grow_by_and_replace`, 83 insns). -/
theorem libcxx_string_grow_by_and_replace_budget_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [libcxxStringGrowByAndReplaceBudgetSpec]
  sym_open_inv [LibcxxStringCapLeAt] as ⟨hx3, hnd, hx6, hfit, hgt22, hreq64, hguard⟩
  sym_split_or
  · -- SSO branch.
    sym_open_inv [LibcxxStringSsoAt] as ⟨hlen⟩
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
        fun slack hslack => ?_)
    refine Reaches.mono_pre ?_
      (grow_sso_ok heap block dq bs srcBs physAvail slotsAvail newStack deleteStack rb0
        hsp hx3 hnd hx6 hfit hgt22 hreq64 hguard hlen slack hslack
        hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hnew hmemmove hmemcpy)
    sep_rw [sso_to_words hlen hslack]
    sep_perm
  · -- Long branch.
    sym_open_inv [LibcxxStringLongAt] as ⟨cap, dataPtr, hcap_le, hcap_even, hcap_ge24, hlen_lt, hdata_ne, hdata_va⟩
    refine Reaches.mono_pre (by sep_perm)
      (grow_long_ok heap block dq bs srcBs physAvail slotsAvail newStack deleteStack rb0
        hsp hx3 hnd hx6 hfit hgt22 hreq64 hguard cap dataPtr
        hcap_le hcap_even hcap_ge24 hlen_lt hdata_ne hdata_va
        hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
        hnew hmemmove hmemcpy hdel)

/-- Budgeted symbol-level `AbiCallOk` theorem for `__grow_by_and_replace`. -/
theorem libcxx_string_grow_by_and_replace_budget_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

/-- Adapter from `libcxxStringGrowByAndReplaceBudgetSpec` to the existential-heap
    `libcxxStringGrowByAndReplaceCappedSpec` contract. -/
theorem libcxx_string_grow_by_and_replace_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) := by
  have hbud := libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  have h := hbud rb0 (112 + Nat.max newStack deleteStack) hsp (Nat.le_refl _)
  refine Reaches.conseq Entails.rfl ?_ h
  intro pc'
  refine sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [libcxxStringGrowByAndReplaceBudgetSpec, libcxxStringGrowByAndReplaceCappedSpec]
  refine sepConj_mono ?_ (sepConj_mono Entails.rfl ?_)
  · refine sepExists_elim fun cap' => sepExists_elim fun dataPtr' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact libcxxStringAt_of_long block rb0.x0 _ cap' dataPtr'
  · refine sepExists_elim fun phys' => sepExists_elim fun slots' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact Entails.trans (sepExists_intro (heap phys') slots')
      (sepExists_intro (fun p => ∃ₛ s, heap p s) phys')

/-- Registered `@[fn_spec]` contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"]
theorem libcxx_string_grow_by_and_replace_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_grow_by_and_replace_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

end VerifiedLibraries.Libcxx

end
