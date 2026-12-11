/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal

/-!
# `core::fmt::num::imp::_fmt_inner` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64`)

Verifies `<u64 as core::fmt::num::imp::DisplayInt>::_fmt_inner` (`@[fn_spec]`): formats `v` into the
suffix of a 20-byte scratch buffer `[bufPtr, bufPtr + 20)`, returning `20 - digits.length` in `x0`.
-/

set_option autoImplicit false
@[expose] public section
namespace VerifiedLibraries.RustStd
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract for `core::fmt::num::imp::_fmt_inner` on a 20-byte scratch buffer. -/
def fmtInnerU64Spec (v bufPtr : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = 20#64 ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit bufPtr 20
  post := fun _ rb' =>
    let digits := formatDecimalNat v.toNat; let off := 20 - digits.length
    ⌜rb'.x0 = BitVec.ofNat 64 off⌝ ∗ ptsToUninit bufPtr off ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits

#derive_abi_frames fmtInnerU64Spec

private theorem lut_atom_bytes_eq : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes = Pure.decDigitsLut := by decide +kernel
private theorem lut_extract_pair {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k)) .discarded (Pure.twoDigitsAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide +kernel)
  rwa [lut_atom_bytes_eq, Pure.decDigitsLut_pair hk] at hex
private theorem decDigitsLut_take1_even {k : Nat} (hk : k < 100) :
    (Pure.decDigitsLut.drop (2 * k)).take 1 = [Pure.digitAscii (k / 10)] := by
  simpa [List.take_take] using congrArg (List.take 1) (Pure.decDigitsLut_pair hk)
private theorem decDigitsLut_take1_odd {k : Nat} (hk : k < 100) :
    (Pure.decDigitsLut.drop (2 * k + 1)).take 1 = [Pure.digitAscii (k % 10)] := by
  revert hk; suffices ∀ j : Fin 100, (Pure.decDigitsLut.drop (2 * j.val + 1)).take 1 = [Pure.digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel
private theorem lut_extract_even {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k)) .discarded [Pure.digitAscii (k / 10)] := by
  have hex := roDataAtomLoaded_extract_slice (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k) (len := 1) (by change 2 * k + 1 ≤ 200; omega) rfl (by decide +kernel)
  rwa [lut_atom_bytes_eq, decDigitsLut_take1_even hk] at hex
private theorem lut_extract_odd {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k + 1)) .discarded [Pure.digitAscii (k % 10)] := by
  have hex := roDataAtomLoaded_extract_slice (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide +kernel)
  rwa [lut_atom_bytes_eq, decDigitsLut_take1_odd hk] at hex

/-! ## Pure BitVec & Address Arithmetic Helpers -/

private theorem bv64_sub_nat {a b : Nat} (hb : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [show a = (a - b) + b by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem ubfiz_digit_eq {q : Nat} (hq : q < 10) :
    (BitVec.ofNat 64 q &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1 = BitVec.ofNat 64 (2 * q) := by
  revert hq; suffices ∀ j : Fin 10, (BitVec.ofNat 64 j.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1 =
      BitVec.ofNat 64 (2 * j.val) by intro hq; exact this ⟨q, hq⟩
  decide +kernel
private theorem truncate32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 from by decide, Nat.mod_mul_right_mod]
private theorem zeroExtend64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
private theorem ubfx_2_14_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
      (w >>> 2) &&& 0x3fff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change ((w.toNat >>> 2) &&& 16383) % 4294967296 = (w.toNat >>> 2) &&& 16383
  exact Nat.mod_eq_of_lt (by rw [show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
private theorem lsr17_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 17) = w >>> 17 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; have := w.isLt; omega)
private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    (BitVec.ofNat 64 k) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk; suffices ∀ j : Fin 100, (BitVec.ofNat 64 j.val) <<< 1 = BitVec.ofNat 64 (2 * j.val) by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel
private theorem uxtw1_ofNat64 {k : Nat} (hk : k < 100) :
    ((BitVec.ofNat 64 k).truncate 32).zeroExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk; suffices ∀ j : Fin 100, ((BitVec.ofNat 64 j.val).truncate 32).zeroExtend 64 <<< 1 =
      BitVec.ofNat 64 (2 * j.val) by intro hk; exact this ⟨k, hk⟩
  decide +kernel
private theorem uxth1_ofNat64 {k : Nat} (hk : k < 100) :
    ((BitVec.ofNat 64 k).truncate 16).zeroExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk; suffices ∀ j : Fin 100, ((BitVec.ofNat 64 j.val).truncate 16).zeroExtend 64 <<< 1 =
      BitVec.ofNat 64 (2 * j.val) by intro hk; exact this ⟨k, hk⟩
  decide +kernel
private theorem umulh_lsr11_div10000 {n : Nat} (hn : n < 2 ^ 64) :
    (((BitVec.ofNat 64 n).zeroExtend 128 * 0x346dc5d63886594b#128) >>> 64).truncate 64 >>> 11 =
      BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  have hm_lt : n * 0x346dc5d63886594b < 2 ^ 128 := by omega
  have hq_lt : (n * 0x346dc5d63886594b) / 2 ^ 64 < 2 ^ 64 := by omega
  have hres_lt : n / 10000 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show (0x346dc5d63886594b#128 : BitVec 128).toNat = 0x346dc5d63886594b from rfl,
      Nat.mod_eq_of_lt hm_lt, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hq_lt, Pure.div_10000_magic hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hres_lt]
private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 = BitVec.ofNat 32 (r / 100) := by
  have hr32 : r < 2 ^ 32 := by omega
  have hq4 : r / 4 < 16384 := by omega
  have hm_lt : (r / 4) * 5243 < 2 ^ 32 := by omega
  have h1 : ((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) = BitVec.ofNat 32 (r / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32]
    change (r >>> 2) &&& 16383 = (r / 4) % 4294967296
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show (16383 : Nat) = 2 ^ 14 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hq4, Nat.mod_eq_of_lt (by omega)]
  rw [h1]; apply BitVec.eq_of_toNat_eq; have hq4_32 : r / 4 < 2 ^ 32 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq4_32,
      show (5243#32 : BitVec 32).toNat = 5243 from rfl, Nat.mod_eq_of_lt hm_lt,
      Nat.shiftRight_eq_div_pow, show 2 ^ 17 = 131072 from rfl, Pure.div_100_magic hr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem mod100_msub_w32 (r : Nat) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 100#32 = BitVec.ofNat 32 (r % 100) := by
  conv => lhs; arg 1; rw [show r = (r / 100) * 100 + r % 100 by omega]
  change BitVec.ofNat 32 ((r / 100) * 100 + r % 100) - BitVec.ofNat 32 (r / 100) * BitVec.ofNat 32 100 = _
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]
private theorem mod10000_msub_w32 (n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  conv => lhs; arg 1; rw [show n = (n / 10000) * 10000 + n % 10000 by omega]
  change BitVec.ofNat 32 ((n / 10000) * 10000 + n % 10000) -
      BitVec.ofNat 32 (n / 10000) * BitVec.ofNat 32 10000 = _
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]
private theorem bv64_add_ofNat_step (base : BitVec 64) {a b : Nat} (hab : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hab]
private theorem ptsTo_merge_suffix (base : BitVec 64) {off : Nat} (bs1 bs2 : List (BitVec 8))
    (hbnd : off + bs1.length + bs2.length < 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) .full bs2) =
    ptsTo (base + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  rw [← bv64_add_ofNat_step base (by omega : off + bs1.length < 2 ^ 64),
      ← ptsTo_append (by omega : bs1.length + bs2.length ≤ 2 ^ 64)]
private theorem leBytes16_word16_twoDigits {k : Nat} (hk : k < 100) :
    leBytes16 (word16OfBytesLE (AtomSep.Pure.readSlice (Pure.twoDigitsAscii k) 0 2) 0) =
      Pure.twoDigitsAscii k := by
  revert hk; suffices ∀ j : Fin 100,
      leBytes16 (word16OfBytesLE (AtomSep.Pure.readSlice (Pure.twoDigitsAscii j.val) 0 2) 0) =
        Pure.twoDigitsAscii j.val by intro hk; exact this ⟨k, hk⟩
  decide +kernel
private theorem bv64_add20_sub20 (x : BitVec 64) : 20#64 + (x - 20#64) = x := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
private theorem bv64_sub18_add20 (x : BitVec 64) : (x - 18#64) + 20#64 = x + 2#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem bv64_add16_sub18 (x : BitVec 64) : (x + 16#64) - 18#64 = x - 2#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem bv64_sub20_sub4 {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    (BitVec.ofNat 64 pos - 20#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 20#64 := by
  rw [← bv64_sub_nat hlo (by omega : pos < 2 ^ 64)]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem bv64_slot_sub4 (base : BitVec 64) {pos : Nat} (hlo : 8 ≤ pos) (hhi : pos ≤ 20) :
    ((base + BitVec.ofNat 64 (pos - 4)) - 18#64) - 4#64 = (base + BitVec.ofNat 64 (pos - 8)) - 18#64 := by
  have hstep := bv64_add_ofNat_step base (a := pos - 8) (b := 4) (by omega)
  rw [show (pos - 8) + 4 = pos - 4 by omega] at hstep
  rw [← hstep]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem ptsToUninit_split_four (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - 4) ∗ ptsToUninit (base + BitVec.ofNat 64 (pos - 4)) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 1#64) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 3#64) 1) := by
  let s0 := base + BitVec.ofNat 64 (pos - 4)
  have h0 : ptsToUninit base pos = (ptsToUninit base (pos - 4) ∗ ptsToUninit s0 4) := by
    (conv => lhs; rw [show pos = (pos - 4) + 4 by omega]); exact ptsToUninit_add (by omega)
  have h1 : ptsToUninit s0 4 = (ptsToUninit s0 1 ∗ ptsToUninit (s0 + 1#64) 3) :=
    ptsToUninit_add (m := 1) (n := 3) (by decide)
  have h2 : ptsToUninit (s0 + 1#64) 3 = (ptsToUninit (s0 + 1#64) 1 ∗ ptsToUninit (s0 + 2#64) 2) := by
    have h := ptsToUninit_add (addr := s0 + 1#64) (m := 1) (n := 2) (by decide)
    rwa [BitVec.add_assoc s0 1#64 1#64] at h
  have h3 : ptsToUninit (s0 + 2#64) 2 = (ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1) := by
    have h := ptsToUninit_add (addr := s0 + 2#64) (m := 1) (n := 1) (by decide)
    rwa [BitVec.add_assoc s0 2#64 1#64] at h
  rw [h0, h1, h2, h3]
private theorem ptsTo_merge_four (base : BitVec 64) {pos : Nat}
    (d0 d1 d2 d3 : BitVec 8) (suffixBs : List (BitVec 8))
    (hlo : 4 ≤ pos) (hbnd : pos + suffixBs.length ≤ 20) :
    (ptsTo (base + BitVec.ofNat 64 (pos - 4)) .full [d0] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 1#64) .full [d1] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) .full [d2] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 3#64) .full [d3] ∗
      ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs) =
    ptsTo (base + BitVec.ofNat 64 (pos - 4)) .full ([d0, d1, d2, d3] ++ suffixBs) := by
  let s0 := base + BitVec.ofNat 64 (pos - 4)
  have m01 : (ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1]) = ptsTo s0 .full [d0, d1] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0]) (bs2 := [d1]) (by simp)).symm
  have m012 : (ptsTo s0 .full [d0, d1] ∗ ptsTo (s0 + 2#64) .full [d2]) = ptsTo s0 .full [d0, d1, d2] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0, d1]) (bs2 := [d2]) (by simp)).symm
  have m0123 : (ptsTo s0 .full [d0, d1, d2] ∗ ptsTo (s0 + 3#64) .full [d3]) = ptsTo s0 .full [d0, d1, d2, d3] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0, d1, d2]) (bs2 := [d3]) (by simp)).symm
  have msuf := ptsTo_merge_suffix base (off := pos - 4) [d0, d1, d2, d3] suffixBs (by simp; omega)
  rw [show (pos - 4) + ([d0, d1, d2, d3] : List (BitVec 8)).length = pos by simp; omega] at msuf
  calc
    (ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsTo (s0 + 2#64) .full [d2] ∗
        ptsTo (s0 + 3#64) .full [d3] ∗ ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs)
      = ((((ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1]) ∗ ptsTo (s0 + 2#64) .full [d2]) ∗
          ptsTo (s0 + 3#64) .full [d3]) ∗ ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs) := by ac_rfl
    _ = ptsTo s0 .full ([d0, d1, d2, d3] ++ suffixBs) := by rw [m01, m012, m0123, msuf]

/-! ## Tail Blocks `+0x13c`, `+0x128`, & `+0xfc` -/

private structure FmtInnerSaved (rb rb_mid : MachineRegs) : Prop where
  sp_eq : rb_mid.sp = rb.sp - 16#64
  x19_eq : rb_mid.x19 = rb.x19
  x20_eq : rb_mid.x20 = rb.x20
  x21_eq : rb_mid.x21 = rb.x21
  x22_eq : rb_mid.x22 = rb.x22
  x23_eq : rb_mid.x23 = rb.x23
  x24_eq : rb_mid.x24 = rb.x24
  x25_eq : rb_mid.x25 = rb.x25
  x26_eq : rb_mid.x26 = rb.x26
  x27_eq : rb_mid.x27 = rb.x27
  x28_eq : rb_mid.x28 = rb.x28
  simd_eq : rb_mid.simd = rb.simd

private abbrev FmtInnerFrame (rb : MachineRegs) (bufPtr : BitVec 64) (pos : Nat) (suffixBs : List (BitVec 8)) : SepProp :=
  StackBelow (rb.sp - 16#64) 0 ∗ ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs
private abbrev FmtInnerPost (rb : MachineRegs) (v bufPtr : BitVec 64) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp 16 ∗ (fmtInnerU64Spec v bufPtr).post rb rb'

private theorem fmt_inner_at_13c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v bufPtr : BitVec 64) (q pos : Nat) (suffixBs : List (BitVec 8))
    (rb rb_mid : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (hq : q < 10) (hpos_lo : 1 ≤ pos) (hpos_len : pos + suffixBs.length = 20)
    (hfmt : Pure.digitAscii q :: suffixBs = formatDecimalNat v.toNat)
    (hx1 : rb_mid.x1 = bufPtr) (hx2 : rb_mid.x2 = BitVec.ofNat 64 pos)
    (hx9 : rb_mid.x9 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 q) (hsaved : FmtInnerSaved rb rb_mid)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    Reaches onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id + 0x13c#64)
      (ctx ∗ regsOwn rb_mid ∗ FmtInnerFrame rb bufPtr pos suffixBs) (FmtInnerPost rb v bufPtr) := by
  have _ := hsp; have _ := hsp_bound; have _ := hcode
  dsimp only [FmtInnerFrame, FmtInnerPost, fmtInnerU64Spec]
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 1) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 1)) 1) := by
    (conv => lhs; rw [show pos = (pos - 1) + 1 by omega]); exact ptsToUninit_add (by omega)
  rw [hsplit]; apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_odd (k := q) (by omega)))
  sym_steps 3; rw [hx1, hx2, hx9, hx10, hsaved.sp_eq, bv64_sub_nat hpos_lo (by omega), ubfiz_digit_eq hq]
  sym_steps 4; sym_stack_free; unfold FmtInnerPost; dsimp only [fmtInnerU64Spec]
  have hlen_fmt : (formatDecimalNat v.toNat).length = suffixBs.length + 1 := by rw [← hfmt]; simp
  have hoff_eq : 20 - (formatDecimalNat v.toNat).length = pos - 1 := by omega
  have hmerge : (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full [Pure.digitAscii q] ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full (formatDecimalNat v.toNat) := by
    have hm := ptsTo_merge_suffix bufPtr (off := pos - 1) [Pure.digitAscii q] suffixBs (by simp; omega)
    rw [show (pos - 1) + [Pure.digitAscii q].length = pos by simp; omega] at hm
    rw [hm]; change ptsTo _ .full (Pure.digitAscii q :: suffixBs) = _; rw [hfmt]
  rw [truncate8_zeroExtend64, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
      hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq,
      hsaved.simd_eq, hoff_eq, Nat.mod_eq_of_lt hq]
  apply Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp 16 ∗
      ptsToUninit bufPtr (pos - 1) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full (formatDecimalNat v.toNat))
  · rw [← hmerge]; sep_frame
  sym_ret

private theorem fmt_inner_at_128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v bufPtr : BitVec 64) (q pos : Nat) (suffixBs : List (BitVec 8))
    (rb rb_mid : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (hq : q < 10) (hpos_len : pos + suffixBs.length = 20)
    (hcases : (v = 0#64 ∧ q = 0 ∧ pos = 20 ∧ suffixBs = []) ∨
      (v ≠ 0#64 ∧ q = 0 ∧ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#64 ∧ 1 ≤ q ∧ Pure.digitAscii q :: suffixBs = formatDecimalNat v.toNat))
    (hx0 : rb_mid.x0 = v) (hx1 : rb_mid.x1 = bufPtr) (hx2 : rb_mid.x2 = BitVec.ofNat 64 pos)
    (hx9 : rb_mid.x9 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 q) (hsaved : FmtInnerSaved rb rb_mid)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    Reaches onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb_mid ∗ FmtInnerFrame rb bufPtr pos suffixBs) (FmtInnerPost rb v bufPtr) := by
  sym_branch hcbz
  · rw [hx0] at hcbz; have hv0 : v = 0#64 := of_decide_eq_true hcbz
    rcases hcases with ⟨_, hq0, hpos20, hsuf⟩ | ⟨hvne, _, _⟩ | ⟨hvne, _, _⟩
    · subst hq0 hpos20 hsuf
      exact fmt_inner_at_13c v bufPtr 0 20 [] rb _ hsp hsp_bound hq (by decide) hpos_len
        (by rw [hv0]; rfl) hx1 hx2 hx9 hx10 hsaved hcode hlut
    · exact absurd hv0 hvne
    · exact absurd hv0 hvne
  · rw [hx0] at hcbz; have hvne : v ≠ 0#64 := of_decide_eq_false hcbz; sym_branch hcbnz
    · rw [hx10] at hcbnz; have hq_ne0 : q ≠ 0 := by intro hq0; subst hq0; cases hcbnz
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, hq0, _⟩ | ⟨_, _, hfmt⟩
      · exact absurd hv0 hvne
      · exact absurd hq0 hq_ne0
      · have hu64 := (Pure.formatDecimalNat_u64_length v.isLt).2
        have hlen_fmt : (formatDecimalNat v.toNat).length = suffixBs.length + 1 := by rw [← hfmt]; simp
        exact fmt_inner_at_13c v bufPtr q pos suffixBs rb _ hsp hsp_bound hq (by omega) hpos_len
          hfmt hx1 hx2 hx9 hx10 hsaved hcode hlut
    · rw [hx10] at hcbnz
      have hq0 : q = 0 := by
        have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hcbnz)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, _, hsuf⟩ | ⟨_, hq1, _⟩
      · exact absurd hv0 hvne
      · dsimp only [FmtInnerFrame]; sym_steps 1; rw [hsaved.sp_eq, hx2]; sym_steps 1; sym_stack_free
        unfold FmtInnerPost; dsimp only [fmtInnerU64Spec]
        rw [hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq, hsaved.x24_eq,
            hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.simd_eq,
            show 20 - (formatDecimalNat v.toNat).length = pos by rw [← hsuf]; omega, hsuf]; sym_ret
      · omega

private theorem fmt_inner_at_fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v bufPtr : BitVec 64) (q pos : Nat) (suffixBs : List (BitVec 8))
    (rb rb_mid : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (hq_lo : 10 ≤ q) (hq_hi : q < 1000) (hpos_len : pos + suffixBs.length = 20)
    (hfmt : formatDecimalNat q ++ suffixBs = formatDecimalNat v.toNat)
    (hx0 : rb_mid.x0 = v) (hx1 : rb_mid.x1 = bufPtr) (hx2 : rb_mid.x2 = BitVec.ofNat 64 pos)
    (hx9 : rb_mid.x9 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 q) (hsaved : FmtInnerSaved rb rb_mid)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    Reaches onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rb_mid ∗ FmtInnerFrame rb bufPtr pos suffixBs) (FmtInnerPost rb v bufPtr) := by
  have hq_len : 2 ≤ (formatDecimalNat q).length := by
    rw [Pure.formatDecimalNat_ge_10 hq_lo, List.length_append]
    have hp := Pure.formatDecimalNat_length_pos (q / 10); simp only [List.length]; omega
  have hu64 := (Pure.formatDecimalNat_u64_length v.isLt).2
  have hlen_tot : (formatDecimalNat q).length + suffixBs.length = (formatDecimalNat v.toNat).length := by
    rw [← hfmt, List.length_append]
  have hpos_lo : 2 ≤ pos := by omega
  dsimp only [FmtInnerFrame]
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 2) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 2)) 2) := by
    (conv => lhs; rw [show pos = (pos - 2) + 2 by omega]); exact ptsToUninit_add (by omega)
  rw [hsplit]
  have hlut_pair : ctx ⊢ ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id +
      (BitVec.ofNat 64 (q % 100) <<< 1)) .discarded (Pure.twoDigitsAscii (q % 100)) := by
    rw [shl1_ofNat64 (by omega)]; exact Entails.trans hlut (lut_extract_pair (by omega))
  apply Reaches.with_ctx_ptsTo_discarded hlut_pair; sym_steps 8; rw [hx1, hx2, hx9, hx10]
  have hand_mod : BitVec.ofNat 64 (q % 100) &&& 65535#64 = BitVec.ofNat 64 (q % 100) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (q % 100) &&& (2 ^ 16 - 1) = q % 100; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    truncate32_ofNat64, ubfx_2_14_w32, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
    show BitVec.truncate 32 5243#64 = 5243#32 from rfl, show BitVec.truncate 32 100#64 = 100#32 from rfl,
    lsr17_w32, div100_chain_w32 (by omega : q < 10000), mod100_msub_w32, bv64_sub_nat hpos_lo (by omega),
    zeroExtend64_ofNat32 (by omega : q / 100 < 2 ^ 32), zeroExtend64_ofNat32 (by omega : q % 100 < 2 ^ 32), hand_mod]
  sym_steps 3; norm_regs
  have hv_ne : v ≠ 0#64 := by intro hv0; subst hv0; have h0 : (formatDecimalNat (0#64).toNat).length = 1 := rfl; omega
  have hmerge : (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full
      (leBytes16 (word16OfBytesLE (AtomSep.Pure.readSlice (Pure.twoDigitsAscii (q % 100)) 0 2) 0)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (q % 100) ++ suffixBs) := by
    rw [leBytes16_word16_twoDigits (by omega)]
    have hm := ptsTo_merge_suffix bufPtr (off := pos - 2) (Pure.twoDigitsAscii (q % 100)) suffixBs (by simp; omega)
    rwa [show (pos - 2) + (Pure.twoDigitsAscii (q % 100)).length = pos by simp; omega] at hm
  have hcases_next :
      (v = 0#64 ∧ q / 100 = 0 ∧ pos - 2 = 20 ∧ Pure.twoDigitsAscii (q % 100) ++ suffixBs = []) ∨
      (v ≠ 0#64 ∧ q / 100 = 0 ∧ Pure.twoDigitsAscii (q % 100) ++ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#64 ∧ 1 ≤ q / 100 ∧
        Pure.digitAscii (q / 100) :: (Pure.twoDigitsAscii (q % 100) ++ suffixBs) = formatDecimalNat v.toNat) := by
    by_cases hq100 : q < 100
    · right; left; refine ⟨hv_ne, Nat.div_eq_of_lt hq100, ?_⟩
      rwa [Nat.mod_eq_of_lt hq100, ← Pure.formatDecimalNat_10_to_99 hq_lo hq100]
    · right; right; refine ⟨hv_ne, by omega, ?_⟩
      rwa [← List.cons_append, ← Pure.formatDecimalNat_100_to_999 (by omega) hq_hi]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (fmt_inner_at_128 v bufPtr (q / 100) (pos - 2) (Pure.twoDigitsAscii (q % 100) ++ suffixBs) rb _
      hsp hsp_bound (by omega) (by simp; omega) hcases_next hx0 rfl rfl rfl rfl
      ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq,
       hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.simd_eq⟩ hcode hlut)
  dsimp only [FmtInnerFrame]; rw [← hmerge]; sep_frame

/-! ## Four-Digit Loop `+0x48` (`26a404 .. 26a4a8`) & Entrypoint -/

set_option maxHeartbeats 400000 in
private theorem fmt_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v bufPtr : BitVec 64) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (n : Nat) (hn_lo : 1000 ≤ n) (hn_hi : n < 2 ^ 64) (pos : Nat) (suffixBs : List (BitVec 8))
    (hpos_len : pos + suffixBs.length = 20) (hfmt : formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat)
    (rb_mid : MachineRegs) (hx0 : rb_mid.x0 = v) (hx1 : rb_mid.x1 = bufPtr) (hx2 : rb_mid.x2 = 20#64)
    (hx9 : rb_mid.x9 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx11 : rb_mid.x11 = BitVec.ofNat 64 pos - 20#64) (hx12 : rb_mid.x12 = (bufPtr + BitVec.ofNat 64 (pos - 4)) - 18#64)
    (hx13 : rb_mid.x13 = 0x346dc5d63886594b#64) (hx14 : rb_mid.x14 = 10000#64)
    (hx15 : rb_mid.x15 = 5243#64) (hx16 : rb_mid.x16 = 100#64)
    (hx17 : rb_mid.x17 = 0x0098967f#64) (hx18 : rb_mid.x18 = BitVec.ofNat 64 n) (hsaved : FmtInnerSaved rb rb_mid) :
    Reaches onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id + 0x48#64)
      (ctx ∗ regsOwn rb_mid ∗ FmtInnerFrame rb bufPtr pos suffixBs) (FmtInnerPost rb v bufPtr) := by
  induction n using Nat.strongRecOn generalizing pos suffixBs rb_mid with
  | ind n ih =>
    have hn_len : 4 ≤ (formatDecimalNat n).length := by rw [Pure.formatDecimalNat_ge_1000 hn_lo, List.length_append]; simp
    have hu64 := (Pure.formatDecimalNat_u64_length v.isLt).2
    have htot : (formatDecimalNat n).length + suffixBs.length = (formatDecimalNat v.toNat).length := by
      rw [← hfmt, List.length_append]
    have hpos_lo : 4 ≤ pos := by omega
    have hpos_hi : pos ≤ 20 := by omega
    dsimp only [FmtInnerFrame]; rw [ptsToUninit_split_four bufPtr hpos_lo hpos_hi]
    generalize hslot : bufPtr + BitVec.ofNat 64 (pos - 4) = slot at hx12 ⊢
    apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_even (k := (n % 10000) / 100) (by omega)))
    apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_odd (k := (n % 10000) / 100) (by omega)))
    apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_even (k := (n % 10000) % 100) (by omega)))
    apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_odd (k := (n % 10000) % 100) (by omega)))
    sym_steps 3
    rw [hx0, hx1, hx2, hx9, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, bv64_add20_sub20, bv64_sub_nat hpos_lo (by omega)]
    sym_branch hbhs0
    · exfalso; have hle := BitVec.le_def.mp (of_decide_eq_true hbhs0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle; simp at hle; omega
    · sym_steps 10
      simp only [umulh_lsr11_div10000 hn_hi, bv64_sub18_add20, bv64_sub_nat (by omega : 3 ≤ pos) (by omega),
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte, truncate32_ofNat64,
        show BitVec.truncate 32 10000#64 = 10000#32 from rfl, mod10000_msub_w32, ubfx_2_14_w32,
        show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
        show BitVec.truncate 32 5243#64 = 5243#32 from rfl, lsr17_w32, div100_chain_w32 (by omega : n % 10000 < 10000)]
      simp only [zeroExtend64_ofNat32 (by omega : n % 10000 < 2 ^ 32),
        zeroExtend64_ofNat32 (by omega : (n % 10000) / 100 < 2 ^ 32), uxtw1_ofNat64 (by omega : (n % 10000) / 100 < 100)]
      sym_steps 2; sym_branch hbhs1
      · exfalso; have hle := BitVec.le_def.mp (of_decide_eq_true hbhs1)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle; simp at hle; omega
      · sym_steps 5; simp only [bv64_add20_sub20, bv64_sub_nat (by omega : 2 ≤ pos) (by omega)]; sym_branch hbhs2
        · exfalso; have hle := BitVec.le_def.mp (of_decide_eq_true hbhs2)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle; simp at hle; omega
        · sym_steps 4
          simp only [truncate32_ofNat64, show BitVec.truncate 32 100#64 = 100#32 from rfl, mod100_msub_w32,
            zeroExtend64_ofNat32 (by omega : (n % 10000) % 100 < 2 ^ 32),
            bv64_sub_nat (by omega : 1 ≤ pos) (by omega), uxth1_ofNat64 (by omega : (n % 10000) % 100 < 100)]
          sym_steps 2; sym_branch hbhs3
          · exfalso; have hle := BitVec.le_def.mp (of_decide_eq_true hbhs3)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle; simp at hle; omega
          · sym_steps 6; rw [bv64_sub18_add20, bv64_sub20_sub4 hpos_lo hpos_hi]; sym_steps 1
            norm_regs; subst hslot; simp only [truncate8_zeroExtend64]
            have hmerge4 :
                (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full [Pure.digitAscii (((n % 10000) / 100) / 10)] ∗
                  ptsTo ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 1#64) .full [Pure.digitAscii (((n % 10000) / 100) % 10)] ∗
                  ptsTo ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 2#64) .full [Pure.digitAscii (((n % 10000) % 100) / 10)] ∗
                  ptsTo ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 3#64) .full [Pure.digitAscii (((n % 10000) % 100) % 10)] ∗
                  ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
                ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) :=
              ptsTo_merge_four bufPtr _ _ _ _ suffixBs hpos_lo (by omega)
            sym_branch hbhi
            · have hgt := BitVec.lt_def.mp (of_decide_eq_true hbhi)
              change 9999999 < (BitVec.ofNat 64 n).toNat at hgt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi] at hgt
              have hq_lo : 1000 ≤ n / 10000 := by omega
              have hfmt_next : formatDecimalNat (n / 10000) ++ (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) =
                  formatDecimalNat v.toNat := by
                have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
                simp only [show n / 10000 ≠ 0 by omega, ↓reduceIte] at hfn; rw [← List.append_assoc, ← hfn, hfmt]
              have hq_len4 : 4 ≤ (formatDecimalNat (n / 10000)).length := by
                rw [Pure.formatDecimalNat_ge_1000 hq_lo, List.length_append]; simp
              have htot_next : (formatDecimalNat (n / 10000)).length +
                  (Pure.fourDigitsAscii (n % 10000) ++ suffixBs).length = (formatDecimalNat v.toNat).length := by
                simp only [← hfmt_next, List.length_append]
              have hpos8 : 8 ≤ pos := by simp at htot_next; omega
              refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                (ih (n / 10000) (by omega) hq_lo (by omega) (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs)
                  (by simp; omega) hfmt_next _ rfl rfl rfl rfl rfl (bv64_slot_sub4 bufPtr hpos8 hpos_hi)
                  rfl rfl rfl rfl rfl rfl
                  ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq,
                   hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.simd_eq⟩)
              dsimp only [FmtInnerFrame]; rw [← hmerge4]; sep_frame
            · have hn_le : n ≤ 9999999 := Nat.le_of_not_lt fun hgt =>
                of_decide_eq_false hbhi (BitVec.lt_def.mpr (by
                  change 9999999 < (BitVec.ofNat 64 n).toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi]; exact hgt))
              have hq_hi : n / 10000 < 1000 := by omega
              sym_steps 2; rw [bv64_add20_sub20]
              have hv_ne : v ≠ 0#64 := by intro hv0; subst hv0; have h0 : (formatDecimalNat (0#64).toNat).length = 1 := rfl; omega
              sym_branch hbhs10
              · have hq_lo10 := BitVec.le_def.mp (of_decide_eq_true hbhs10)
                change 10 ≤ (BitVec.ofNat 64 (n / 10000)).toNat at hq_lo10
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq_lo10
                have hfmt_fc : formatDecimalNat (n / 10000) ++ (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) =
                    formatDecimalNat v.toNat := by
                  have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
                  simp only [show n / 10000 ≠ 0 by omega, ↓reduceIte] at hfn; rw [← List.append_assoc, ← hfn, hfmt]
                refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                  (fmt_inner_at_fc v bufPtr (n / 10000) (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) rb _
                    hsp hsp_bound hq_lo10 hq_hi (by simp; omega) hfmt_fc rfl rfl rfl rfl rfl
                    ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq,
                     hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.simd_eq⟩ hcode hlut)
                dsimp only [FmtInnerFrame]; rw [← hmerge4]; sep_frame
              · have hlt10 : n / 10000 < 10 := Nat.lt_of_not_le fun hge =>
                  of_decide_eq_false hbhs10 (BitVec.le_def.mpr (by
                    change 10 ≤ (BitVec.ofNat 64 (n / 10000)).toNat
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hge))
                sym_steps 1
                have hcases128 :
                    (v = 0#64 ∧ n / 10000 = 0 ∧ pos - 4 = 20 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = []) ∨
                    (v ≠ 0#64 ∧ n / 10000 = 0 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = formatDecimalNat v.toNat) ∨
                    (v ≠ 0#64 ∧ 1 ≤ n / 10000 ∧
                      Pure.digitAscii (n / 10000) :: (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) =
                        formatDecimalNat v.toNat) := by
                  by_cases hq0 : n / 10000 = 0
                  · right; left; refine ⟨hv_ne, hq0, ?_⟩
                    have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
                    simp only [hq0, ↓reduceIte, List.nil_append] at hfn; rw [← hfn, hfmt]
                  · right; right; refine ⟨hv_ne, by omega, ?_⟩
                    have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
                    simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 hlt10] at hfn
                    rw [← List.singleton_append, ← List.append_assoc, ← hfn, hfmt]
                refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                  (fmt_inner_at_128 v bufPtr (n / 10000) (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) rb _
                    hsp hsp_bound hlt10 (by simp; omega) hcases128 rfl rfl rfl rfl rfl
                    ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq,
                     hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.simd_eq⟩ hcode hlut)
                dsimp only [FmtInnerFrame]; rw [← hmerge4]; sep_frame

set_option maxHeartbeats 400000 in
/-- Atom-level verification of `<u64 as core::fmt::num::imp::DisplayInt>::_fmt_inner`. -/
theorem fmt_inner_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v bufPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      ctx (fmtInnerU64Spec v bufPtr) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtInnerU64Spec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = 20#64 ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗ ptsToUninit bufPtr 20))
  · sep_perm
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, _hbuf_bnd⟩
  have hv_ofNat : v = BitVec.ofNat 64 v.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])
  sym_stack_alloc 16; sym_steps; rw [hx0, hx1, hx2]; sym_branch hblo1000
  · have hv1000 : v.toNat < 1000 := BitVec.lt_def.mp (of_decide_eq_true hblo1000)
    sym_steps; sym_branch hblo10
    · have hv10 : v.toNat < 10 := BitVec.lt_def.mp (of_decide_eq_true hblo10)
      have hcases :
          (v = 0#64 ∧ v.toNat = 0 ∧ 20 = 20 ∧ ([] : List (BitVec 8)) = []) ∨
          (v ≠ 0#64 ∧ v.toNat = 0 ∧ ([] : List (BitVec 8)) = formatDecimalNat v.toNat) ∨
          (v ≠ 0#64 ∧ 1 ≤ v.toNat ∧ Pure.digitAscii v.toNat :: [] = formatDecimalNat v.toNat) := by
        by_cases hv0 : v = 0#64
        · left; subst hv0; exact ⟨rfl, rfl, rfl, rfl⟩
        · right; right; refine ⟨hv0, ?_, (Pure.formatDecimalNat_lt_10 hv10).symm⟩
          exact Nat.pos_of_ne_zero fun hz => hv0 (BitVec.eq_of_toNat_eq hz)
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        (fmt_inner_at_128 v bufPtr v.toNat 20 [] rb _ hsp hsp_bound hv10 rfl hcases
          rfl rfl rfl rfl hv_ofNat ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcode hlut)
      dsimp only [FmtInnerFrame]; rw [ptsTo_nil]; sep_frame
    · have hv_ge10 : 10 ≤ v.toNat := Nat.le_of_not_lt fun hlt =>
        of_decide_eq_false hblo10 (BitVec.lt_def.mpr hlt)
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        (fmt_inner_at_fc v bufPtr v.toNat 20 [] rb _ hsp hsp_bound hv_ge10 hv1000 rfl (List.append_nil _)
          rfl rfl rfl rfl hv_ofNat ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcode hlut)
      dsimp only [FmtInnerFrame]; rw [ptsTo_nil]; sep_frame
  · have hv_ge1000 : 1000 ≤ v.toNat := Nat.le_of_not_lt fun hlt =>
      of_decide_eq_false hblo1000 (BitVec.lt_def.mpr hlt)
    sym_steps 12; norm_regs
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      (fmt_inner_loop v bufPtr rb hsp hsp_bound hcode hlut v.toNat hv_ge1000 v.isLt 20 [] rfl (List.append_nil _) _
        rfl rfl rfl rfl rfl (bv64_add16_sub18 bufPtr).symm rfl rfl rfl rfl rfl hv_ofNat
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    dsimp only [FmtInnerFrame]; rw [ptsTo_nil]; sep_frame

/-- Symbol-level `AbiCallOk` for `_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner`. -/
@[fn_spec "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner"]
theorem fmt_inner_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v bufPtr : BitVec 64)
    (hsym : pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner" =
      pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner")
      ctx (fmtInnerU64Spec v bufPtr) := by
  rw [hsym]; exact fmt_inner_atom_ok onExit pl ctx v bufPtr hcode hlut

end VerifiedLibraries.RustStd
