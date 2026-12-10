/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core

/-!
# IPM Memory Library Lemmas & Typeclass Instances (`ProofLib.IPM.Memory`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Keeps all byte-slice, uninitialized-memory, reclamation, and merging operations
  out of the core IPM tactic grammar by providing:
  1. Open typeclass instances:
     - `ElimModal (ptsToUninit addr len) ... Q` so standard modal elimination materializes uninit
       buffers without a bespoke `iMaterialize` tactic.
     - `CombineSepAs` for adjacent `ptsToUninit` and adjacent `ptsTo` slices so standard hypothesis
       combination merges contiguous ranges automatically without `iMergeUninit`.
  2. Implicit-first library lemmas (`ptsTo_slice`, `ptsTo_slice0`, `ptsTo_slice_ro`,
     `ptsTo_slice_ro_pers`, `ptsTo_byte`, `ptsToUninit_slice`, `ptsToUninit_slice0`,
     `ptsTo_reclaim`, `ptsTo_freeze`, `ptsTo_len_bound`, `ptsTo_va`) designed for
     premise-directed forward elaboration with automatic `Prop` side-condition discharge.
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open Arm64 Arm64.Process AtomSep

/-! ## 1. Open Modality & Combination Instances -/

/-- `ptsToUninit addr len` eliminates via `ElimModal` into an existential initialized byte buffer
    under any goal satisfying `ElimUninit` (`ExecAt`, `WpAt`, `VDec.V2.wp*`). -/
instance instElimModalPtsToUninit (addr : BitVec 64) (len : Nat) (Q : SepProp) [ElimUninit Q] :
    ElimModal (ptsToUninit addr len)
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) Q where
  elim_modal {R} h :=
    ElimUninit.elim_uninit addr len R fun bs hbs => by
      refine Entails.trans ?_ h
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro _ bs)
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
      exact sepConj_mono_left _ (AtomSep.pure_intro hbs)

/-- Unconditional contiguous merge of two adjacent `ptsToUninit` regions: the `m + n ≤ 2 ^ 64`
    bound follows automatically from virtual-address bounds (`ptsToUninit_va_bound`) or zero length. -/
theorem ptsToUninit_merge {addr : BitVec 64} {m n : Nat} :
    (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ⊢
      ptsToUninit addr (m + n) := by
  by_cases hm : m = 0
  · subst hm
    simp only [ptsToUninit_zero, emp_sepConj, BitVec.add_zero, Nat.zero_add]
    exact Entails.rfl
  · by_cases hn : n = 0
    · subst hn
      simp only [ptsToUninit_zero, sepConj_emp, Nat.add_zero]
      exact Entails.rfl
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      refine Entails.trans (sepConj_mono (assert_pure_left (ptsToUninit_va_bound hmPos))
        (assert_pure_left (ptsToUninit_va_bound hnPos))) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun h1 => ?_
      rw [sepConj_left_comm (ptsToUninit addr m) ⌜_⌝ _]
      refine pure_sepConj_elim_left fun h2 => ?_
      have hva : USER_VA_LIMIT < 2 ^ 64 := by decide
      have hadd : (addr + BitVec.ofNat 64 m).toNat = addr.toNat + m := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr.toNat + m < 2 ^ 64)]
      have hsum : m + n ≤ 2 ^ 64 := by omega
      exact Entails.of_eq (ptsToUninit_add (addr := addr) (m := m) (n := n) hsum).symm

/-- Contiguous merge of two `ptsToUninit` regions with an explicit address equality side condition. -/
theorem ptsToUninit_merge_at {addr1 addr2 : BitVec 64} {m n : Nat}
    (haddr : addr2 = addr1 + BitVec.ofNat 64 m) :
    (ptsToUninit addr1 m ∗ ptsToUninit addr2 n) ⊢ ptsToUninit addr1 (m + n) := by
  subst haddr
  exact ptsToUninit_merge

/-- Unconditional contiguous merge of two adjacent initialized `ptsTo` slices with the same `Dfrac`. -/
theorem ptsTo_merge {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} :
    (ptsTo addr dq bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2) ⊢
      ptsTo addr dq (bs1 ++ bs2) := by
  cases bs1 with
  | nil =>
    simp only [List.length_nil, ptsTo_nil, emp_sepConj, BitVec.add_zero, List.nil_append]
    exact Entails.rfl
  | cons b1 rest1 =>
    cases bs2 with
    | nil =>
      simp only [ptsTo_nil, sepConj_emp, List.append_nil]
      exact Entails.rfl
    | cons b2 rest2 =>
      refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound (by simp)))
        (assert_pure_left (ptsTo_va_bound (by simp)))) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun h1 => ?_
      rw [sepConj_left_comm (ptsTo addr dq (b1 :: rest1)) ⌜_⌝ _]
      refine pure_sepConj_elim_left fun h2 => ?_
      have hva : USER_VA_LIMIT < 2 ^ 64 := by decide
      have hadd : (addr + BitVec.ofNat 64 (b1 :: rest1).length).toNat =
          addr.toNat + (b1 :: rest1).length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : (b1 :: rest1).length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr.toNat + (b1 :: rest1).length < 2 ^ 64)]
      have hsum : (b1 :: rest1).length + (b2 :: rest2).length ≤ 2 ^ 64 := by omega
      exact Entails.of_eq (ptsTo_append (addr := addr) (dq := dq) hsum).symm

/-- Contiguous merge of two `ptsTo` slices with an explicit address equality side condition. -/
theorem ptsTo_merge_at {addr1 addr2 : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (haddr : addr2 = addr1 + BitVec.ofNat 64 bs1.length) :
    (ptsTo addr1 dq bs1 ∗ ptsTo addr2 dq bs2) ⊢ ptsTo addr1 dq (bs1 ++ bs2) := by
  subst haddr
  exact ptsTo_merge

instance instCombinePtsToUninit (addr : BitVec 64) (m n : Nat) :
    CombineSepAs (ptsToUninit addr m) (ptsToUninit (addr + BitVec.ofNat 64 m) n)
      (ptsToUninit addr (m + n)) where
  combine_sep_as := ptsToUninit_merge

instance instCombinePtsTo (addr : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    CombineSepAs (ptsTo addr dq bs1) (ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2)
      (ptsTo addr dq (bs1 ++ bs2)) where
  combine_sep_as := ptsTo_merge

/-! ## 2. Implicit-First Memory Slicing, Reclamation, & Pure Fact Lemmas -/

/-- Focus a mutable byte sub-slice `[off, off + len)` out of `ptsTo base .full bs`, returning
    the focused sub-slice and a closing magic wand restoring the updated full buffer. -/
theorem ptsTo_slice (off len : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      (∀ₛ bs', ⌜bs'.length = len⌝ -∗ ptsTo (base + BitVec.ofNat 64 off) .full bs' -∗
        ptsTo base .full (bs.take off ++ bs' ++ bs.drop (off + len))) :=
  EnvsEntails.ptsTo_focus_wand rfl hbound

/-- Offset-0 mutable prefix slice `[0, len)` out of `ptsTo base .full bs` (avoids `+ 0#64` noise). -/
theorem ptsTo_slice0 (len : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bs.take len) ∗
      (∀ₛ bs', ⌜bs'.length = len⌝ -∗ ptsTo base .full bs' -∗
        ptsTo base .full (bs' ++ bs.drop len)) :=
  EnvsEntails.ptsTo_focus_zero_wand hbound

/-- Focus a read-only / polymorphic-`Dfrac` sub-slice `[off, off + len)` with restoration wand. -/
theorem ptsTo_slice_ro (off len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) -∗ ptsTo base dq bs) :=
  EnvsEntails.ptsTo_focus_ro_wand hbound

/-- Offset-0 read-only / polymorphic-`Dfrac` prefix slice `[0, len)` with restoration wand. -/
theorem ptsTo_slice_ro0 (len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take len) ∗
      (ptsTo base dq (bs.take len) -∗ ptsTo base dq bs) :=
  EnvsEntails.ptsTo_focus_ro_zero_wand hbound

/-- Project a read-only sub-slice `[off, off + len)` without a restoration wand (ideal for
    non-consuming borrowing from persistent `.rodata` hypotheses). -/
theorem ptsTo_slice_ro_pers (off len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) :=
  EnvsEntails.ptsTo_focus_ro_pers hbound

/-- Offset-0 read-only sub-slice projection without a restoration wand. -/
theorem ptsTo_slice_ro0_pers (len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq (bs.take len) :=
  EnvsEntails.ptsTo_focus_ro_zero_pers hbound

/-- Focus a single mutable byte at `off` out of `ptsTo base .full bs`. -/
theorem ptsTo_byte (off : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hlt : off < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
      (∀ₛ b : BitVec 8, ptsTo (base + BitVec.ofNat 64 off) .full [b] -∗
        ptsTo base .full (bs.set off b)) :=
  EnvsEntails.ptsTo_focus_byte_rw hlt

/-- Focus a single read-only byte at `off` out of `ptsTo base dq bs`. -/
theorem ptsTo_byte_ro (off : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : off < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] -∗ ptsTo base dq bs) :=
  EnvsEntails.ptsTo_focus_byte_ro hlt

/-- Direct `Entails` form of `EnvsEntails.ptsTo_focus_byte_ro`: focus byte `idx` inside
    `ptsTo base dq bs` (`idx < bs.length`) with a restoration wand. -/
theorem ptsTo_focus_byte (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {idx : Nat} (hidx : idx < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] ∗
      (ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] -∗ ptsTo base dq bs) :=
  EnvsEntails.ptsTo_focus_byte_ro hidx

/-- Split a non-empty `ptsTo addr dq (b :: rest)` into its head byte and tail buffer. -/
theorem ptsTo_cons_eq (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) :=
  EnvsEntails.ptsTo_cons_eq addr dq b rest hlen

/-- Split an uninitialized buffer `ptsToUninit base total` at prefix length `len` into
    `ptsToUninit base len ∗ ptsToUninit (base + len) (total - len)`. -/
theorem ptsToUninit_slice0 (len : Nat) {base : BitVec 64} {total : Nat}
    (hbound : len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit base len ∗ ptsToUninit (base + BitVec.ofNat 64 len) (total - len) := by
  refine Entails.trans (assert_pure_left (ptsToUninit_length_le base total)) ?_
  refine pure_sepConj_elim_left fun h264 => ?_
  have hsum : len + (total - len) = total := by omega
  have hadd := ptsToUninit_add (addr := base) (m := len) (n := total - len) (by omega)
  rw [hsum] at hadd
  exact Entails.of_eq hadd

/-- Focus an interior uninitialized sub-slice `[off, off + len)` out of `ptsToUninit base total`
    with a closing restoration wand. -/
theorem ptsToUninit_slice (off len : Nat) {base : BitVec 64} {total : Nat}
    (hbound : off + len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit (base + BitVec.ofNat 64 off) len -∗ ptsToUninit base total) := by
  refine Entails.trans (assert_pure_left (ptsToUninit_length_le base total)) ?_
  refine pure_sepConj_elim_left fun h264 => ?_
  have h1 := ptsToUninit_add (addr := base) (m := off) (n := total - off) (by omega)
  have h2 := ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := len)
    (n := total - off - len) (by omega)
  have hsum1 : off + (total - off) = total := by omega
  have hsum2 : len + (total - off - len) = total - off := by omega
  rw [hsum1] at h1
  rw [hsum2] at h2
  rw [h1, h2]
  have hcomm :
      (ptsToUninit base off ∗
        (ptsToUninit (base + BitVec.ofNat 64 off) len ∗
          ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (total - off - len))) =
      (ptsToUninit (base + BitVec.ofNat 64 off) len ∗
        (ptsToUninit base off ∗
          ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (total - off - len))) := by
    rw [sepConj_left_comm]
  rw [hcomm]
  refine sepConj_mono_right _ ?_
  apply sepImp_intro
  rw [sepConj_comm, ← hcomm, ← h2, ← h1]
  exact Entails.rfl

/-- Reclaim exclusive initialized bytes back into uninitialized writable memory via `|==>`. -/
theorem ptsTo_reclaim {addr : BitVec 64} {bs : List (BitVec 8)} :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  ptsTo_uninit_of_full addr bs

/-- Reclaim exclusive initialized bytes back into `ptsToUninit addr bs.length` via `|==>`
    (explicit-argument naming alias for `ptsTo_reclaim` matching `ptsToU*_to_uninit`). -/
theorem ptsTo_to_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  ptsTo_reclaim

/-- Reclaim exclusive initialized bytes of known length `n` into `ptsToUninit addr n` via `|==>`. -/
theorem ptsTo_reclaim_len (n : Nat) {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen
  exact ptsTo_uninit_of_full addr bs

/-- Reclaim an exclusive `ptsToU128 addr .full v` cell back into `ptsToUninit addr 16` via `|==>`. -/
theorem ptsToU128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 :=
  ptsTo_reclaim_len 16 (length_leBytes128 v)

/-- Reclaim an exclusive `ptsToU64 addr .full v` cell back into `ptsToUninit addr 8` via `|==>`. -/
theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  ptsTo_reclaim_len 8 (length_leBytes64 v)

/-- Reclaim an exclusive `ptsToU32 addr .full v` cell back into `ptsToUninit addr 4` via `|==>`. -/
theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 :=
  ptsTo_reclaim_len 4 (length_leBytes32 v)

/-- Reclaim an exclusive `ptsToU16 addr .full v` cell back into `ptsToUninit addr 2` via `|==>`. -/
theorem ptsToU16_to_uninit (addr : BitVec 64) (v : BitVec 16) :
    ptsToU16 addr .full v ⊢ |==> ptsToUninit addr 2 :=
  ptsTo_reclaim_len 2 (length_leBytes16 v)

/-- Reclaim an exclusive `ptsToU8 addr .full b` cell back into `ptsToUninit addr 1` via `|==>`. -/
theorem ptsToU8_to_uninit (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 :=
  ptsTo_uninit_of_full addr [b]

/-- Freeze initialized bytes permanently into a persistent discarded read-only share via `|==>`. -/
theorem ptsTo_freeze {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ |==> ptsTo addr .discarded bs :=
  ptsTo_persist addr dq bs

/-- Implicit-first 64-bit length bound extraction (`bs.length ≤ 2 ^ 64`). -/
theorem ptsTo_len_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ ⌜bs.length ≤ 2 ^ 64⌝ :=
  ptsTo_length_le addr dq bs

/-- Implicit-first non-empty user virtual-address bound extraction. -/
theorem ptsTo_va {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ :=
  ptsTo_va_bound hne

end AtomSep.IPM
