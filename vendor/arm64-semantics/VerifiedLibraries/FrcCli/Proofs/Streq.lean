/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Pure
import ProofLib.VDec.V2
import VerifiedLibraries.FrcCli.Generated.StreqDecomp

/-!
# `frc_streq` Proof (`VerifiedLibraries.FrcCli.Proofs.Streq`)

Verifies `frc_streqAtom` (`0x34` bytes, `stackNeed = 0`) comparing two NUL-terminated C strings
`ptsTo rb.x0 dq1 (s1 ++ [0#8])` and `ptsTo rb.x1 dq2 (s2 ++ [0#8])` (`0#8 ∉ s1`, `0#8 ∉ s2`),
returning `1#64` (`w0 = 1#32`) iff `s1 = s2` and `0#64` (`w0 = 0#32`) otherwise.
-/

public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM VDec.IR VDec.V2
open VerifiedLibraries.FrcCli.Generated.StreqDecomp

/-- AAPCS64 contract for `frc_streq(a, b)` (`stackNeed = 0`). -/
@[expose] def frcStreqSpec (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ s1.length + 1 ≤ 2 ^ 64 ∧ s2.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = if s1 = s2 then 1#64 else 0#64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])

#derive_abi_frames frcStreqSpec

private abbrev frcStreqCallSpec (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) : CallSpec :=
  .fn2 (stackNeed := 0)
    (pre := fun p1 p2 =>
      ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ s1.length + 1 ≤ 2 ^ 64 ∧ s2.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗
      ptsTo p2 dq2 (s2 ++ [0#8]))
    (post := fun p1 p2 r =>
      ⌜r = if s1 = s2 then 1#64 else 0#64⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗
      ptsTo p2 dq2 (s2 ++ [0#8]))

private theorem cstr_getElem_eq_zero_iff {s : List (BitVec 8)} {i : Nat}
    (hnn : 0#8 ∉ s) (hi : i ≤ s.length) :
    (s ++ [0#8])[i]'(by simp; omega) = 0#8 ↔ i = s.length := by
  by_cases hlt : i < s.length
  · rw [List.getElem_append_left hlt]
    constructor
    · intro h0
      exact False.elim (hnn (h0 ▸ List.getElem_mem hlt))
    · intro heq; omega
  · have heq : i = s.length := by omega
    subst heq
    simp

private theorem cstr_nul_eq_res {s1 s2 : List (BitVec 8)} {i : Nat}
    (hnn2 : 0#8 ∉ s2) (hi1 : i = s1.length) (hi2 : i ≤ s2.length)
    (htake : s1.take i = s2.take i) :
    (if (0#8 : BitVec 8) = (s2 ++ [0#8])[i]'(by simp; omega) then (1#64 : BitVec 64) else 0#64) =
    (if s1 = s2 then 1#64 else 0#64) := by
  by_cases hlen2 : i = s2.length
  · have h0 : (s2 ++ [0#8])[i]'(by simp; omega) = 0#8 :=
      (cstr_getElem_eq_zero_iff hnn2 hi2).mpr hlen2
    have heq : s1 = s2 := by
      have ht1 : s1.take i = s1 := List.take_of_length_le (by omega)
      have ht2 : s2.take i = s2 := List.take_of_length_le (by omega)
      rw [← ht1, ← ht2, htake]
    simp [h0, heq]
  · have hne0 : (s2 ++ [0#8])[i]'(by simp; omega) ≠ 0#8 :=
      mt (cstr_getElem_eq_zero_iff hnn2 hi2).mp hlen2
    have hsne : s1 ≠ s2 := by intro h; subst h; omega
    simp [Ne.symm hne0, hsne]

private theorem cond_ne_byte (b c : BitVec 8) :
    Arm64.ConditionHolds .NE
      (subPState ((b.zeroExtend 64).truncate 32) (c.zeroExtend 32)) = decide (b ≠ c) := by
  simp only [AtomSep.conditionHolds_NE_subPState]
  by_cases h : b = c <;> simp [h] <;> bv_omega

private theorem zext32_eq_zero_iff (b : BitVec 8) :
    b.zeroExtend 32 = 0#32 ↔ b = 0#8 := by
  constructor <;> (intro h; bv_omega)

private theorem zext32_64_byte (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  simp

private theorem ptsTo_focus_byte_ro_zero {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq [bs[0]] ∗ (ptsTo base dq [bs[0]] -∗ ptsTo base dq bs) := by
  have h0 : base + BitVec.ofNat 64 0 = base := by bv_omega
  simpa only [h0] using EnvsEntails.ptsTo_focus_byte_ro (base := base) (dq := dq) (bs := bs) hlt

/-- Block 4: compare `b` (`x8`) against `(s2 ++ [0#8])[i]` at `p2 + i` and return `1` iff equal. -/
private theorem streq_blk4
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {s1 s2 : List (BitVec 8)}
    (i : Nat) (b : BitVec 8) (hi : i ≤ s2.length)
    (hres : (if b = (s2 ++ [0#8])[i]'(by simp; omega) then (1#64 : BitVec 64) else 0#64) =
      (if s1 = s2 then 1#64 else 0#64))
    (hpost :
      (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])) ⊢
        post [.i64 (if s1 = s2 then 1#64 else 0#64)]) :
    (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])) ⊢
      VDec.V2.wpBlock onExit cfg frcStreqIR allocaBase post 4
        [.i64 (p2 + BitVec.ofNat 64 i), .i64 (b.zeroExtend 64)] tailPost := by
  iStart as [h1 h2]
  have hlt : i < (s2 ++ [0#8]).length := by simp; omega
  iDestruct (EnvsEntails.ptsTo_focus_byte_ro (base := p2) (dq := dq2) (bs := s2 ++ [0#8])
    (off := i) hlt) as [hByte hBack]
  wp_steps
  iApplyWand hBack hByte as h2
  wp_ret_raw
  rw [cond_ne_byte]
  have hret :
      (if decide (b ≠ (s2 ++ [0#8])[i]) then (0#32 : BitVec 32) else 0#32 + 1#32).zeroExtend 64 =
      (if b = (s2 ++ [0#8])[i] then 1#64 else 0#64) := by
    by_cases h : b = (s2 ++ [0#8])[i] <;> simp [h]
  rw [hret, hres]
  iApply (hpost)
  iFrame

/-- Loop at Block 2 (and Block 3): invariant at byte index `i` with `s1.take i = s2.take i`,
    `i < s1.length`, `i ≤ s2.length`, and `s1[i]` already loaded in `x8`. -/
private theorem streq_blk2
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {s1 s2 : List (BitVec 8)}
    (hnn1 : 0#8 ∉ s1) (hnn2 : 0#8 ∉ s2)
    (hpost :
      (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])) ⊢
        post [.i64 (if s1 = s2 then 1#64 else 0#64)]) :
    ∀ (rem i : Nat), rem = s1.length - i → (hi1 : i < s1.length) → i ≤ s2.length →
      s1.take i = s2.take i →
      (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])) ⊢
        VDec.V2.wpBlock onExit cfg frcStreqIR allocaBase post 2
          [.i64 (p2 + BitVec.ofNat 64 i),
           .i64 (((s1 ++ [0#8])[i]'(by simp; omega)).zeroExtend 64),
           .i64 (p1 + BitVec.ofNat 64 (i + 1))] tailPost
  | 0, i, hrem, hi1, _, _ => by omega
  | rem + 1, i, hrem, hi1, hi2, htake => by
    iStart as [h1 h2]
    have hlt1 : i < (s1 ++ [0#8]).length := by simp; omega
    have hlt2 : i < (s2 ++ [0#8]).length := by simp; omega
    have hb_ne : (s1 ++ [0#8])[i] ≠ 0#8 :=
      mt (cstr_getElem_eq_zero_iff hnn1 (by omega)).mp (by omega)
    iDestruct (EnvsEntails.ptsTo_focus_byte_ro (base := p2) (dq := dq2) (bs := s2 ++ [0#8])
      (off := i) hlt2) as [h2b h2back]
    wp_steps
    iApplyWand h2back h2b as h2
    wp_branch hne
    · -- Bytes differ: jump to Block 4 and return `0#64`.
      rw [cond_ne_byte, decide_eq_true_eq] at hne
      have hsne : s1 ≠ s2 := by intro h; subst h; exact hne rfl
      have hres :
          (if (s1 ++ [0#8])[i] = (s2 ++ [0#8])[i] then (1#64 : BitVec 64) else 0#64) =
          (if s1 = s2 then 1#64 else 0#64) := by
        simp [hne, hsne]
      iApply (streq_blk4 i (s1 ++ [0#8])[i] hi2 hres hpost)
      iFrame
    · -- Bytes match: advance to Block 3 and load `(s1 ++ [0#8])[i + 1]`.
      rw [cond_ne_byte, decide_eq_false_iff_not, Classical.not_not] at hne
      have hi2_lt : i < s2.length :=
        match Nat.lt_or_eq_of_le hi2 with
        | .inl h => h
        | .inr heq =>
          False.elim (hb_ne (hne.trans ((cstr_getElem_eq_zero_iff hnn2 hi2).mpr heq)))
      have htake' : s1.take (i + 1) = s2.take (i + 1) := by
        have hget : s1[i] = s2[i] := by
          simpa [List.getElem_append_left hi1, List.getElem_append_left hi2_lt] using hne
        rw [List.take_succ_eq_append_getElem hi1, List.take_succ_eq_append_getElem hi2_lt, htake, hget]
      have hlt1' : i + 1 < (s1 ++ [0#8]).length := by simp; omega
      iDestruct (EnvsEntails.ptsTo_focus_byte_ro (base := p1) (dq := dq1) (bs := s1 ++ [0#8])
        (off := i + 1) hlt1') as [h1b h1back]
      wp_steps
      iApplyWand h1back h1b as h1
      wp_branch hnz
      · -- Next byte of `s1` is non-zero: continue loop at `i + 1`.
        have hb'_ne : (s1 ++ [0#8])[i + 1] ≠ 0#8 :=
          mt (zext32_eq_zero_iff _).mpr (bne_iff_ne.mp hnz)
        have hi1' : i + 1 < s1.length := by
          have hne_len : i + 1 ≠ s1.length :=
            mt (cstr_getElem_eq_zero_iff hnn1 (by omega)).mpr hb'_ne
          omega
        rw [zext32_64_byte]
        iApply (streq_blk2 hnn1 hnn2 hpost rem (i + 1) (by omega) hi1' (by omega) htake')
        iFrame
      · -- Reached NUL of `s1` (`i + 1 = s1.length`): jump to Block 4 at `i + 1`.
        have hb'_eq : (s1 ++ [0#8])[i + 1] = 0#8 :=
          (zext32_eq_zero_iff _).mp (bne_eq_false_iff_eq.mp hnz)
        have hlen1 : i + 1 = s1.length := (cstr_getElem_eq_zero_iff hnn1 (by omega)).mp hb'_eq
        rw [zext32_64_byte, hb'_eq]
        iApply (streq_blk4 (i + 1) 0#8 (by omega)
          (cstr_nul_eq_res hnn2 hlen1 (by omega) htake') hpost)
        iFrame

/-- `frc_streqAtom` satisfies `frcStreqSpec` (`stackNeed = 0`). -/
theorem frc_streq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr frc_streqAtom.id)
      (CodeAtomLoaded frc_streqAtom pl) (frcStreqSpec dq1 dq2 s1 s2) := by
  change AbiCallOk onExit (pl.atomAddr frc_streqAtom.id)
    (CodeAtomLoaded frc_streqAtom pl) (frcStreqCallSpec dq1 dq2 s1 s2).toAbiSpec
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs
    frc_streqAtom frcStreqMachCFG frcStreqHints frcStreqIR
    (frcStreqCallSpec dq1 dq2 s1 s2)
    Entails.rfl frcStreq_decompiled ?_
    (hrel := frcStreq_relocs_eq)
    (hchkSpec := by dsimp only [frcStreqCallSpec, CallSpec.fn2]; decide)
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hnn1, hnn2, _, _⟩
  let postFn : List Val → SepProp := fun retVals =>
    (⌜CallSpec.a64 (retVals.map abiValOfVal) 0 = if s1 = s2 then 1#64 else 0#64⌝ ∗
      ptsTo a0 dq1 (s1 ++ [0#8]) ∗ ptsTo a1 dq2 (s2 ++ [0#8])) ∗ emp
  have hpost :
      (ptsTo a0 dq1 (s1 ++ [0#8]) ∗ ptsTo a1 dq2 (s2 ++ [0#8])) ⊢
        postFn [.i64 (if s1 = s2 then 1#64 else 0#64)] := by
    dsimp only [postFn, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, abiValOfVal, List.map]
    iStart as [h1 h2]
    iSplitR []
    · iSplitL []
      · iPureIntro; rfl
      · iFrame
    · iPureIntro
  have hlt1 : 0 < (s1 ++ [0#8]).length := by simp
  iDestruct (ptsTo_focus_byte_ro_zero (base := a0) (dq := dq1) (bs := s1 ++ [0#8]) hlt1)
    as [h1b h1back]
  wp_steps
  iApplyWand h1back h1b as h1
  wp_branch hz
  · -- `s1 = []`: jump to Block 4 at index 0.
    have hb0 : (s1 ++ [0#8])[0] = 0#8 :=
      (zext32_eq_zero_iff _).mp (beq_iff_eq.mp hz)
    have hlen1 : 0 = s1.length := (cstr_getElem_eq_zero_iff hnn1 (by omega)).mp hb0
    have hargs :
        [Val.i64 a1, Val.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (s1 ++ [0#8])[0]))] =
        [Val.i64 (a1 + BitVec.ofNat 64 0), Val.i64 ((0#8 : BitVec 8).zeroExtend 64)] := by
      simp [hb0]
    rw [hargs]
    iApply (streq_blk4 (post := postFn) 0 0#8 (Nat.zero_le _)
      (cstr_nul_eq_res hnn2 hlen1 (Nat.zero_le _) rfl) hpost)
    iFrame
  · -- `s1 ≠ []`: step Block 1 (`p1 + 1`) and enter loop at Block 2 with `i = 0`.
    have hb0_ne : (s1 ++ [0#8])[0] ≠ 0#8 :=
      mt (zext32_eq_zero_iff _).mpr (beq_eq_false_iff_ne.mp hz)
    have hi1 : 0 < s1.length := by
      have hne_len : 0 ≠ s1.length := mt (cstr_getElem_eq_zero_iff hnn1 (by omega)).mpr hb0_ne
      omega
    wp_steps
    wp_jump
    have hargs :
        [Val.i64 a1, Val.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (s1 ++ [0#8])[0])),
         Val.i64 (a0 + 1#64)] =
        [Val.i64 (a1 + BitVec.ofNat 64 0), Val.i64 (((s1 ++ [0#8])[0]).zeroExtend 64),
         Val.i64 (a0 + BitVec.ofNat 64 (0 + 1))] := by
      simp
    rw [hargs]
    iApply (streq_blk2 (post := postFn) hnn1 hnn2 hpost
      s1.length 0 (by omega) hi1 (Nat.zero_le _) rfl)
    iFrame

end VerifiedLibraries.FrcCli

end
