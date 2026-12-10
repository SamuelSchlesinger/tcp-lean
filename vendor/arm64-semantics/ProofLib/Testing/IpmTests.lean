/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.IPM

/-!
# Deterministic Iris Proof Mode Regression & Scaling Tests (`ProofLib.Testing.IpmTests`)

Covers:
1. Intro/destruct patterns (`%x`, `#h`, `h`, `[h1 h2]`, `⟨%x, %h, h2⟩`, `(h1 | h2)`, `>h`, `_`).
2. Connectives (`iExists`, `iSplit`, `iSplitL`, `iSplitR`, `iLeft`, `iRight`, `iPureIntro`, `iExact`, `iAssumption`).
3. Modalities (`iMod`, `iModIntro`, `iMaterialize` on `|==>`, `ExecAt`, `WpAt`).
4. Byte-slice focusing (`iFocus` + closing wand `iApply`) and `SpatialPlanner` sub-slice framing (`iFrame!`).
5. `O(n log n)` 60-atom deterministic framing scaling under tight heartbeats.
6. Negative `#guard_msgs` tests verifying clean error messages.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmTests

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-- 1. Existentials, pure facts, persistent atoms, and deterministic `iFrame!`. -/
theorem test_exists_pure_pers_frame (P Q R : SepProp) [SepPersistent R] :
    ((∃ₛ n : Nat, ⌜n = 42⌝ ∗ P ∗ R) ∗ Q) ⊢
      (R ∗ ∃ₛ m : Nat, ⌜m + 1 = 43⌝ ∗ Q ∗ P ∗ R) := by
  iIntros [⟨%n, %hn, hp, #hr⟩ hq]
  iFrame
  iExists n
  iFrame!

/-- 2. Disjunction elimination & introduction. -/
theorem test_disj (P Q R : SepProp) :
    ((P ∨ₛ Q) ∗ R) ⊢ ((R ∗ Q) ∨ₛ (R ∗ P)) := by
  iIntros [(hp | hq) hr]
  · iRight; iFrame
  · iLeft; iFrame

/-- 3. Wand introduction, specialization, and application. -/
theorem test_wand_forall (P : Nat → SepProp) (Q : SepProp) :
    ((∀ₛ n : Nat, P n -∗ Q) ∗ P 7) ⊢ Q := by
  iIntros [hw hp]
  iSpecialize hw with 7
  iApply hw
  iExact hp

/-- 4. Persistent hypothesis duplication across `iSplitL` / `iSplitR`. -/
theorem test_pers_split (C P Q : SepProp) [SepPersistent C] :
    (C ∗ P ∗ Q) ⊢ ((C ∗ P) ∗ (C ∗ Q)) := by
  iIntros [#hc hp hq]
  iSplitL [hp]
  · iFrame
  · iFrame

/-- 5. Basic update modality (`|==>`) elimination via `iMod` on both `|==>` and `WpAt` goals. -/
theorem test_bupd_and_wpat (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P Q : SepProp) (post : BitVec 64 → SepProp)
    (hstep : (P ∗ Q) ⊢ WpAt onExit pc post) :
    ((|==> P) ∗ Q) ⊢ WpAt onExit pc post := by
  iIntros [>hp hq]
  iApply (hstep)
  iFrame

/-- 6. External view-shift lemma (`iMod (ptsTo_persist ...)`) inside `|==>`. -/
theorem test_imod_external (addr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp) :
    (ptsTo addr .full bs ∗ R) ⊢ |==> (ptsTo addr .discarded bs ∗ R) := by
  iIntros [hbuf hr]
  iMod (ptsTo_persist addr .full bs) as #hro
  iModIntro
  iFrame

/-- 7. `iMaterialize` on `WpAt` (`Reaches`). -/
theorem test_materialize_reaches (onExit : ProcessOutcome → Prop) (pc addr : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = 8 → (ptsTo addr .full bs ∗ P) ⊢ WpAt onExit pc post) :
    Reaches onExit pc (ptsToUninit addr 8 ∗ P) post := by
  iIntros [hu hp]
  iMaterialize hu as ⟨%bs, %hlen, hbuf⟩
  iApply (h bs hlen)
  iFrame

/-- 8. Byte-slice `iFocus` + closing wand restoration (no manual `ptsTo_append` arithmetic!). -/
theorem test_ifocus_zipper (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 8 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo (base + 2#64) .full ((bs.drop 2).take 4) ⊢ ptsTo (base + 2#64) .full bsNew) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bs.take 2 ++ bsNew ++ bs.drop 6) := by
  iIntros hbuf
  iFocus hbuf at 2, 4 as [hsub hback]
  iDestruct (hupd) as hsub'
  iSpecialize hback with bsNew
  iApply hback
  iSplit
  · exact hlenNew
  · iExact hsub'

/-- 9. `iFrame!` with `SpatialPlanner` sub-slice carving. -/
theorem test_iframe_bang_subslice (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    ptsTo base .full bs ⊢
      ptsTo (base + 4#64) .full ((bs.drop 4).take 8) ∗
      ptsTo base .full (bs.take 4) ∗
      ptsTo (base + 12#64) .full (bs.drop 12) := by
  iIntros hbuf
  iFrame!

/-- 10. 60-atom deterministic `O(n log n)` framing scaling test under tight heartbeats! -/
private def atomChain (f : Nat → SepProp) : Nat → SepProp
  | 0 => emp
  | n + 1 => f n ∗ atomChain f n

private def atomChainRev (f : Nat → SepProp) : Nat → SepProp
  | 0 => emp
  | n + 1 => atomChainRev f n ∗ f n

set_option maxHeartbeats 200000 in
theorem test_60_atom_scaling (f : Nat → SepProp) :
    atomChain f 60 ⊢ atomChainRev f 60 := by
  dsimp only [atomChain, atomChainRev]
  iStart
  iFrame

-- 11. Negative `#guard_msgs` test: missing spatial hypothesis gives a clear error.
/-- error: iExact: hypothesis `missing` not found -/
#guard_msgs in
theorem test_neg_missing_hyp (P : SepProp) : P ⊢ P := by
  iIntros hp
  iExact missing

-- 12. Negative `#guard_msgs` test: non-persistent hypothesis cannot be introduced into `#`.
/--
error: IPM: hypothesis `H` of type `P` is not `□ _` and has no `SepPersistent` instance
-/
#guard_msgs in
theorem test_neg_non_pers (P : SepProp) : P ⊢ P := by
  iIntros #hp

/-- 13. Offset-0 `iFocus`, `iFocusRo`, `iApplyWand`, `iPure`, `iExact #h`, and `iUnfold` re-splitting. -/
private def bundledPers (P Q : SepProp) : SepProp := □ P ∗ □ Q

theorem test_ifocus_zero_and_iapplywand (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  iIntros hbuf
  iFocus hbuf at 0, 4 as [hpre hback]
  iDestruct (hupd) as hpre'
  iSpecialize hback with bsNew
  iApply hback
  iSplit
  · exact hlenNew
  · iExact hpre'

theorem test_ifocusro_and_wand (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : 6 ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq bs := by
  iIntros hbuf
  iFocusRo hbuf at 2, 4 as [hsub hback]
  iApplyWand hback hsub as hbuf'
  iExact hbuf'

theorem test_ipure_nonconsuming (base : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo base .full bs ⊢ (⌜bs.length ≤ 2 ^ 64⌝ ∗ ptsTo base .full bs) := by
  iIntros hbuf
  iPure hbuf with (ptsTo_length_le base .full bs) as %hlen
  iSplitL []
  · iPureIntro; exact hlen
  · iExact hbuf

theorem test_iunfold_resplits_pers (P Q : SepProp) :
    □ bundledPers P Q ⊢ (Q ∗ P) := by
  iIntros #h
  iUnfold [bundledPers]
  iFrame

theorem test_iexact_pers_hash (P : SepProp) :
    □ P ⊢ P := by
  iIntros #hp
  iExact #hp

/-- 14. Wave 3.1 IPM polish: `iStart as pat`, `iSpecialize h with %hp`, persistent `iFocusRo #`,
    multi-atom `iMod (lem) with [h1 h2]`, and deferred `iPure` elaboration. -/
theorem test_istart_as_pat (P Q : SepProp) :
    (P ∗ Q) ⊢ (Q ∗ P) := by
  iStart as [hp hq]
  iFrame

theorem test_ispecialize_pure_wand (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  iStart as hbuf
  iFocus hbuf at 0, 4 as [hpre hback]
  iDestruct (hupd) as hpre'
  iSpecialize hback with bsNew
  iSpecialize hback with %hlenNew
  iApplyWand hback hpre' as hbuf'
  iExact hbuf'

theorem test_ifocusro_pers (base : BitVec 64) (bs : List (BitVec 8)) (hlen : 6 ≤ bs.length) :
    □ ptsTo base .discarded bs ⊢
      (ptsTo (base + 2#64) .discarded ((bs.drop 2).take 4) ∗
       ptsTo base .discarded (bs.take 2)) := by
  iStart as #hro
  iFocusRo #hro at 2, 4 as #hsub1
  iFocusRo #hro at 0, 2 as #hsub0
  iFrame

theorem test_imod_multi_atom (P1 P2 Q R : SepProp) (hvs : (P1 ∗ P2) ⊢ |==> Q) :
    (R ∗ P1 ∗ P2) ⊢ |==> (Q ∗ R) := by
  iStart as [hr hp1 hp2]
  iMod (hvs) with [hp1 hp2] as hq
  iModIntro
  iFrame

theorem test_ipure_deferred_elab (base : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo base .full bs ⊢ (⌜bs.length ≤ 2 ^ 64⌝ ∗ ptsTo base .full bs) := by
  iStart as hbuf
  iPure hbuf with (ptsTo_length_le _ _ _) as %hlen
  iSplitL []
  · iPureIntro; exact hlen
  · iExact hbuf

/-- error: iSpecialize %: `hp` is not `⌜φ⌝ -∗ R`, got `P` -/
#guard_msgs in
example (P : SepProp) (h : True) : P ⊢ P := by
  iStart as hp
  iSpecialize hp with %h

/-- 15. Wave 3.2 IPM polish: `ptsTo_focus_byte_ro_zero`, `ptsTo_cons_eq`, and `iApply (lem ... ?_)`. -/
theorem test_ptsTo_byte_ro_zero_and_cons (base : BitVec 64) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo base .discarded (b :: rest) ⊢
      (ptsTo base .discarded [b] ∗ ptsTo (base + 1#64) .discarded rest) := by
  iStart as hbuf
  iDestruct (EnvsEntails.ptsTo_cons_eq base .discarded b rest hlen) as [hb hrest]
  iFrame

theorem test_iapply_with_hole (P Q : SepProp) (h : ∀ (_ : True), P ⊢ Q) :
    P ⊢ Q := by
  iStart as hp
  iApply (h ?_)
  · iExact hp
  · trivial

/-- Regression: `iCombine` must emit concrete `AtomSep.sepConj` (`∗`) rather than an unreduced
    `IpmLogic.sepConj` projection, so downstream `iDestruct` and `iExact` match directly. -/
theorem test_icombine_idestruct_iexact (P1 P2 Q : SepProp) (hlem : (P1 ∗ P2) ⊢ Q) :
    (P1 ∗ P2) ⊢ Q := by
  iStart as [h1 h2]
  iCombine h1 h2 as h12
  iDestruct (hlem) as hq
  iExact hq

theorem test_icombine_iexact_direct (P1 P2 : SepProp) :
    (P1 ∗ P2) ⊢ (P1 ∗ P2) := by
  iStart as [h1 h2]
  iCombine h1 h2 as h12
  iExact h12

/-- Regression: `iStop` must emit concrete `AtomSep.Entails` / `AtomSep.sepConj` / `AtomSep.emp` so
    plain Lean rewrites like `rw [pers_emp, emp_sepConj]` match directly without unfolding `IpmLogic.*`. -/
theorem test_istop_rw_emp_sepConj (P : SepProp) :
    P ⊢ P := by
  iStart as hp
  iStop
  rw [AtomSep.pers_emp, AtomSep.emp_sepConj]
  exact AtomSep.Entails.rfl

/-! ## 16. IPM Ergonomic Upgrades & Compression Tactics -/

/-- 16a. `iFrame` / `iFrame!` right-leaf persistent matching (plain & boxed). -/
theorem test_iframe_right_leaf_pers (P Q R : SepProp) [SepPersistent R] :
    (R ∗ P ∗ Q) ⊢ ((P ∗ R) ∗ (Q ∗ □ R)) := by
  iIntros [#hr hp hq]
  iSplitL [hp]
  · iFrame
  · iFrame

theorem test_iframe_right_leaf_pers_residual (P Q R : SepProp) (h : P ⊢ Q) :
    (□ R ∗ P) ⊢ (Q ∗ R) := by
  iIntros [#hr hp]
  iFrame
  iApply (h)
  iExact hp

/-- 16b. `trySolvePureGoal` auto-discharges `List.length` arithmetic for `iFocus` / `iFocusRo`. -/
theorem test_ifocus_list_length_auto (base : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 4) (h2 : bs2.length = 4) :
    ptsTo base .full (bs1 ++ bs2) ⊢ ptsTo base .full (bs1 ++ bs2) := by
  iIntros hbuf
  iFocusRo hbuf at 2, 6 as [hsub hback]
  iApplyWand hback hsub as hbuf'
  iExact hbuf'

theorem test_ifocus_replicate_length_auto (base : BitVec 64) :
    ptsTo base .full (List.replicate 16 0#8) ⊢ ptsTo base .full (List.replicate 16 0#8) := by
  iIntros hbuf
  iFocusRo hbuf at 4, 8 as [hsub hback]
  iApplyWand hback hsub as hbuf'
  iExact hbuf'

/-- 16c. `iSpecialize` with spatial/persistent wand args, multi-arg chains, and unparenthesized apps. -/
theorem test_ispecialize_multi_arg_zipper (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  iStart as hbuf
  iFocus hbuf at 0, 4 as [hpre hback]
  iDestruct (hupd) as hpre'
  iSpecialize hback with bsNew %hlenNew hpre'
  iExact hback

theorem test_ispecialize_pers_multi_arg (P : Nat → SepProp) (R Q : SepProp) [SepPersistent R]
    (h5 : 5 < 10) :
    (□ (∀ₛ n : Nat, ⌜n < 10⌝ -∗ R -∗ P n -∗ Q) ∗ R ∗ P 5) ⊢ Q := by
  iIntros [#hw #hr hp]
  iSpecialize hw with 5 %h5 #hr hp
  iAssumption

theorem test_ispecialize_unparenthesized_app (P : BitVec 8 → SepProp) (d : Nat) :
    (∀ₛ b : BitVec 8, P b) ⊢ P (((BitVec.ofNat 64 d).truncate 32 ||| 0x30#32).truncate 8) := by
  iIntros hw
  iSpecialize hw with ((BitVec.ofNat 64 d).truncate 32 ||| 0x30#32).truncate 8
  iExact hw

/-- error: iSpecialize: wand argument hypothesis `missing` not found in spatial or persistent context -/
#guard_msgs in
example (P Q : SepProp) : (P -∗ Q) ⊢ Q := by
  iIntros hw
  iSpecialize hw with missing

/-- 16d. `iApplyWand` on persistent wands (reusable with both spatial and persistent args). -/
theorem test_iapplywand_persistent (P Q R : SepProp) :
    (□ (P -∗ Q) ∗ □ (R -∗ P) ∗ □ R ∗ P) ⊢ (Q ∗ Q) := by
  iIntros [#hw1 #hw2 #hr hp]
  iApplyWand #hw2 #hr as #hp2
  iApplyWand #hw1 hp as hq1
  iApplyWand hw1 hp2 as hq2
  iFrame

/-- error: iApplyWand: wand hypothesis `missing` not found in spatial or persistent context -/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  iIntros hp
  iApplyWand missing hp as hq

/-- 16e. `iApply h` automatically instantiates leading `∀ₛ` quantifiers. -/
theorem test_iapply_forall_inst (P Q : Nat → SepProp) :
    ((∀ₛ n : Nat, P n -∗ Q n) ∗ P 9) ⊢ Q 9 := by
  iIntros [hw hp]
  iApply hw
  iExact hp

theorem test_iapply_forall_exact (P : Nat → SepProp) :
    (∀ₛ n : Nat, P n) ⊢ P 42 := by
  iIntros hw
  iApply hw

theorem test_iapply_forall_unify_later (P : Nat → SepProp) (Q : SepProp) :
    (□ (∀ₛ n : Nat, P n -∗ Q) ∗ P 7) ⊢ Q := by
  iIntros [#hw hp]
  iApply hw
  iExact hp

/-- 16f. `iRename` on persistent hypotheses (with or without `#`). -/
theorem test_irename_persistent (P Q : SepProp) :
    (□ P ∗ Q) ⊢ (P ∗ Q) := by
  iIntros [#hp hq]
  iRename hp to hp1
  iRename #hp1 to #hp2
  iRename hq to hq1
  iSplitR [hq1]
  · iExact #hp2
  · iExact hq1

/-- error: iRename: persistent hypothesis `hp` not found -/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  iIntros hp
  iRename #hp to #hp2

/-- 16g. `iSplit` on persistent-left (`□ P ∗ Q` and `[SepPersistent R]`) and persistent-right. -/
theorem test_isplit_persistent_left_right (P Q R : SepProp) [SepPersistent R] :
    (□ P ∗ R ∗ Q) ⊢ ((□ P ∗ (R ∗ Q)) ∧ₛ (Q ∗ □ P)) := by
  iIntros [#hp #hr hq]
  iSplit
  · iSplit
    · iModIntro; iExact #hp
    · iSplit
      · iExact #hr
      · iExact hq
  · iSplit
    · iExact hq
    · iModIntro; iExact #hp

/-- error: iSplit: for `Q1 ∗ Q2`, use `iSplitL [h1 ...]` or `iSplitR [h1 ...]` -/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) ⊢ (P ∗ Q) := by
  iIntros [hp hq]
  iSplit

/-- 16h. N-ary `iCombine` (2, 3, and 4 spatial hypotheses left-folded). -/
theorem test_icombine_nary (A B C D : SepProp) :
    (A ∗ B ∗ C ∗ D) ⊢ (((A ∗ B) ∗ C) ∗ D) := by
  iIntros [ha hb hc hd]
  iCombine ha hb hc hd as hall
  iExact hall

/-- 16i. `iDestruct (e) with [h1 ...]` and `iMod (e) with [...]` pulling from both `Δp` and `Δs`. -/
theorem test_idestruct_with_multi_and_pers (P1 P2 Q : SepProp)
    (hlem : (P1 ∗ P2) ⊢ Q) :
    (□ P1 ∗ P2) ⊢ (Q ∗ P1) := by
  iIntros [#hp1 hp2]
  iDestruct (hlem) with [#hp1 hp2] as hq
  iFrame

theorem test_imod_with_pers (P1 P2 Q : SepProp)
    (hvs : (P1 ∗ P2) ⊢ |==> Q) :
    (□ P1 ∗ P2) ⊢ |==> (Q ∗ P1) := by
  iIntros [#hp1 hp2]
  iMod (hvs) with [hp1 hp2] as hq
  iModIntro
  iFrame

/-- error: iDestruct: combined hypotheses `P1 ∗ P2` do not match premise `Q` -/
#guard_msgs in
example (P1 P2 Q : SepProp) (hlem : Q ⊢ P1) : (P1 ∗ P2) ⊢ P1 := by
  iIntros [h1 h2]
  iDestruct (hlem) with [h1 h2] as hq

-- 16j. `iFocus` `.full` check and `ptsToUninit` support.
/--
error: iFocus: hypothesis `hbuf` has non-`.full` fraction `Dfrac.discarded`; use `iFocusRo` for read-only / fractional `ptsTo`
-/
#guard_msgs in
example (base : BitVec 64) (bs : List (BitVec 8)) (h : 4 ≤ bs.length) :
    ptsTo base .discarded bs ⊢ emp := by
  iIntros hbuf
  iFocus hbuf at 0, 4 as [hsub hback]

theorem test_ifocus_uninit (base : BitVec 64) :
    ptsToUninit base 32 ⊢ ptsToUninit base 32 := by
  iIntros hu
  iFocus hu at 8, 16 as [hsub hback]
  iApplyWand hback hsub as hu1
  iFocus hu1 at 0, 8 as [hpre hback2]
  iApplyWand hback2 hpre as hu2
  iExact hu2

theorem test_imod_uninit_lemmas (base : BitVec 64) (v1 : BitVec 64) (bs : List (BitVec 8)) :
    (ptsToU64 base .full v1 ∗ ptsTo (base + 8#64) .full bs) ⊢
      |==> ptsToUninit base (8 + bs.length) := by
  iIntros [h1 h2]
  iMod (EnvsEntails.ptsToU64_uninit_of_full base v1) with [h1] as hu1
  iMod (ptsTo_uninit_of_full (base + 8#64) bs) with [h2] as hu2
  iDestruct (EnvsEntails.ptsToUninit_merge_entails (a1 := base) (a2 := base + 8#64)
    (n1 := 8) (n2 := bs.length) (outCap := 8 + bs.length) rfl rfl) with [hu1 hu2] as hall
  iModIntro
  iExact hall

end AtomSep.Testing.IpmTests
