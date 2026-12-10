/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Structured `ipm <verb>` DSL Regression & Scaling Tests (`ProofLib.Testing.IpmDslTests`)

Covers:
1. Parser hygiene (non-reserved keywords never shadow ordinary Lean identifiers).
2. All 6 orthogonal verbs (`enter`/`exit`/`intro`, `have`, `update`, `goal`, `frame`, `ctx`).
3. Memory lifecycle via `ProofLib.IPM.Memory` lemmas + open `ElimModal` / `CombineSepAs` (zero bespoke tactics).
4. Multi-arg wand specialization including `proof _` auto-discharge and `consuming`/`borrowing` shorthands.
5. Regression tests for `ipm goal pure` after `ipm goal split` and `ipm frame [h]` on left-nested `∗`.
6. `O(n log n)` 60-atom framing scaling under tight heartbeats.
7. Interleaving with `ProofLib.VDec.V2` (`wp_steps`, `wp_branch`, `wp_ret_raw`).
8. Negative `#guard_msgs` tests for clean error diagnostics.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmDslTests

open Arm64 Arm64.Process AtomSep AtomSep.IPM VDec.IR VDec.V2

/-- 1. Parser hygiene: none of the `ipm` clause/pattern keywords are reserved globally. -/
def nonReservedIdentifiers
    (pure val left right hyp pers mod drop enter exit goal frame ctx combine consuming borrowing proof update : Nat) :
    Nat :=
  pure + val + left + right + hyp + pers + mod + drop + enter + exit + goal + frame + ctx +
    combine + consuming + borrowing + proof + update

/-- 2. Ownership unpack, non-consuming `ptsTo_va` borrow, persistent duplication, and `ipm goal pure`
    safe no-op after `ipm goal split` on `⌜φ⌝ ∗ Q`. -/
theorem test_unpack_borrow_and_safe_pure (C R : SepProp) [SepPersistent C]
    (addr : BitVec 64) (bs : List (BitVec 8)) (hne : bs ≠ []) :
    ((∃ₛ n : Nat, ⌜n = 42⌝ ∗ □ C ∗ ptsTo addr .full bs) ∗ R) ⊢
      ((C ∗ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr .full bs) ∗
       (C ∗ ∃ₛ m : Nat, ⌜m + 1 = 43⌝ ∗ R)) := by
  ipm enter as [exists n, [pure hn, pers hc, hbuf], hr]
  ipm have pure hva borrowing hbuf by ptsTo_va
  ipm goal split left [hbuf]
  · ipm frame!
  · ipm goal split left []
    · ipm goal exact hc
    · ipm goal exists n
      ipm goal split
      · ipm goal pure
        omega
      · ipm goal exact hr

/-- 3. Chained mutable byte-slice focus (`ptsTo_slice`, `ptsTo_slice0`), single-hyp `consuming`,
    and multi-arg wand restoration with `proof _` auto-discharge. -/
theorem test_chained_slice_and_auto_proof (base : BitVec 64) (bs bsMid bsPre : List (BitVec 8))
    (hlen : 8 ≤ bs.length) (hMid : bsMid.length = 4) (hPre : bsPre.length = 4)
    (hupd1 : ptsTo (base + 2#64) .full ((bs.drop 2).take 4) ⊢ ptsTo (base + 2#64) .full bsMid)
    (hupd2 : ptsTo base .full ((bs.take 2 ++ bsMid ++ bs.drop 6).take 4) ⊢ ptsTo base .full bsPre) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bsPre ++ (bs.take 2 ++ bsMid ++ bs.drop 6).drop 4) := by
  ipm enter as hbuf
  ipm have [hsub1, hback1] consuming hbuf by ptsTo_slice 2 4
  ipm have hsub1' consuming hsub1 by hupd1
  ipm have hbuf1 from hyp hback1 with [val bsMid, proof _, hyp hsub1']
  ipm have [hsub2, hback2] consuming hbuf1 by ptsTo_slice0 4
  ipm have hsub2' consuming hsub2 by hupd2
  ipm have hbuf2 from hyp hback2 with [val bsPre, proof _, hyp hsub2']
  ipm goal exact hbuf2

/-- 4. Persistent `.rodata` projections (`ptsTo_slice_ro_pers` / `ptsTo_slice_ro0_pers`) & disjunctions. -/
theorem test_rodata_borrow_disj (tbl : BitVec 64) (tableBs : List (BitVec 8))
    (hlen : 16 ≤ tableBs.length) (P Q R : SepProp) :
    (□ ptsTo tbl .discarded tableBs ∗ (P ∨ₛ Q) ∗ R) ⊢
      ((ptsTo tbl .discarded (tableBs.take 4) ∗ Q ∗ R) ∨ₛ
       (ptsTo (tbl + 8#64) .discarded ((tableBs.drop 8).take 4) ∗ P ∗ R)) := by
  ipm enter as [pers hro, (hp | hq), hr]
  · ipm have pers h1 borrowing hro by ptsTo_slice_ro_pers 8 4
    ipm goal right
    ipm frame
  · ipm have pers h0 borrowing hro by ptsTo_slice_ro0_pers 4
    ipm goal left
    ipm frame

/-- 5. Full uninitialized memory lifecycle via library lemmas + `ElimModal` + `CombineSepAs`
    (zero bespoke `iFocusUninit`/`iMaterialize`/`iReclaim`/`iMergeUninit` tactics). -/
theorem test_uninit_lifecycle (onExit : ProcessOutcome → Prop) (pc base : BitVec 64)
    (R : SepProp) (post : BitVec 64 → SepProp) (bsNew : List (BitVec 8)) (hnewLen : bsNew.length = 8)
    (hwrite : ∀ bs : List (BitVec 8), bs.length = 8 →
      ptsTo base .full bs ⊢ ptsTo base .full bsNew)
    (hdone : (ptsToUninit base 16 ∗ R) ⊢ WpAt onExit pc post) :
    Reaches onExit pc (ptsToUninit base 16 ∗ R) post := by
  ipm enter as [hu, hr]
  ipm have [huLo, huHi] consuming hu by ptsToUninit_slice0 8
  ipm update exists bs, [pure hlen, hbuf] from hyp huLo
  ipm have hbuf' consuming hbuf by hwrite bs hlen
  ipm update huLo' consuming hbuf' by ptsTo_reclaim_len 8
  ipm have huAll := combine [huLo', huHi]
  ipm goal apply by hdone
  ipm frame

/-- 6. Multi-atom view shift + `ptsTo_freeze` + 4-arg persistent CPS wand with `proof _`. -/
theorem test_multi_bupd_cps_wand (A B C : SepProp) (Q : Nat → SepProp)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (hvs : (A ∗ B) ⊢ |==> C) :
    (A ∗ B ∗ ptsTo addr .full bs ∗
     □ (∀ₛ k : Nat, ⌜k < 10⌝ -∗ C -∗ ptsTo addr .discarded bs -∗ Q k)) ⊢
      |==> Q 7 := by
  ipm enter as [ha, hb, hbuf, pers hcont]
  ipm update hc consuming [ha, hb] by hvs
  ipm update pers hro consuming hbuf by ptsTo_freeze
  ipm have hq from hyp hcont with [val 7, proof _, hyp hc, pers hro]
  ipm update intro
  ipm goal exact hq

/-- 7. Interior uninit slice (`ptsToUninit_slice`), `ipm intro`, `ipm ctx rename`/`clear`, and
    left-nested `ipm frame [hF]` regression check! -/
private def hdrBuf (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜4 ≤ bs.length⌝ ∗ ptsTo addr .full bs

theorem test_left_nested_frame_and_ctx (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (Frame Extra : SepProp) :
    (ptsTo addr .full bs ∗ Frame ∗ Extra) ⊢ (hdrBuf addr bs ∗ Frame) := by
  ipm enter as [hbuf, hfr, hextra]
  ipm ctx clear [hextra]
  ipm ctx rename hfr to hF
  ipm ctx unfold [hdrBuf]
  ipm frame [hF]
  ipm frame [hbuf]
  ipm goal pure
  exact hlen

/-- 8. Interleaving `ipm <verb>` cleanly with `VDec.V2` (`wpBlock`, `wp_steps`, `wp_ret_raw`). -/
private def writeByteIR : IRFn := {
  name := "write_byte"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [.store .B8 1 0]
      term := .ret [1] }
  ]
}

theorem test_vdec_v2_interleaving (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (addr : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64)
    (hlen : 2 ≤ bs.length) :
    ptsTo addr .full bs ⊢
      wpBlock onExit cfg writeByteIR ab
        (fun rv => ⌜rv = [.i64 addr]⌝ ∗ ptsTo addr .full (v.truncate 8 :: bs.drop 1))
        0 [.i64 addr, .i64 v] := by
  ipm enter as hbuf
  ipm have [hb, hback] consuming hbuf by ptsTo_slice0 1
  wp_steps
  ipm have hbuf' from hyp hback with [val [v.truncate 8], proof _, hyp hb]
  wp_ret_raw
  ipm frame!

/-- 9. 60-atom deterministic `O(n log n)` framing scaling test under tight heartbeats. -/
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
  ipm enter
  ipm frame

-- Order preservation during partial framing: framing middle conjuncts (`A`, `B`) in
-- `⌜φ⌝ ∗ A ∗ B ∗ (Q -∗ R)` must leave `⌜φ⌝ ∗ (Q -∗ R)` in the exact original left-to-right order!
example (φ : Prop) (hφ : φ) (A B Q R : SepProp) (hQR : Q ⊢ R) :
    (A ∗ B) ⊢ ⌜φ⌝ ∗ A ∗ B ∗ (Q -∗ R) := by
  ipm enter as [ha, hb]
  ipm frame
  -- Remaining goal must be `⌜φ⌝ ∗ (Q -∗ R)` (NOT `(Q -∗ R) ∗ ⌜φ⌝`)!
  ipm goal split
  · exact hφ
  · ipm intro hq
    ipm have hr consuming hq by hQR
    ipm goal exact hr

-- 10. Unsolved `Prop` side-obligations & explicit `?_` holes (non-empty `sideGoals`, zero duplicates)
--     Use `hImp : Trigger → Cond` + `hTrig : Trigger` so `solvePureObligation`'s `assumption` cannot
--     auto-discharge `Cond`, directly exercising the non-empty `sideGoals` path.

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P Q : SepProp)
    (hLem : Cond → P ⊢ Q) : P ⊢ Q := by
  ipm enter as hp
  ipm have hq consuming hp by hLem
  · exact hImp hTrig
  · ipm goal exact hq

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P Q : SepProp)
    (hLem : Cond → P ⊢ Q) : P ⊢ Q := by
  ipm enter as hp
  ipm have hq consuming hp by (hLem ?_)
  · exact hImp hTrig
  · ipm goal exact hq

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P : SepProp) (φ : Prop)
    (hLem : Cond → P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ := by
  ipm enter as hp
  ipm have pure hφ borrowing hp by hLem
  · exact hImp hTrig
  · ipm goal split
    · ipm goal exact hp
    · exact hφ

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P R : SepProp)
    [SepPersistent R] (hLem : Cond → P ⊢ R) : P ⊢ P ∗ R := by
  ipm enter as hp
  ipm have pers hr borrowing hp by hLem
  · exact hImp hTrig
  · ipm frame

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P : SepProp) (φ : Prop)
    (hLem : Cond → P ⊢ ⌜φ⌝) : (□ P) ⊢ ⌜φ⌝ := by
  ipm enter as pers hp
  ipm have pure hφ borrowing hp by hLem
  · exact hImp hTrig
  · ipm goal pure
    exact hφ

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P Q : SepProp)
    (hLem : Cond → P ⊢ |==> Q) : P ⊢ |==> Q := by
  ipm enter as hp
  ipm update hq consuming hp by hLem
  · exact hImp hTrig
  · ipm update intro
    ipm goal exact hq

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (Q : SepProp) :
    (⌜Cond⌝ -∗ Q) ⊢ Q := by
  ipm enter as hw
  ipm have hq from hyp hw with [proof _]
  · exact hImp hTrig
  · ipm goal exact hq

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P Q : SepProp)
    (hLem : Cond → P ⊢ Q) : P ⊢ Q := by
  ipm enter as hp
  ipm goal apply by hLem
  · ipm goal exact hp
  · exact hImp hTrig

example (Trigger Cond : Prop) (hImp : Trigger → Cond) (hTrig : Trigger) (P Q : SepProp)
    (hLem : Cond → P ⊢ Q) : P ⊢ Q := by
  ipm enter as hp
  ipm goal apply by (hLem ?_)
  · ipm goal exact hp
  · exact hImp hTrig

-- 11. Negative `#guard_msgs` tests: clean error diagnostics!

/-- error: IPM exact: hypothesis `missing` not found -/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  ipm enter as hp
  ipm goal exact missing

/--
error: IPM: hypothesis `H` of type `P` is not `□ _` and has no `SepPersistent` instance
-/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  ipm enter as pers hp

/--
error: unknown `ipm` argument tag `bogus` (expected `val`, `proof`, `hyp`, or `pers`)
-/
#guard_msgs in
example (P Q : SepProp) : ((P -∗ Q) ∗ P) ⊢ Q := by
  ipm enter as [hw, hp]
  ipm have hq from hyp hw with [bogus hp]
  ipm goal exact hq

/--
error: IPM: cannot eliminate modality on `P` for goal `Q` (no `ElimModal` instance)
-/
#guard_msgs in
example (P Q : SepProp) : P ⊢ Q := by
  ipm enter as hp
  ipm update hp' from hyp hp

-- 12. Canonical `bupd_sep_pair`, `ptsTo_split*`, `ptsToU64_pair_eq`, `ptsTo_cons_eq`, and
--     typed `ptsToU*_to_uninit` view-shift helpers.

example {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  bupd_sep_pair h1 h2

example (addr : BitVec 64) (dq : Dfrac) (b1 b2 b3 : List (BitVec 8))
    (h : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    ptsTo addr dq (b1 ++ b2 ++ b3) =
      (ptsTo addr dq b1 ∗
        ptsTo (addr + BitVec.ofNat 64 b1.length) dq b2 ∗
        ptsTo (addr + BitVec.ofNat 64 (b1.length + b2.length)) dq b3) :=
  ptsTo_split3 h

example (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsTo_split_prefix hn hbs

example (addr : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    ptsTo addr dq (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
      (ptsToU64 addr dq v1 ∗ ptsToU64 (addr + 8#64) dq v2) :=
  ptsToU64_pair_eq addr dq v1 v2

example (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) :=
  ptsTo_cons_eq addr dq b rest hlen

example (a8 a16 a32 a64 a128 : BitVec 64)
    (v8 : BitVec 8) (v16 : BitVec 16) (v32 : BitVec 32) (v64 : BitVec 64) (v128 : BitVec 128) :
    (ptsToU8 a8 .full v8 ∗ ptsToU16 a16 .full v16 ∗ ptsToU32 a32 .full v32 ∗
      ptsToU64 a64 .full v64 ∗ ptsToU128 a128 .full v128) ⊢
    |==> (ptsToUninit a8 1 ∗ ptsToUninit a16 2 ∗ ptsToUninit a32 4 ∗
      ptsToUninit a64 8 ∗ ptsToUninit a128 16) := by
  ipm enter as [h8, h16, h32, h64, h128]
  ipm update u8 consuming h8 by ptsToU8_to_uninit
  ipm update u16 consuming h16 by ptsToU16_to_uninit
  ipm update u32 consuming h32 by ptsToU32_to_uninit
  ipm update u64 consuming h64 by ptsToU64_to_uninit
  ipm update u128 consuming h128 by ptsToU128_to_uninit
  ipm update intro
  ipm frame

-- 13. `ptsTo_to_uninit`, `ptsTo_focus_byte`, `ptsTo_split_byte`, `ptsTo_u64_pair_eq`,
--     `ptsToUninit_split*`, and `Reaches.with_cur_regs`.

example (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length := by
  ipm enter as hb
  ipm update hu consuming hb by ptsTo_to_uninit
  ipm update intro
  ipm frame

example (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] ∗
      (ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] -∗ ptsTo base dq bs) :=
  ptsTo_focus_byte base dq bs hidx

example (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take idx) ∗
        ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] ∗
        ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) :=
  ptsTo_split_byte hidx hbs

example (a : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    (ptsToU64 a dq x ∗ ptsToU64 (a + 8#64) dq y) =
      ptsTo a dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) :=
  ptsTo_u64_pair_eq a dq x y

example (base : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit base (m + n) =
      (ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n) ∧
    ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) :=
  ⟨ptsToUninit_split base m n h, ptsToUninit_split_at base off m n h⟩

example {onExit : Arm64.Process.ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  apply Reaches.with_cur_regs
  intro r
  exact h

end AtomSep.Testing.IpmDslTests
