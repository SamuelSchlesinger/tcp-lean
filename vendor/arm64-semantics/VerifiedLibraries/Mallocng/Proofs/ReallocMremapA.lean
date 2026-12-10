/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA

/-!
# `__libc_realloc` `MMAP_SC` (`sc = 63`) Same-Page & `mremap` Resize (`ReallocMremap`)

Verifies `libc_reallocAtom` `+0x324 .. +0x3e0`:
1. Guard `+0x324..+0x32c`: dispatches `g.sc ≤ 47` or `newReq ≤ 131051` directly to `+0x260` fallback.
2. Same-page-count `MMAP_SC` resize (`oldLen = newLen`, `+0x358` not taken -> `+0x35c..+0x3d0`).
3. Growing `mremap(MREMAP_MAYMOVE)` (`oldLen < newLen`, `+0x3d4..+0x3e0 -> +0x35c`), materializing
   uninitialized sub-slices via `MaterializeUninit` for `deps.mremap_maymove_ok`, committing via
   `Pure.mremapResize_inv` on success, and restoring the intact group for `+0x260` on `MAP_FAILED`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Compositional Slice Materialization & Relocation via `MaterializeUninit` -/

theorem bupd_left_mr {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (bupd_frame_r Q R)

theorem bupd_both_mr {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

/-- A `len`-byte spatial predicate `P : BitVec 64 → SepProp` that can be materialized into a
    single `ptsTo base .full bs` (`bs.length = len`) via `Reaches.materialize_uninit` and
    reconstructed at any base `b'` (`b'.toNat + len ≤ 2 ^ 64`) via `|==>`. -/
structure RelocatableSlice (onExit : ProcessOutcome → Prop)
    (P : BitVec 64 → SepProp) (len : Nat) : Prop where
  run : ∀ {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp},
    ∀ base : BitVec 64, base.toNat + len ≤ 2 ^ 64 →
      (∀ bs : List (BitVec 8), bs.length = len →
        (∀ b' : BitVec 64, b'.toNat + len ≤ 2 ^ 64 → ptsTo b' .full bs ⊢ |==> P b') →
        Reaches onExit pc (ptsTo base .full bs ∗ R) post) →
      Reaches onExit pc (P base ∗ R) post

theorem relocatable_emp {onExit : ProcessOutcome → Prop} :
    RelocatableSlice onExit (fun _ => emp) 0 := by
  constructor; intro pc R post base _ hk
  have hnil : ∀ b : BitVec 64, ptsTo b .full ([] : List (BitVec 8)) = emp := fun b => ptsTo_nil b .full
  rw [← hnil base]
  exact hk [] rfl fun b' _ => by rw [hnil b']; exact bupd_intro emp

theorem relocatable_ptsTo {onExit : ProcessOutcome → Prop} (bs0 : List (BitVec 8)) :
    RelocatableSlice onExit (fun b => ptsTo b .full bs0) bs0.length := by
  constructor; intro pc R post base _ hk
  exact hk bs0 rfl fun b' _ => bupd_intro _

theorem relocatable_uninit {onExit : ProcessOutcome → Prop} (n : Nat) :
    RelocatableSlice onExit (fun b => ptsToUninit b n) n := by
  constructor; intro pc R post base _ hk
  exact AtomSep.Reaches.materialize_uninit base n fun bs hbs =>
    hk bs hbs fun b' _ => hbs ▸ ptsTo_uninit_of_full b' bs

theorem relocatable_congr {onExit : ProcessOutcome → Prop}
    {P Q : BitVec 64 → SepProp} {len : Nat}
    (hP : RelocatableSlice onExit P len)
    (heq : ∀ b : BitVec 64, b.toNat + len ≤ 2 ^ 64 → P b = Q b) :
    RelocatableSlice onExit Q len := by
  constructor; intro pc R post base hbase hk
  rw [← heq base hbase]
  exact hP.run base hbase fun bs hbs hrec =>
    hk bs hbs fun b' hb' => heq b' hb' ▸ hrec b' hb'

theorem relocatable_append {onExit : ProcessOutcome → Prop}
    {P1 P2 : BitVec 64 → SepProp} {n1 n2 : Nat}
    (h1 : RelocatableSlice onExit P1 n1) (h2 : RelocatableSlice onExit P2 n2) :
    RelocatableSlice onExit (fun b => P1 b ∗ P2 (b + BitVec.ofNat 64 n1)) (n1 + n2) := by
  constructor; intro pc R post base hbase hk
  have hb1 : base.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb2 : (base + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (base + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + n1 < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show (P1 base ∗ P2 (base + BitVec.ofNat 64 n1)) ∗ R ⊢
    P1 base ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) by sep_frame) ?_
  refine h1.run base hb1 fun bs1 hbs1 hrec1 => ?_
  refine Reaches.mono_pre (show ptsTo base .full bs1 ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) ⊢
    P2 (base + BitVec.ofNat 64 n1) ∗ (ptsTo base .full bs1 ∗ R) by sep_frame) ?_
  refine h2.run (base + BitVec.ofNat 64 n1) hb2 fun bs2 hbs2 hrec2 => ?_
  have hap : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hjoin : ptsTo (base + BitVec.ofNat 64 n1) .full bs2 ∗ (ptsTo base .full bs1 ∗ R) ⊢
      ptsTo base .full (bs1 ++ bs2) ∗ R := by
    rw [ptsTo_append hap, hbs1]; sep_frame
  refine Reaches.mono_pre hjoin (hk (bs1 ++ bs2) (by simp [hbs1, hbs2]) fun b' hb' => ?_)
  have hb'1 : b'.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb'2 : (b' + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (b' + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b'.toNat + n1 < 2 ^ 64)]; omega
  rw [ptsTo_append hap, hbs1]
  exact bupd_both_mr (hrec1 b' hb'1) (hrec2 (b' + BitVec.ofNat 64 n1) hb'2)

def mmapPrefixAt (metaAddr : BitVec 64) (activeByte : BitVec 8)
    (remSlack off : Nat) (bs : List (BitVec 8)) (b : BitVec 64) : SepProp :=
  ptsToU64 b .full metaAddr ∗
  ptsTo (b + 8#64) .full [activeByte] ∗
  ptsToUninit (b + 9#64) 3 ∗
  activeSlotOuterPrefixSep (b + 16#64) off ∗
  ptsTo ((b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64) .full (Pure.ibHeaderBytes 0 remSlack off) ∗
  ptsTo (b + 16#64 + BitVec.ofNat 64 (16 * off)) .full bs

theorem relocatable_mmapPrefixAt {onExit : ProcessOutcome → Prop}
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off : Nat) (bs : List (BitVec 8)) :
    RelocatableSlice onExit (mmapPrefixAt metaAddr activeByte remSlack off bs)
      (16 + 16 * off + bs.length) := by
  have hhdr : RelocatableSlice onExit
      (fun b => ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗
        ptsToUninit (b + 9#64) 3) 12 := by
    refine relocatable_congr
      (relocatable_append (relocatable_append (relocatable_ptsTo (leBytes64 metaAddr))
        (relocatable_ptsTo [activeByte])) (relocatable_uninit 3)) fun b _ => ?_
    dsimp only [ptsToU64, leBytes64, List.length]
    have h81 : (8#64 : BitVec 64) + 1#64 = 9#64 := rfl
    change (ptsTo b .full (leBytes64 metaAddr) ∗ ptsTo (b + 8#64) .full [activeByte]) ∗
      ptsToUninit (b + (8#64 + 1#64)) 3 = _
    rw [h81]; exact Entails.antisymm (by sep_frame) (by sep_frame)
  have houter : RelocatableSlice onExit (fun b12 => activeSlotOuterPrefixSep (b12 + 4#64) off)
      (16 * off) := by
    by_cases hoff0 : off = 0
    · subst hoff0
      refine relocatable_congr relocatable_emp fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep; simp
    · have hlen4 : ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)).length = 4 := by simp [leBytes16]
      have h1 : RelocatableSlice onExit
          (fun b12 => ptsTo b12 .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∗
            ptsToUninit (b12 + 4#64) (16 * off - 4)) (4 + (16 * off - 4)) := by
        have := relocatable_append (onExit := onExit)
          (relocatable_ptsTo ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)))
          (relocatable_uninit (16 * off - 4))
        simpa only [hlen4] using this
      rw [show 16 * off = 4 + (16 * off - 4) by omega]
      refine relocatable_congr h1 fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep
      simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
      have : (b12 + 4#64) - 4#64 = b12 := by bv_omega
      rw [this]
  have hib : RelocatableSlice onExit
      (fun bIb => ptsTo bIb .full (Pure.ibHeaderBytes 0 remSlack off) ∗
        ptsTo (bIb + 4#64) .full bs) (4 + bs.length) := by
    have hlen_ib : (Pure.ibHeaderBytes 0 remSlack off).length = 4 := by
      unfold Pure.ibHeaderBytes; simp [leBytes16]
    have := relocatable_append (onExit := onExit)
      (relocatable_ptsTo (Pure.ibHeaderBytes 0 remSlack off))
      (relocatable_ptsTo bs)
    simpa only [hlen_ib] using this
  have htot := relocatable_append (relocatable_append hhdr houter) hib
  rw [show 16 + 16 * off + bs.length = (12 + 16 * off) + (4 + bs.length) by omega]
  refine relocatable_congr htot fun b _ => ?_
  unfold mmapPrefixAt
  have ha1 : (b + 12#64) + 4#64 = b + 16#64 := by bv_omega
  have ha2 : b + BitVec.ofNat 64 (12 + 16 * off) = (b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64 := by
    rw [BitVec.ofNat_add]; bv_omega
  have ha3 : ((b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64) + 4#64 =
      b + 16#64 + BitVec.ofNat 64 (16 * off) := by bv_omega
  change ((ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗ ptsToUninit (b + 9#64) 3) ∗
    activeSlotOuterPrefixSep ((b + 12#64) + 4#64) off) ∗
    (ptsTo (b + BitVec.ofNat 64 (12 + 16 * off)) .full (Pure.ibHeaderBytes 0 remSlack off) ∗
      ptsTo ((b + BitVec.ofNat 64 (12 + 16 * off)) + 4#64) .full bs) = _
  rw [ha1, ha2, ha3]; exact Entails.antisymm (by sep_frame) (by sep_frame)

theorem relocatable_activeSlotSuffix {onExit : ProcessOutcome → Prop} (remSlack : Nat) :
    RelocatableSlice onExit
      (fun pEnd => activeSlotSuffixSep pEnd (pEnd + BitVec.ofNat 64 remSlack) remSlack) remSlack := by
  by_cases hr0 : remSlack = 0
  · subst hr0
    refine relocatable_congr relocatable_emp fun pEnd _ => ?_
    unfold activeSlotSuffixSep; simp
  · by_cases hr4 : remSlack ≤ 4
    · have h1 := relocatable_append (onExit := onExit)
        (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 1))
      rw [show remSlack = 1 + (remSlack - 1) by omega]
      refine relocatable_congr h1 fun pEnd _ => ?_
      unfold activeSlotSuffixSep
      have : ¬(1 + (remSlack - 1) == 0) = true := by simp
      have hle : 1 + (remSlack - 1) ≤ 4 := by omega
      simp [this, hle]
    · by_cases hr5 : remSlack = 5
      · subst hr5
        have hlen5 : ([0#8] ++ leBytes32 5#32).length = 5 := by simp [leBytes32]
        have h5 := hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 5#32)
        refine relocatable_congr h5 fun pEnd _ => ?_
        have hp5 : pEnd + 5#64 - 5#64 = pEnd := by bv_omega
        unfold activeSlotSuffixSep; simp [hp5]
      · have hlen5 : ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)).length = 5 := by simp [leBytes32]
        have h6 := relocatable_append (onExit := onExit)
          (relocatable_append (onExit := onExit) (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 6)))
          (hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)))
        have hlen_eq : (1 + (remSlack - 6)) + 5 = remSlack := by omega
        rw [← hlen_eq]
        refine relocatable_congr h6 fun pEnd _ => ?_
        rw [hlen_eq]; unfold activeSlotSuffixSep
        simp only [beq_false_of_ne hr0, hr4, beq_false_of_ne hr5, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton]
        have ha : pEnd + BitVec.ofNat 64 (1 + (remSlack - 6)) =
            (pEnd + BitVec.ofNat 64 remSlack) - 5#64 := by
          have hsub : 1 + (remSlack - 6) + 5 = remSlack := by omega
          conv => rhs; rw [← hsub, BitVec.ofNat_add]
          bv_omega
        rw [ha]; exact Entails.antisymm (by sep_frame) (by sep_frame)

def mmapOldSuffixAt (uninitReq remSlack : Nat) (bSuf : BitVec 64) : SepProp :=
  ptsToUninit bSuf uninitReq ∗
  activeSlotSuffixSep (bSuf + BitVec.ofNat 64 uninitReq)
    (bSuf + BitVec.ofNat 64 (uninitReq + remSlack)) remSlack ∗
  ptsTo (bSuf + BitVec.ofNat 64 (uninitReq + remSlack)) .full [0#8] ∗
  ptsToUninit (bSuf + BitVec.ofNat 64 (uninitReq + remSlack) + 1#64) 3

theorem relocatable_mmapOldSuffixAt {onExit : ProcessOutcome → Prop} (uninitReq remSlack : Nat) :
    RelocatableSlice onExit (mmapOldSuffixAt uninitReq remSlack) (uninitReq + remSlack + 4) := by
  have htail4 : RelocatableSlice onExit
      (fun e => ptsTo e .full [0#8] ∗ ptsToUninit (e + 1#64) 3) 4 :=
    relocatable_append (relocatable_ptsTo [0#8]) (relocatable_uninit 3)
  have htot := relocatable_append
    (relocatable_append (relocatable_uninit uninitReq) (relocatable_activeSlotSuffix remSlack)) htail4
  refine relocatable_congr htot fun bSuf _ => ?_
  unfold mmapOldSuffixAt
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.antisymm (by sep_frame) (by sep_frame)

/-! ## 2. Bitfield & Conditional-Compare Micro-Lemmas for `+0x324 .. +0x3c4` -/

theorem evalPureInstr?_ccmp_realloc (pc : BitVec 64) (rn rm : Reg) (nzcv : BitVec 4)
    (cond : CondCode) (rb : MachineRegs) :
    evalPureInstr? pc (.condCompareReg .W64 true rn rm nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (if ConditionHolds cond rb.pstate then subPState (rb.readReg .W64 rn) (rb.readReg .W64 rm)
         else PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure, MachineRegs.setPState]
  cases ConditionHolds cond rb.pstate <;> rfl

theorem bfi_packMetaFlags_pages {lastIdx sc oldPages newPages : Nat} {freeable : Bool}
    (_hnew52 : newPages < 2 ^ 52) :
    ((Pure.packMetaFlags lastIdx freeable sc oldPages &&& ~~~0xfffffffffffff000#64) |||
      (((BitVec.ofNat 64 newPages).extractLsb' 0 52).zeroExtend 64 <<< 12)) =
      Pure.packMetaFlags lastIdx freeable sc newPages := by
  have hnot_m : (~~~0xfffffffffffff000#64 : BitVec 64) = 0xfff#64 := rfl
  rw [hnot_m]
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi12 : i < 12
  · have hm : (0xfff#64 : BitVec 64).getLsbD i = true := by
      revert hi12; decide +revert
    simp [hi, hi12, hm]
  · have hm : (0xfff#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp [hi, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 0xfff < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ i)))]
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : lastIdx % 32 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ i)))]
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ i)))]
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false := by
      rw [BitVec.getLsbD_ofNat]; simp [show i - 6 < 64 by omega, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : sc % 64 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ i - 6)))]
    simp only [hi, hi12, show ¬(i < 6) by omega, show i - 12 < 64 by omega, show i - 12 < 52 by omega,
      hm, hli, hfr, hsc6, decide_true, decide_false, Bool.not_false, Bool.and_false, Bool.true_and, Bool.false_or]

theorem neg32_sxtw_mremap {slotEnd : BitVec 64} {n : Nat}
    (hn_lo : 1 ≤ n) (hn_hi : n < 4096) :
    slotEnd + ((0#32 - BitVec.ofNat 32 n).signExtend 64) = slotEnd - BitVec.ofNat 64 n := by
  have hse : (0#32 - BitVec.ofNat 32 n).signExtend 64 = -BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have hsub32 : (0#32 - BitVec.ofNat 32 n).toNat = 2 ^ 32 - n := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - n < 2 ^ 32)]
    have hmsb : (0#32 - BitVec.ofNat 32 n).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, hsub32]; omega
    rw [BitVec.toNat_signExtend, hmsb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (0#32 - BitVec.ofNat 32 n).isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      hsub32, BitVec.toNat_neg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ 64 - n < 2 ^ 64)]
    simp; omega
  rw [hse, BitVec.sub_eq_add_neg]

theorem ibHeaderBytes0_split (ptr : BitVec 64) (remSlack off : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack off) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
       ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off))) := by
  have hs3 : (ptr - 4#64) + 1#64 = ptr - 3#64 := by bv_omega
  have hs2 : (ptr - 3#64) + 1#64 = ptr - 2#64 := by bv_omega
  unfold Pure.ibHeaderBytes
  have heq : [0#8, Pure.ibHdrByte 0 remSlack] ++ leBytes16 (BitVec.ofNat 16 off) =
      [0#8] ++ ([Pure.ibHdrByte 0 remSlack] ++ leBytes16 (BitVec.ofNat 16 off)) := rfl
  rw [heq, ptsTo_append (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs3, ptsTo_append (bs1 := [Pure.ibHdrByte 0 remSlack]) (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs2]
  dsimp only [ptsToU8]

theorem ibHdrByte0_and1f_w32 (remSlack : Nat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte 0 remSlack) &&& 133143986207#64) = 0#32 := by
  rw [truncate32_and]
  change (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte 0 remSlack)) &&& 0x1f#32) = 0#32
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte 0 remSlack)) &&& 0x1f#32 =
      BitVec.zeroExtend 32 (Pure.ibHdrByte 0 remSlack &&& 0x1f#8) := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  rw [htr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Pure.ibHdrByte_idx (idx := 0) (remSlack := remSlack) (by decide)]
  simp

theorem ubfiz32_mremap_le4 {s : Nat} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    (BitVec.ofNat 8 s &&& 7#8) <<< 5 = Pure.ibHdrByte 0 s := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl <;> rfl

theorem ccmp_realloc_not_ls {sc newReq : Nat}
    (hsc_cases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (_hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hbls : ¬ConditionHolds .LS
      (if ConditionHolds .HI (subPState (BitVec.truncate 32 (BitVec.ofNat 64 sc)) 0x2f#32)
       then subPState (BitVec.ofNat 64 newReq) 131051#64
       else PState.ofBits4 0#4) = true) :
    sc = Pure.MMAP_SC ∧ Pure.MMAP_THRESHOLD ≤ newReq := by
  have hmax_req_val : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
  rcases hsc_cases with hlt48 | hsc_eq
  · exfalso
    have hc_false : ConditionHolds .HI
        (subPState (BitVec.truncate 32 (BitVec.ofNat 64 sc)) 0x2f#32) = false := by
      rw [conditionHolds_HI_subPState, decide_eq_false_iff_not]
      intro hlt
      have htn : (BitVec.truncate 32 (BitVec.ofNat 64 sc)).toNat = sc := by
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      have hlt' : 47 < (BitVec.truncate 32 (BitVec.ofNat 64 sc)).toNat := hlt
      omega
    rw [hc_false] at hbls
    simp only [Bool.false_eq_true, ↓reduceIte] at hbls
    exact hbls (by decide)
  · have hc_true : ConditionHolds .HI
        (subPState (BitVec.truncate 32 (BitVec.ofNat 64 sc)) 0x2f#32) = true := by
      rw [hsc_eq]; decide
    rw [hc_true] at hbls
    simp only [↓reduceIte, conditionHolds_LS_subPState, decide_eq_true_eq] at hbls
    refine ⟨hsc_eq, ?_⟩
    change 131052 ≤ newReq
    exact Classical.byContradiction fun hlt =>
      hbls (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)]; omega))

theorem groupHdr_pull_activeByte (groupAddr metaAddr : BitVec 64) (activeIdx : Nat) (R : SepProp) :
    ((ptsToU64 groupAddr .full metaAddr ∗
      (∃ₛ activeByte : BitVec 8,
        ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
        ptsTo (groupAddr + 8#64) .full [activeByte]) ∗
      ptsToUninit (groupAddr + 9#64) 3) ∗ R) ⊢
    ∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
      (ptsToU64 groupAddr .full metaAddr ∗
       ptsTo (groupAddr + 8#64) .full [activeByte] ∗
       ptsToUninit (groupAddr + 9#64) 3 ∗ R) := by
  refine Entails.trans (show _ ⊢
    (∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
      ptsTo (groupAddr + 8#64) .full [activeByte]) ∗
    (ptsToU64 groupAddr .full metaAddr ∗ ptsToUninit (groupAddr + 9#64) 3 ∗ R) by sep_frame) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun ab => ?_
  sep_frame

theorem mmapSame_collapse_uninit {ptr slotEnd : BitVec 64} {bsLen oldReq remSlack off oldLen : Nat}
    (hlen_bs : bsLen ≤ oldReq)
    (hrem64 : remSlack ≤ 2 ^ 64)
    (ho64 : (oldReq - bsLen) + (remSlack + 4) ≤ 2 ^ 64)
    (hlen_eq : (oldReq - bsLen) + (remSlack + (1 + 3)) = oldLen - (16 + 16 * off + bsLen))
    (hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = slotEnd) :
    (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) slotEnd remSlack ∗
      ptsTo slotEnd .full [0#8] ∗
      ptsToUninit (slotEnd + 1#64) 3) ⊢
    |==> ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldLen - (16 + 16 * off + bsLen)) := by
  have hc1 := activeSlotSuffixSep_to_uninit (ptr + BitVec.ofNat 64 oldReq) slotEnd hrem64 hpEnd_add
  have hc2 : ptsTo slotEnd .full [0#8] ⊢ |==> ptsToUninit slotEnd 1 :=
    ptsTo_uninit_of_full slotEnd [0#8]
  have hboth := bupd_both_mr hc1 hc2
  refine Entails.trans (show _ ⊢
    (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) slotEnd remSlack ∗
      ptsTo slotEnd .full [0#8]) ∗
    (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
      ptsToUninit (slotEnd + 1#64) 3) by sep_frame) ?_
  refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
  have ha_req : (ptr + BitVec.ofNat 64 bsLen) + BitVec.ofNat 64 (oldReq - bsLen) =
      ptr + BitVec.ofNat 64 oldReq := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bsLen + (oldReq - bsLen) = oldReq by omega]
  have hmerge4 :
      (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 oldReq) remSlack ∗
        ptsToUninit slotEnd 1 ∗
        ptsToUninit (slotEnd + 1#64) 3) =
      ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldLen - (16 + 16 * off + bsLen)) := by
    rw [← ptsToUninit_add (by decide : 1 + 3 ≤ 2 ^ 64), ← hpEnd_add,
      ← ptsToUninit_add (by omega), ← ha_req, ← ptsToUninit_add ho64, hlen_eq]
  refine Entails.trans (show _ ⊢
    ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 oldReq) remSlack ∗
      ptsToUninit slotEnd 1 ∗
      ptsToUninit (slotEnd + 1#64) 3 by sep_frame) ?_
  rw [hmerge4]; exact Entails.rfl

/-! ## 2b. Shared Join `+0x3b8 .. +0x3d0 -> +0x294` -/

theorem maxHeapPhysInit_le_gib64 (vg : VaGranularity) :
    maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by
  cases vg <;> decide

theorem mmapAllocPageBytes_mono_off {req off : Nat} (hoff : off ≤ 255) :
    Pure.mmapAllocPageBytes req (16 * off) ≤ Pure.mmapAllocPageBytes req 4080 := by
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt {vg : VaGranularity} {req : Nat}
    (h : req ≤ maxMallocReqAt vg) :
    Pure.mmapAllocPageBytes req 4080 ≤ vg.maxLargeVmaBytes := by
  cases vg <;>
    (unfold maxMallocReqAt VaGranularity.maxLargeVmaBytes VaGranularity.maxVmaBytes
      VaGranularity.mib64LargeMaxVmaBytes Pure.MAX_MALLOC_REQ
      Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *;
     dsimp only at *; omega)

theorem mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt {vg : VaGranularity} {req : Nat}
    (hvg : vg ≠ .mib64) (h : req ≤ maxMallocReqAt vg) :
    Pure.mmapAllocPageBytes req 4080 ≤ vg.maxVmaBytes := by
  cases vg with
  | mib64 => exact absurd rfl hvg
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    exact mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt h

def mremapJoinG12At (vg : VaGranularity) (g : Pure.GroupDesc) (newBase newPtr newEndAll : BitVec 64)
    (activeByte : BitVec 8) (off newLen : Nat) : SepProp :=
  (ptsToU64 newBase .full g.metaAddr ∗ ptsTo (newBase + 8#64) .full [activeByte] ∗
    ptsToUninit (newBase + 9#64) 3) ∗
  activeSlotOuterPrefixSep (newBase + 16#64) off ∗ ptsToU8 (newPtr - 4#64) .full 0#8 ∗
  ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off)) ∗
  ptsToUninit (newEndAll + 1#64) 3 ∗ anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask

def mremapJoinG12 (g : Pure.GroupDesc) (newBase newPtr newEndAll : BitVec 64)
    (activeByte : BitVec 8) (off newLen : Nat) : SepProp :=
  (ptsToU64 newBase .full g.metaAddr ∗ ptsTo (newBase + 8#64) .full [activeByte] ∗
    ptsToUninit (newBase + 9#64) 3) ∗
  activeSlotOuterPrefixSep (newBase + 16#64) off ∗ ptsToU8 (newPtr - 4#64) .full 0#8 ∗
  ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off)) ∗
  ptsToUninit (newEndAll + 1#64) 3 ∗ anonRange newBase newLen ∗ vmaToken newBase newLen ∗
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask

@[simp] theorem mremapJoinG12At_gib64 (g : Pure.GroupDesc) (newBase newPtr newEndAll : BitVec 64)
    (activeByte : BitVec 8) (off newLen : Nat) :
    mremapJoinG12At .gib64 g newBase newPtr newEndAll activeByte off newLen =
      mremapJoinG12 g newBase newPtr newEndAll activeByte off newLen := by
  unfold mremapJoinG12At mremapJoinG12; rw [vmaTokenAt_gib64]

def mremapJoinH10At (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (gPos : Nat) (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat) : SepProp :=
  sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra)

def mremapJoinH10 (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (gPos : Nat) (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat) : SepProp :=
  sepList groupSep (Pure.eraseAt st.groups gPos) ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem (physRem + physExtra) ∗ vaSlots (slotsRem + slotsExtra)

@[simp] theorem mremapJoinH10At_gib64 (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (gPos : Nat) (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat) :
    mremapJoinH10At .gib64 γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra =
      mremapJoinH10 γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra := by
  unfold mremapJoinH10At mremapJoinH10; rw [groupSepAt_gib64, vaSlotsAt_gib64]

def mremapCommitRestAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (gPos allocId newReq off newPages : Nat)
    (newBase : BitVec 64) (activeByte : BitVec 8) (bs : List (BitVec 8))
    (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat)
    (hgPos : gPos < st.groups.length) : SepProp :=
  let g := st.groups[gPos]'hgPos
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := newReq,
    groupId := g.groupId, slotIdx := 0, offUnits := off, sc := Pure.MMAP_SC, mapPages := newPages }
  let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
  ghostNatMapAuth γ st'.allocTable ∗
  ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
  reallocStackFullSep rb0 (rb0.sp - 0x50#64) ∗ ptsTo newPtr .full bs ∗
  ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
  mremapJoinG12At vg g newBase newPtr (newBase + BitVec.ofNat 64 (newLen - 4)) activeByte off newLen ∗
  mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra

def mremapCommitRest (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (gPos allocId newReq off newPages : Nat)
    (newBase : BitVec 64) (activeByte : BitVec 8) (bs : List (BitVec 8))
    (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat)
    (hgPos : gPos < st.groups.length) : SepProp :=
  let g := st.groups[gPos]'hgPos
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := newReq,
    groupId := g.groupId, slotIdx := 0, offUnits := off, sc := Pure.MMAP_SC, mapPages := newPages }
  let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
  ghostNatMapAuth γ st'.allocTable ∗
  ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
  reallocStackFullSep rb0 (rb0.sp - 0x50#64) ∗ ptsTo newPtr .full bs ∗
  ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
  mremapJoinG12 g newBase newPtr (newBase + BitVec.ofNat 64 (newLen - 4)) activeByte off newLen ∗
  mremapJoinH10 γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra

@[simp] theorem mremapCommitRestAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (gPos allocId newReq off newPages : Nat)
    (newBase : BitVec 64) (activeByte : BitVec 8) (bs : List (BitVec 8))
    (retiredIds : List Nat) (physRem physExtra slotsRem slotsExtra : Nat)
    (hgPos : gPos < st.groups.length) :
    mremapCommitRestAt .gib64 γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
      retiredIds physRem physExtra slotsRem slotsExtra hgPos =
    mremapCommitRest γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
      retiredIds physRem physExtra slotsRem slotsExtra hgPos := by
  unfold mremapCommitRestAt mremapCommitRest; dsimp only; rw [mremapJoinG12At_gib64, mremapJoinH10At_gib64]

theorem step_realloc_mremap_join_3b8_p_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP_mono : P.ShiftMono)
    (hP_next : P (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hnewReq_rb0 : rb0.x1.toNat = newReq) (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      Pure.ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - newReq)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4); let pEndNew := newPtr + BitVec.ofNat 64 newReq
    let newRemSlack := ((newLen - 20) - 16 * off) - newReq
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRestAt vg γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  let sp' := rb0.sp - 0x50#64
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  obtain ⟨hlast0, _, _⟩ := (inv_groups_wf hinv g hg_mem).2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := hnew_pg ▸ Pure.mmapAllocPageBytes_ge newReq (16 * off)
  have hnp_pos : 0 < newPages := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
        Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg
    dsimp only [g]; omega
  have ⟨hinv', _, hma_len', hphys_sum'⟩ :=
    Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := newReq,
    groupId := g.groupId, slotIdx := 0, offUnits := off, sc := Pure.MMAP_SC, mapPages := newPages }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup, newLen]; rw [hsc63]; exact Pure.groupStride_mmap
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + newReq) := by omega
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hstr_new]; dsimp only [g', Pure.mremapResizeGroup, newEndAll]; congr 2; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hp3_bnd : (newPtr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ newPtr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
    omega
  unfold mremapCommitRestAt; dsimp only; rw [show rb0.sp - 0x50#64 = sp' from rfl]; unfold reallocStackFullSep
  have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x20 := newPtr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hf2.sp_eq, hx20_2]
  rw [hregs2]; sym_steps 7; rw [ibHdrByte0_and1f_w32 remSlack, hw24]
  refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
  have hf3 : ReallocFrame rb0 rb3 :=
    ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
      (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro hz; rw [hz] at hnewPtr_tn; simp [Pure.PURE_MMAP_MIN_ADDR] at hnewPtr_tn haddr_min; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by omega
  have hnewPtr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT := by omega
  have hnewPtr_64 : newPtr.toNat + newReq ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre ?_
    (step_realloc_epilogue_294_gen (newPtr := newPtr) hcode hsp0 hsp_bound hf3 (by rw [hrb3])
      (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
      hnewReq_rb0 hnewPtr_nz hnewPtr_al hnewPtr_va hnewPtr_64)
  have hg'_sep :
      (ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
        ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen) ⊢ groupSepAt vg g' := by
    unfold mremapJoinG12At
    have hib := ibHeaderBytes0_split newPtr newRemSlack off
    have hexp := activeSlotPrefixSep_expose_ibHdr (g'.slotAddr 0) 0 newRemSlack 0 off
    dsimp only at hexp; rw [hnewPtr_eq, Nat.zero_add] at hexp
    have hpEnd_g' : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off + newReq) = pEndNew := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hnewPtr_eq]
    have hsl' : slotSep g' (.userAlloc allocId newReq off, 0) =
        (ptsToU8 (newPtr - 4#64) .full 0#8 ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
         ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off)) ∗
         activeSlotOuterPrefixSep (newBase + 16#64) off ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack) := by
      unfold slotSep; dsimp only; rw [Nat.zero_mul, hpEnd_g', hslotEnd_eq, ← hnr_eq, hexp, hib]
      have hslot0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup]; simp
      rw [hslot0]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hend_eq : newBase + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g'.stride) = newEndAll := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; dsimp only [newEndAll]
      rw [show 12 + (newLen - 16) = newLen - 4 by omega]
    have htail_len : newPages * 4096 - (13 + (g.lastIdx + 1) * g'.stride) = 3 := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; omega
    have hhdr_g' : (ptsToU64 newBase .full g.metaAddr ∗ ptsTo (newBase + 8#64) .full [activeByte] ∗
        ptsToUninit (newBase + 9#64) 3) ⊢ groupHdrOnlySep g' := by
      unfold groupHdrOnlySep; dsimp only [g', Pure.mremapResizeGroup]
      exact sepConj_mono_right (ptsToU64 newBase .full g.metaAddr)
        (sepConj_mono_left (ptsToUninit (newBase + 9#64) 3)
          (Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (newBase + 8#64) .full [ab]) activeByte)))
    rw [groupSepAt_eq_parts (vg := vg) g']; unfold groupMetaOnlySep groupTailSepAt
    have hg'_slots : g'.slots = [.userAlloc allocId newReq off] := rfl
    have hg'_mp : g'.mapPages = newPages := rfl
    have hg'_last : g'.lastIdx = g.lastIdx := rfl
    have hg'_addr : g'.groupAddr = newBase := rfl
    rw [hg'_slots, List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil, hsl', hg'_mp, hg'_last, hg'_addr]
    simp only [hnp_pos, ↓reduceIte, hend_eq, htail_len]; dsimp only [g', Pure.mremapResizeGroup, ptsToU8, newLen]
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hhdr_g')))))) (by sep_frame)
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', Pure.mremapResizeState, hgPos, g, g']
  have hgroups_eq : (groupSepAt vg g' ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
      sepList (groupSepAt vg) st'.groups := by
    rw [hst'_eq]; dsimp only; rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; rfl
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
  have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢ MallocngBlock γ newPtr newReq := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ newInfo)
    have hp : newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ 2 ^ 64 ∧
        newInfo.ptr = newPtr ∧ newInfo.reqSize = newReq := ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩
    sep_frame
  have hheap_intro : (groupSepAt vg g' ∗ (ghostNatMapAuth γ st'.allocTable ∗
        mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost newReq) := by
    unfold mremapJoinH10At
    rw [hctx_eq]
    refine Entails.trans ?_ (MallocngHeapPAt_mono hP_mono hb_phys hb_slots)
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ physExtra)
    refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit vg := by
      dsimp only [st', g] at hma_len' hphys_sum' ⊢; rw [hma_len']; omega
    refine pure_sepConj_intro_left ⟨hinv', hcap', hP_next⟩ ?_
    rw [← hgroups_eq, hst'_eq]; dsimp only; sep_frame
  refine Entails.trans ?_ (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb3)
    (sepConj_mono_right (reallocStackFullSep rb0 (rb0.sp - 80#64)) (sepConj_mono_right (ptsTo newPtr .full bs)
      (sepConj_mono_right (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length))
        (sepConj_mono hblk_intro (Entails.trans (sepConj_mono hg'_sep Entails.rfl) hheap_intro)))))))
  unfold reallocStackFullSep; dsimp only [sp']; sep_frame

theorem step_realloc_mremap_join_3b8_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hnewReq_rb0 : rb0.x1.toNat = newReq) (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      Pure.ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - newReq)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4); let pEndNew := newPtr + BitVec.ofNat 64 newReq
    let newRemSlack := ((newLen - 20) - 16 * off) - newReq
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRestAt vg γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  unfold reallocGrowRetPostAt
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact step_realloc_mremap_join_3b8_p_at hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
    hnew_pg haddr_min haddr_pg haddr_va hcap_new HeapStatePred.shiftMono_true trivial
    hb_phys hb_slots hnewReq_rb0 hf2 hx20_2 hw24

theorem step_realloc_mremap_join_3b8_p {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP_mono : P.ShiftMono)
    (hP_next : P (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hnewReq_rb0 : rb0.x1.toNat = newReq) (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      Pure.ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - newReq)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4); let pEndNew := newPtr + BitVec.ofNat 64 newReq
    let newRemSlack := ((newLen - 20) - 16 * off) - newReq
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRest γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocGrowGenRetPost (MallocngHeapP P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  simpa only [mremapCommitRestAt_gib64, MallocngHeapPAt_gib64] using
    step_realloc_mremap_join_3b8_p_at (vg := .gib64) hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63
      hact_byte hnew_pg haddr_min haddr_pg haddr_va hcap_new hP_mono hP_next
      hb_phys hb_slots hnewReq_rb0 hf2 hx20_2 hw24

theorem step_realloc_mremap_join_3b8 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hnewReq_rb0 : rb0.x1.toNat = newReq) (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      Pure.ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - newReq)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4); let pEndNew := newPtr + BitVec.ofNat 64 newReq
    let newRemSlack := ((newLen - 20) - 16 * off) - newReq
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRest γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  unfold reallocGrowRetPost
  rw [← MallocngHeapP_true_fn_eq γ pl]
  exact step_realloc_mremap_join_3b8_p hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
    hnew_pg haddr_min haddr_pg haddr_va hcap_new HeapStatePred.shiftMono_true trivial
    hb_phys hb_slots hnewReq_rb0 hf2 hx20_2 hw24

end VerifiedLibraries.Mallocng

end
