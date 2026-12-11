/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.IR.WP
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.SimdLib
import ProofLib.VDec.Extract.MonadicSound
import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Extract.RWArray
import ProofLib.Sep.Tactics

/-!
# NEON SIMD VDec Regression Tests (`ProofLib.Testing.VDec.NeonSimdVDecTests`)

Kernel-checked regression tests exercising NEON SIMD support across `ProofLib.VDec`:
1. `VDec.IR.WP` / `Focus` / `Tactics` (`wpOps_storeD`, `wpOps_storeD_uninit`, `ir_steps` on
   `.loadD`, `.storeD`, `.loadQ`, `.storeQ`, `.loadPairQ`, `.storePairQ`, `.loadVecN`, `.storeVecN`).
2. `VDec.IR.SimdLib` simp bridges, lane laws, and algebraic identities across all 8 evaluator families.
3. `VDec.Extract.MonadicSound` / `MonadicBridge` (`mprog_load`, `mprog_store`, `mprog_storeD_u64`
   on 32-byte, `N`-byte, `storePairQ`, `storeVecN`, and `storeD` operations).
4. `VDec.Extract.RWArray` (`readOptU128`/`writeOptU128`, cross-width `u64`/`u128`, and 16B/32B/`N`B
   region dispatch).
-/

set_option autoImplicit false

namespace VDec.Testing.NeonSimd

open Arm64 AtomSep VDec.IR VDec.Extract VDec.Extract.RWArray

/-! ## 1. `IR/WP`, `IR/Focus`, and `ir_steps` NEON Load/Store Tests -/

section IrNeonMemTests

/-- Direct `wpOps_storeD` and `wpOps_storeD_uninit` stepping on 8-byte initialized and
    uninitialized buffers. -/
theorem wpOps_storeD_direct_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p1 p2 : BitVec 64) (oldBs : List (BitVec 8)) (hlen : oldBs.length = 8) (v : BitVec 128) :
    wpOps callees ab [.storeD 2 0, .storeD 1 0] [.v128 v, .i64 p2, .i64 p1]
      (ptsTo p1 .full oldBs ∗ ptsToUninit p2 8)
      (fun _ P => P ⊢ ptsTo p1 .full (Arm64.leBytes64 (v.truncate 64)) ∗
        ptsTo p2 .full (Arm64.leBytes64 (v.truncate 64))) := by
  refine wpOps_storeD hlen Entails.rfl ?_
  refine wpOps_storeD_uninit (by sep_perm) ?_
  refine wpOps.nil ?_; simp only [Val.as64, Val.as128]; sep_perm

/-- `ir_steps` on `.loadD` (over `ptsToU64` and 8-byte `ptsTo`) and `.storeD` (over `ptsToU64`,
    8-byte `ptsTo`, and `ptsToUninit 8`). -/
theorem ir_steps_loadD_storeD_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p1 p2 p3 : BitVec 64) (v1 : BitVec 64) (bs2 : List (BitVec 8)) (hlen2 : bs2.length = 8) :
    wpOps callees ab [.loadD 2, .loadD 2, .storeD 4 0, .storeD 3 1, .storeD 2 0]
      [.i64 p3, .i64 p2, .i64 p1]
      (ptsToU64 p1 .full v1 ∗ ptsTo p2 .full bs2 ∗ ptsToUninit p3 8)
      (fun _ P => let w2 := Arm64.word64OfBytesLE bs2 0
        P ⊢ ptsToU64 p1 .full w2 ∗ ptsTo p2 .full (Arm64.leBytes64 v1) ∗
          ptsTo p3 .full (Arm64.leBytes64 w2)) := by
  ir_steps; sep_perm

/-- `ir_steps` on `.loadQ` and `.storeQ` over adjacent `ptsToU64` pairs. -/
theorem ir_steps_loadQ_storeQ_u64_pair_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (pSrc pDst : BitVec 64) (lo hi oldLo oldHi : BitVec 64) :
    wpOps callees ab [.loadQ 1, .storeQ 1 0] [.i64 pDst, .i64 pSrc]
      (ptsToU64 pSrc .full lo ∗ ptsToU64 (pSrc + 8#64) .full hi ∗
       ptsToU64 pDst .full oldLo ∗ ptsToU64 (pDst + 8#64) .full oldHi)
      (fun _ P =>
        P ⊢ ptsToU64 pSrc .full lo ∗ ptsToU64 (pSrc + 8#64) .full hi ∗
          ptsToU64 pDst .full lo ∗ ptsToU64 (pDst + 8#64) .full hi) := by
  ir_steps
  have hlo : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  have hhi : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  rw [hlo, hhi]; sep_perm

/-- `ir_steps` on `.loadPairQ` and `.storePairQ` over adjacent `ptsToU128` pairs, single 32-byte
    initialized `ptsTo`, and mixed `ptsTo`/`ptsToUninit 16` pairs. -/
theorem ir_steps_loadPairQ_storePairQ_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (pSrc pDst32 pMix1 pMix2 : BitVec 64) (v1 v2 : BitVec 128) (bs32 bs16a bs16b : List (BitVec 8))
    (h32 : bs32.length = 32) (h16a : bs16a.length = 16) (h16b : bs16b.length = 16) :
    wpOps callees ab
      [.loadPairQ 3, .loadPairQ 4, .storePairQ 7 2 3, .storePairQ 6 0 1,
       .storePairQ 5 2 3, .storePairQ 4 2 3]
      [.i64 pMix2, .i64 pMix1, .i64 pDst32, .i64 pSrc]
      (ptsToU128 pSrc .full v1 ∗ ptsToU128 (pSrc + 16#64) .full v2 ∗ ptsTo pDst32 .full bs32 ∗
       ptsTo pMix1 .full bs16a ∗ ptsToUninit (pMix1 + 16#64) 16 ∗
       ptsToUninit pMix2 16 ∗ ptsTo (pMix2 + 16#64) .full bs16b)
      (fun _ P =>
        let w1 := Arm64.word128OfBytesLE (bs32.take 16) 0
        let w2 := Arm64.word128OfBytesLE (bs32.drop 16) 0
        P ⊢ ptsToU128 pSrc .full v2 ∗ ptsToU128 (pSrc + 16#64) .full v1 ∗
          ptsTo pDst32 .full (Arm64.leBytes128 w2) ∗
          ptsTo (pDst32 + 16#64) .full (Arm64.leBytes128 w1) ∗
          ptsTo pMix1 .full (Arm64.leBytes128 v2) ∗ ptsTo (pMix1 + 16#64) .full (Arm64.leBytes128 v1) ∗
          ptsTo pMix2 .full (Arm64.leBytes128 v2) ∗ ptsTo (pMix2 + 16#64) .full (Arm64.leBytes128 v1)) := by
  ir_steps; sep_perm

/-- `ir_steps` on `.loadVecN` (`q = true, n = 2`) and `.storeVecN` over initialized `ptsTo` and
    `ptsToUninit`. -/
theorem ir_steps_loadVecN_storeVecN_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (pSrc pInit pUninit : BitVec 64) (bsSrc bsInit : List (BitVec 8))
    (hSrc : bsSrc.length = 32) (hInit : bsInit.length = 32) :
    wpOps callees ab [.loadVecN true 2 2, .storeVecN true 3 [1, 0], .storeVecN true 2 [1, 0]]
      [.i64 pUninit, .i64 pInit, .i64 pSrc]
      (ptsTo pSrc .full bsSrc ∗ ptsTo pInit .full bsInit ∗ ptsToUninit pUninit 32)
      (fun _ P =>
        let v1 := Arm64.word128OfBytesLE bsSrc 0; let v2 := Arm64.word128OfBytesLE bsSrc 16
        P ⊢ ptsTo pSrc .full bsSrc ∗
          ptsTo pInit .full (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2) ∗
          ptsTo pUninit .full (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2)) := by
  ir_steps; simp only [↓reduceIte]; sep_perm

end IrNeonMemTests

/-! ## 2. `IR/SimdLib` 128-Bit NEON Simp & Lane/Algebraic Law Tests -/

section SimdLibTests

/-- `evalSimdThreeSameVal` bitwise simp/identities (`eor`/`orr`/`and`/`bic`/`bsl`) and arithmetic
    bridges (`add`/`sub`/`mul`/`mla`/`sqdmulh`/`sqrdmulh`) with lane extraction. -/
theorem simd_threeSame_test (a b c : BitVec 128) (i : Nat) (hi : i < 4) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 a b c = a ^^^ b ∧
    evalSimdThreeSameVal true false 0b10#2 0b00011#5 a b c = a ||| b ∧
    evalSimdThreeSameVal true false 0b00#2 0b00011#5 a b c = a &&& b ∧
    evalSimdThreeSameVal true false 0b01#2 0b00011#5 a b c = a &&& ~~~b ∧
    evalSimdThreeSameVal true true 0b01#2 0b00011#5 a b c = (a &&& c) ||| (b &&& ~~~c) ∧
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 a a c = 0#128 ∧
    evalSimdThreeSameVal true false 0b01#2 0b00011#5 a a c = 0#128 ∧
    AtomSep.Pure.lane32 (evalSimdThreeSameVal true false 0b10#2 0b10000#5 a b c) i =
      AtomSep.Pure.lane32 a i + AtomSep.Pure.lane32 b i ∧
    AtomSep.Pure.lane32 (evalSimdThreeSameVal true true 0b10#2 0b10000#5 a b c) i =
      AtomSep.Pure.lane32 a i - AtomSep.Pure.lane32 b i ∧
    AtomSep.Pure.lane32 (evalSimdThreeSameVal true false 0b10#2 0b10011#5 a b c) i =
      AtomSep.Pure.lane32 a i * AtomSep.Pure.lane32 b i ∧
    evalSimdThreeSameVal true false 0b10#2 0b10010#5 a b c = AtomSep.Pure.simdMla32 c a b ∧
    evalSimdThreeSameVal true false 0b10#2 0b10110#5 a b c = AtomSep.Pure.simdSqdmulh32 a b ∧
    evalSimdThreeSameVal true true 0b10#2 0b10110#5 a b c = AtomSep.Pure.simdSqrdmulh32 a b := by
  refine ⟨by simp, by simp, by simp, by simp, by simp,
    evalSimdThreeSameVal_eor_self a c, evalSimdThreeSameVal_bic_self a c,
    by simp [hi], by simp [hi], by simp [hi], by simp, by simp, by simp⟩

/-- `evalSimdImmShiftVal`: `shl`/`ushr`/`sshr`/`sli`/`sri`/`shrn`/`sshll`/`ushll` + shift-by-0. -/
theorem simd_immShift_test (vn vd : BitVec 128) (i : Nat) (hi : i < 4) :
    evalSimdImmShiftVal true false 4#4 3#3 0b01010#5 vn vd = AtomSep.Pure.simdShl32 vn 3 ∧
    evalSimdImmShiftVal true false 4#4 0#3 0b01010#5 vn vd = vn ∧
    evalSimdImmShiftVal true true 7#4 5#3 0b00000#5 vn vd = AtomSep.Pure.simdUshr32 vn 3 ∧
    evalSimdImmShiftVal true false 7#4 5#3 0b00000#5 vn vd = AtomSep.Pure.simdSshr32 vn 3 ∧
    evalSimdImmShiftVal true true 4#4 0#3 0b01010#5 vn vd = vn ∧
    AtomSep.Pure.lane32 (evalSimdImmShiftVal true true 4#4 2#3 0b01010#5 vn vd) i =
      (AtomSep.Pure.lane32 vd i &&& ~~~(BitVec.allOnes 32 <<< 2)) ||| (AtomSep.Pure.lane32 vn i <<< 2) ∧
    AtomSep.Pure.lane32 (evalSimdImmShiftVal true true 7#4 6#3 0b01000#5 vn vd) i =
      (AtomSep.Pure.lane32 vd i &&& ~~~(BitVec.allOnes 32 >>> 2)) ||| (AtomSep.Pure.lane32 vn i >>> 2) ∧
    evalSimdImmShiftVal false false 3#4 4#3 0b10000#5 vn vd = AtomSep.Pure.simdShrn16 vn 4 ∧
    AtomSep.Pure.lane32 (evalSimdImmShiftVal false false 2#4 1#3 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane16 vn i).signExtend 32 <<< 1 ∧
    AtomSep.Pure.lane32 (evalSimdImmShiftVal true true 2#4 1#3 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane16 vn (i + 4)).zeroExtend 32 <<< 1 := by
  refine ⟨?_, by simp, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using evalSimdImmShiftVal_shl_4s (immh := 4#4) (by decide) (by decide) 3#3 vn vd
  · simpa using evalSimdImmShiftVal_ushr_4s (immh := 7#4) (by decide) (by decide) 5#3 vn vd
  · simpa using evalSimdImmShiftVal_sshr_4s (immh := 7#4) (by decide) (by decide) 5#3 vn vd
  · simpa [hi] using lane32_evalSimdImmShiftVal_sli true (immh := 4#4) (by decide) (by decide) 2#3 vn vd hi
  · simpa [hi] using lane32_evalSimdImmShiftVal_sri true (immh := 7#4) (by decide) (by decide) 6#3 vn vd hi
  · simpa using evalSimdImmShiftVal_shrn_4h (immh := 3#4) (by decide) (by decide) 4#3 vn vd
  · simpa using lane32_evalSimdImmShiftVal_sshll_4s false (immh := 2#4) (by decide) (by decide) 1#3 vn vd hi
  · simpa using lane32_evalSimdImmShiftVal_ushll_4s true (immh := 2#4) (by decide) (by decide) 1#3 vn vd hi

/-- `evalSimdInsDupVecVal`, `evalSimdInsDupGprVal`, and `getSimdLane`/`setSimdLane` round-trips. -/
theorem simd_insDup_lane_test (src vd : BitVec 128) (i : Nat) (hi : i < 4) :
    evalSimdInsDupVecVal true false 0b01100#5 0b0011#4 src vd = setSimdLane vd 32 1 src ∧
    AtomSep.Pure.lane32 (evalSimdInsDupVecVal true false 0b00100#5 0b0001#4 src vd) i = src.truncate 32 ∧
    evalSimdInsDupGprVal 0b01100#5 0b0111#4 vd = (AtomSep.Pure.lane32 vd 1).zeroExtend 64 ∧
    getSimdLane (setSimdLane vd 32 1 src) 32 1 = src &&& ((1#128 <<< 32) - 1#128) ∧
    getSimdLane (setSimdLane vd 32 1 src) 32 2 = getSimdLane vd 32 2 ∧
    setSimdLane vd 32 1 (getSimdLane vd 32 1) = vd := by
  refine ⟨by simp [simdInsDupEsize, simdInsDupDstIdx], ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hi] using lane32_evalSimdInsDupVecVal_dup_gpr true (imm5 := 0b00100#5) (by decide) src vd hi
  · simpa [simdInsDupDstIdx, simdInsDupEsize] using
      evalSimdInsDupGprVal_umov_32 (imm5 := 0b01100#5) (by decide) vd
  · exact getSimdLane_setSimdLane_same (esize := 32) (i := 1) (by decide) (by decide) vd src
  · exact getSimdLane_setSimdLane_ne (esize := 32) (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (by decide) vd src
  · exact setSimdLane_getSimdLane (esize := 32) (i := 1) (by decide) (by decide) vd

/-- `evalSimdPermuteVal` (`uzp1`/`uzp2`/`trn1`/`trn2`/`zip1`/`zip2` round-trips) and
    `evalSimdExtVal` (`imm4 = 0` + self-extract rotation). -/
theorem simd_permute_ext_test (u v : BitVec 128) (imm4 : BitVec 4) :
    VDec.IR.evalSimdPermuteVal true 0b10#2 0b010#3
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b010#3 u v)
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b110#3 u v) = u ∧
    VDec.IR.evalSimdPermuteVal true 0b10#2 0b001#3
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b011#3 u v)
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b111#3 u v) = u ∧
    VDec.IR.evalSimdPermuteVal true 0b10#2 0b111#3
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b001#3 u v)
      (VDec.IR.evalSimdPermuteVal true 0b10#2 0b101#3 u v) = v ∧
    evalSimdExtVal true 0#4 u v = u ∧
    evalSimdExtVal true imm4 u u = u.rotateRight (imm4.toNat * 8) := by
  exact ⟨by simp, by simp, by simp, evalSimdExtVal_true_zero u v,
    evalSimdExtVal_true_self_eq_rotateRight imm4 u⟩

/-- `evalSimdTblVal` (in-bounds and out-of-bounds `tbl`/`tbx`) and `evalSimdModImmRmwVal`
    (`orr`/`bic`). -/
theorem simd_tbl_modImmRmw_test (t0 t1 t2 t3 idxV vd : BitVec 128)
    (immb : BitVec 3) (rn : BitVec 5) (i : Nat) (hi : i < 16)
    (hin : (AtomSep.Pure.lane8 idxV i).toNat < 16)
    (j : Nat) (hj : j < 16) (hoob : 16 ≤ (AtomSep.Pure.lane8 idxV j).toNat) :
    VDec.IR.evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbl1 t0 idxV ∧
    VDec.IR.evalSimdTblVal true 0#2 true t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbx1 vd t0 idxV ∧
    AtomSep.Pure.lane8 (VDec.IR.evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd) i =
      AtomSep.Pure.lane8 t0 ((AtomSep.Pure.lane8 idxV i).toNat % 16) ∧
    AtomSep.Pure.lane8 (VDec.IR.evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd) j = 0#8 ∧
    AtomSep.Pure.lane8 (VDec.IR.evalSimdTblVal true 0#2 true t0 t1 t2 t3 idxV vd) j =
      AtomSep.Pure.lane8 vd j ∧
    (let immOrr := advSimdExpandImm false ((0b00010#5 : BitVec 5).extractLsb' 1 4) (immb ++ rn)
     evalSimdModImmRmwVal true false immb 0b00010#5 rn vd = vd ||| (immOrr ++ immOrr)) ∧
    (let immBic := advSimdExpandImm true ((0b00010#5 : BitVec 5).extractLsb' 1 4) (immb ++ rn)
     evalSimdModImmRmwVal true true immb 0b00010#5 rn vd = vd &&& ~~~(immBic ++ immBic)) := by
  have hdiv : (AtomSep.Pure.lane8 idxV i).toNat / 16 = 0 := Nat.div_eq_of_lt hin
  have hoob' : ¬ (AtomSep.Pure.lane8 idxV j).toNat < 16 := Nat.not_lt.mpr hoob
  refine ⟨evalSimdTblVal_tbl1_16b t0 t1 t2 t3 idxV vd,
    evalSimdTblVal_tbx1_16b t0 t1 t2 t3 idxV vd, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hi, hin, hdiv] using lane8_evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd hi
  · simpa [hj, hoob'] using lane8_evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd hj
  · simpa [hj, hoob'] using lane8_evalSimdTblVal true 0#2 true t0 t1 t2 t3 idxV vd hj
  · exact evalSimdModImmRmwVal_orr_q immb (opc := 0b00010#5) (by decide) rn vd
  · exact evalSimdModImmRmwVal_bic_q immb (opc := 0b00010#5) (by decide) rn vd

/-- `evalSimdTwoRegMiscVal` (`not`/`rev64`/`rev32`/`rev16`/`neg`/`abs`/`cnt`/`xtn`) and
    `Arm64.evalSimdThreeDiff` (`smull`/`umull`/`smlal`/`umlal`). -/
theorem simd_twoRegMisc_threeDiff_test (vd vn vm : BitVec 128) (i : Nat) (hi : i < 4) :
    evalSimdTwoRegMiscVal true true 0b00#2 0b00101#5 vn vd = ~~~vn ∧
    evalSimdTwoRegMiscVal true false 0b10#2 0b00000#5 vn vd = AtomSep.Pure.simdRev64_32 vn ∧
    evalSimdTwoRegMiscVal true true 0b00#2 0b00000#5
      (evalSimdTwoRegMiscVal true true 0b00#2 0b00000#5 vn vd) vd = vn ∧
    evalSimdTwoRegMiscVal true false 0b00#2 0b00001#5
      (evalSimdTwoRegMiscVal true false 0b00#2 0b00001#5 vn vd) vd = vn ∧
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal true true 0b10#2 0b01011#5 vn vd) i =
      -AtomSep.Pure.lane32 vn i ∧
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal true false 0b10#2 0b01011#5 vn vd) i =
      (if (AtomSep.Pure.lane32 vn i).msb then -AtomSep.Pure.lane32 vn i else AtomSep.Pure.lane32 vn i) ∧
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal true false 0b00#2 0b00101#5 vn vd) i =
      BitVec.ofNat 8 ((List.range 8).countP (fun b => (AtomSep.Pure.lane8 vn i).getLsbD b)) ∧
    evalSimdTwoRegMiscVal false false 0b01#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn16 vn ∧
    AtomSep.Pure.lane32 (evalSimdThreeDiff false false 0b01#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane16 vn i).signExtend 32 * (AtomSep.Pure.lane16 vm i).signExtend 32 ∧
    AtomSep.Pure.lane32 (evalSimdThreeDiff true true 0b01#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane16 vn (i + 4)).zeroExtend 32 * (AtomSep.Pure.lane16 vm (i + 4)).zeroExtend 32 ∧
    AtomSep.Pure.lane32 (evalSimdThreeDiff false false 0b01#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i +
        (AtomSep.Pure.lane16 vn i).signExtend 32 * (AtomSep.Pure.lane16 vm i).signExtend 32 ∧
    AtomSep.Pure.lane32 (evalSimdThreeDiff true true 0b01#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i +
        (AtomSep.Pure.lane16 vn (i + 4)).zeroExtend 32 * (AtomSep.Pure.lane16 vm (i + 4)).zeroExtend 32 := by
  have hi16 : i < 16 := by omega
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · simpa [hi] using lane32_evalSimdTwoRegMiscVal_neg true vn vd hi
  · simpa [hi] using lane32_evalSimdTwoRegMiscVal_abs true vn vd hi
  · simpa [hi16] using lane8_evalSimdTwoRegMiscVal_cnt true vn vd hi16
  · simpa using lane32_evalSimdThreeDiff_smull false vd vn vm hi
  · simpa using lane32_evalSimdThreeDiff_umull true vd vn vm hi
  · simpa using lane32_evalSimdThreeDiff_smlal false vd vn vm hi
  · simpa using lane32_evalSimdThreeDiff_umlal true vd vn vm hi

end SimdLibTests

/-! ## 3. `Extract/MonadicSound` & `MonadicBridge` (`mprog_load` / `mprog_store`) Tests -/

section MonadicNeonTests

/-- `mprog_load` on `readMem32` across 32-byte `ptsTo`, `ptsToU128` pair, 16-byte `ptsTo` pair,
    and read-only `ro` region. -/
theorem mprog_load_readMem32_test (callees : CalleeEnv) (p32 pU128 pPair pRo : BitVec 64)
    (bs32 bs16a bs16b roBs : List (BitVec 8)) (v1 v2 : BitVec 128)
    (h32 : bs32.length = 32) (h16a : bs16a.length = 16) (h16b : bs16b.length = 16)
    (hRo : roBs.length = 32) :
    MProgOk callees [(pRo, .full, roBs)] (fun _ => ⌜False⌝)
      (do let a ← MProg.load32 p32; let b ← MProg.load32 pU128
          let c ← MProg.load32 pPair; let d ← MProg.load32 pRo; MProg.ret (a, b, c, d))
      []
      (ptsTo p32 .full bs32 ∗ ptsToU128 pU128 .full v1 ∗ ptsToU128 (pU128 + 16#64) .full v2 ∗
       ptsTo pPair .full bs16a ∗ ptsTo (pPair + 16#64) .full bs16b)
      (fun res _ =>
        ⌜res = (bs32, Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2,
          bs16a ++ bs16b, AtomSep.Pure.readSlice roBs (pRo - pRo).toNat 32)⌝ ∗
        ptsTo pRo .full roBs ∗ ptsTo p32 .full bs32 ∗
        ptsToU128 pU128 .full v1 ∗ ptsToU128 (pU128 + 16#64) .full v2 ∗
        ptsTo pPair .full bs16a ∗ ptsTo (pPair + 16#64) .full bs16b)
      none := by
  mprog_load; mprog_load; mprog_load; mprog_load
  refine MProgOk.ret ?_; simp only [rwRegionsOwn, regionsOwn]
  exact Entails.trans (pure_sepConj_intro_left trivial (by sep_perm)) (bupd_intro _)

/-- `mprog_load` on `readMemN` across both `ptsTo` and read-only `ro` regions. -/
theorem mprog_load_readMemN_test (callees : CalleeEnv) (pBuf pRo : BitVec 64)
    (bs roBs : List (BitVec 8)) (hBuf : bs.length = 48) (hRo : roBs.length = 48) :
    MProgOk callees [(pRo, .full, roBs)] (fun _ => ⌜False⌝)
      (do let a ← MProg.loadN pBuf 48; let b ← MProg.loadN pRo 48; MProg.ret (a, b))
      [] (ptsTo pBuf .full bs)
      (fun res _ =>
        ⌜res = (bs, AtomSep.Pure.readSlice roBs (pRo - pRo).toNat 48)⌝ ∗
        ptsTo pRo .full roBs ∗ ptsTo pBuf .full bs)
      none := by
  mprog_load; mprog_load
  refine MProgOk.ret ?_; simp only [rwRegionsOwn, regionsOwn]
  exact Entails.trans (pure_sepConj_intro_left trivial (by sep_perm)) (bupd_intro _)

/-- `mprog_store` on `storePairQ` (`leBytes128 v1 ++ leBytes128 v2` onto `ptsToU128` pair and
    `ptsToUninit 32`), `storeVecN` (`encodeVecN true [v1, v2]` onto `ptsToU128` pair and
    `ptsToUninit 32`), and `storeD` (via both `mprog_store` and `mprog_storeD_u64`). -/
theorem mprog_store_neon_test (callees : CalleeEnv) (pPair pPairU pVec pVecU pD1 pD2 : BitVec 64)
    (o1 o2 o3 o4 v1 v2 : BitVec 128) (od1 od2 : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do MProg.store pPair (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2)
          MProg.store pPairU (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2)
          MProg.store pVec (encodeVecN true [.v128 v1, .v128 v2])
          MProg.store pVecU (encodeVecN true [.v128 v1, .v128 v2])
          MProg.store pD1 (Arm64.leBytes64 (v1.truncate 64))
          MProg.store pD2 (Arm64.leBytes64 (v2.truncate 64)))
      []
      (ptsToU128 pPair .full o1 ∗ ptsToU128 (pPair + 16#64) .full o2 ∗ ptsToUninit pPairU 32 ∗
       ptsToU128 pVec .full o3 ∗ ptsToU128 (pVec + 16#64) .full o4 ∗ ptsToUninit pVecU 32 ∗
       ptsToU64 pD1 .full od1 ∗ ptsToU64 pD2 .full od2)
      (fun _ _ =>
        ptsToU128 pPair .full v1 ∗ ptsToU128 (pPair + 16#64) .full v2 ∗
        ptsToU128 pPairU .full v1 ∗ ptsToU128 (pPairU + 16#64) .full v2 ∗
        ptsToU128 pVec .full v1 ∗ ptsToU128 (pVec + 16#64) .full v2 ∗
        ptsToU128 pVecU .full v1 ∗ ptsToU128 (pVecU + 16#64) .full v2 ∗
        ptsToU64 pD1 .full (v1.truncate 64) ∗ ptsToU64 pD2 .full (v2.truncate 64))
      none := by
  mprog_store; mprog_store; mprog_store; mprog_store; mprog_store
  dsimp only [MProg.store]
  refine mprog_storeD_u64 (addr := pD2) (v := v2) (oldV := od2) (by sep_perm) ?_
  refine MProgOk.ret ?_; simp only [rwRegionsOwn, regionsOwn]
  exact Entails.trans (by sep_perm) (bupd_intro _)

end MonadicNeonTests

/-! ## 4. `Extract/RWArray` `u128` & 16B/32B/`N`B Dispatch Tests -/

section RWArrayNeonTests

/-- `readOptU128`/`writeOptU128` (`_same`, `_disjoint`, `_idx_ne`) and cross-width `u64`/`u128`
    preservation. -/
theorem rwarray_u128_algebra_test (obs : List (Option (BitVec 8))) (hlen : 64 ≤ obs.length)
    (v1 v2 : BitVec 128) (w : BitVec 64) :
    let obs1 := writeOptU128 obs 0 v1
    let obs2 := writeOptU128 obs1 16 v2
    let obs3 := writeOptU64 obs2 32 w
    readOptU128 obs1 0 = some v1 ∧
    readOptU128 obs2 0 = some v1 ∧
    readOptU128 (writeOptU128 obs (16 * 1) v2) (16 * 0) = readOptU128 obs (16 * 0) ∧
    readOptU64 (writeOptU128 obs 0 v1) 32 = readOptU64 obs 32 ∧
    readOptU128 obs3 16 = some v2 := by
  intro obs1 obs2 obs3
  have hlen1 : obs1.length = obs.length := writeOptU128_length (by omega)
  have hlen2 : obs2.length = obs.length := by
    simpa [hlen1] using writeOptU128_length (obs := obs1) (off := 16) (v := v2) (by omega)
  have hr1 : readOptU128 obs1 0 = some v1 := readOptU128_writeOptU128_same (by omega)
  have hr2 : readOptU128 obs2 16 = some v2 := readOptU128_writeOptU128_same (by omega)
  refine ⟨hr1, ?_, ?_, ?_, ?_⟩
  · rw [readOptU128_writeOptU128_disjoint (by omega) (by omega)]; exact hr1
  · exact readOptU128_writeOptU128_idx_ne (i := 1) (j := 0) (by omega) (by decide)
  · exact readOptU64_writeOptU128_disjoint (by omega) (by omega)
  · rw [readOptU128_writeOptU64_disjoint (by omega) (by omega)]; exact hr2

/-- `writeRWRegions_hit_u128_head`, `readStateMem16_hit_u128_head`,
    `readStateMem32_hit_u128_pair_head`, `readStateMemN_hit_head`, and
    `readRWRegions{16,32,N}_hit_1`. -/
theorem rwarray_neon_dispatch_test (ro : List ReadRegion)
    (b0 b1 : BitVec 64) (obs0 obs1 : List (Option (BitVec 8)))
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hbnd1 : 32 ≤ obs1.length) (v1 v2 : BitVec 128) :
    let obs1' := writeOptU128 (writeOptU128 obs1 0 v1) 16 v2
    let bs32 := Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2
    writeRWRegions [(b1, obs1)] (b1 + 0#64) (Arm64.leBytes128 v1) =
      some [(b1, writeOptU128 obs1 0 v1)] ∧
    readStateMem16 ro [(b1, obs1')] (b1 + 0#64) = some (Arm64.leBytes128 v1) ∧
    readStateMem32 ro [(b1, obs1')] (b1 + 0#64) = some bs32 ∧
    readStateMemN ro [(b1, obs1')] (b1 + 0#64) 32 = some bs32 ∧
    readRWRegions16 [(b0, obs0), (b1, obs1')] (b1 + 0#64) = .hit (Arm64.leBytes128 v1) ∧
    readRWRegions32 [(b0, obs0), (b1, obs1')] (b1 + 0#64) = .hit bs32 ∧
    readRWRegionsN [(b0, obs0), (b1, obs1')] (b1 + 0#64) 32 = .hit bs32 := by
  intro obs1' bs32
  have hlenA : (writeOptU128 obs1 0 v1).length = obs1.length := writeOptU128_length (by omega)
  have hlenB : obs1'.length = obs1.length := by
    simpa [hlenA] using writeOptU128_length (obs := writeOptU128 obs1 0 v1) (off := 16) (v := v2)
      (by omega)
  have h01' : NoOvl b0 obs0.length b1 obs1'.length := by rwa [hlenB]
  have hr1 : readOptU128 obs1' 0 = some v1 := by
    rw [readOptU128_writeOptU128_disjoint (by omega) (by omega)]
    exact readOptU128_writeOptU128_same (by omega)
  have hr2 : readOptU128 obs1' 16 = some v2 := readOptU128_writeOptU128_same (by omega)
  have hb16 : readOptBytes (readOptSlice obs1' 0 16) = some (Arm64.leBytes128 v1) :=
    readOptBytes_of_readOptU128 (by omega) hr1
  have hb16_2 : readOptBytes (readOptSlice obs1' 16 16) = some (Arm64.leBytes128 v2) :=
    readOptBytes_of_readOptU128 (by omega) hr2
  have hb32 : readOptBytes (readOptSlice obs1' 0 32) = some bs32 := by
    have hsplit : readOptSlice obs1' 0 32 = readOptSlice obs1' 0 16 ++ readOptSlice obs1' 16 16 := by
      simpa using readOptSlice_add obs1' 0 16 16
    rw [hsplit]; exact readOptBytes_append hb16 hb16_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact writeRWRegions_hit_u128_head (off := 0) (by decide) (by omega)
  · exact readStateMem16_hit_u128_head ro (off := 0) (by decide) (by omega) hr1
  · exact readStateMem32_hit_u128_pair_head ro (off := 0) (by decide) (by omega) hr1 hr2
  · exact readStateMemN_hit_head ro (off := 0) (by decide) (by omega) hb32
  · exact readRWRegions16_hit_1 (off := 0) h01' (by omega) hb16
  · exact readRWRegions32_hit_1 (off := 0) h01' (by omega) hb32
  · exact readRWRegionsN_hit_1 (off := 0) h01' (by decide) (by omega) hb32

end RWArrayNeonTests

-- Strict 3-axiom pins on headline regression theorems.
/--
info: '_private.ProofLib.Testing.VDec.NeonSimdVDecTests.0.VDec.Testing.NeonSimd.ir_steps_loadPairQ_storePairQ_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ir_steps_loadPairQ_storePairQ_test

/--
info: '_private.ProofLib.Testing.VDec.NeonSimdVDecTests.0.VDec.Testing.NeonSimd.simd_threeSame_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms simd_threeSame_test

/--
info: '_private.ProofLib.Testing.VDec.NeonSimdVDecTests.0.VDec.Testing.NeonSimd.mprog_store_neon_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mprog_store_neon_test

/--
info: '_private.ProofLib.Testing.VDec.NeonSimdVDecTests.0.VDec.Testing.NeonSimd.rwarray_neon_dispatch_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rwarray_neon_dispatch_test

end VDec.Testing.NeonSimd
