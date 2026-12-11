/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
meta import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemmoveBase
meta import VerifiedLibraries.MuslRust.Proofs.Leaves.MemmoveBase
meta import ProofLib.SymExec.Stepper

/-!
# `memmove` (`MuslRust` AArch64 `src/string/memmove.c` Proof)

Proves `memmoveAtom` (`296` bytes, tail-calling `memcpy` at `+0x68` when `(src - n) - dst <=u -2n`,
and otherwise running forward or backward 8-byte aligned word + byte copy loops) against:
- `memmoveSpec` (disjoint buffers from `Contracts.lean`, unconditionally for any `dq : Dfrac`),
- `memmoveUninitNeSpec` / `memmoveUninitSpec` (destination `ptsToUninit`),
- `memmoveInBufSpec` (overlapping or non-overlapping slices within a single `ptsTo base .full bufBs`,
  used by `RustStd` `BufReader`, `BufWriter`/`LineWriter`, `Vec`, and `BTreeMap`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.MemcpyTac
open VerifiedLibraries.MuslRust.MemmoveTac

local syntax (name := memmoveStoreInbufToTac)
  "memmove_store_inbuf_to " num ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max : tactic

@[local tactic memmoveStoreInbufToTac]
private meta def evalMemmoveStoreInbufTo : Lean.Elab.Tactic.Tactic
  | `(tactic| memmove_store_inbuf_to $offStx:num $offSliceStx:term $targetStx:term $haddrStx:term $htargetStx:term) =>
    Lean.Elab.Tactic.withMainContext do
      let off := offStx.getNat
      let offSliceExpr ← Lean.Elab.Tactic.elabTermEnsuringType offSliceStx (Lean.mkConst ``Nat)
      let targetExpr ← Lean.Elab.Tactic.elabTerm targetStx none
      let g :: restGoals ← Lean.Elab.Tactic.getUnsolvedGoals | Lean.Elab.Tactic.throwNoGoalsToBeSolved
      let (w, sideGoals, contGoal) ← AtomSep.SymExecImpl.withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _) ← parseMemmoveGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemmoveAt off
        let hSp ← AtomSep.SymExecImpl.proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, bsLen, _pcNorm, _rbNorm, hWrite) ←
            AtomSep.SymExecImpl.evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | Lean.throwError "memmove_store_inbuf_to: evalMemWrite? failed at {off}"
        let (sgs, cg) ← applyMemcpyThm g ``step_memmove_store_inbuf
          #[(`off, Lean.mkNatLit off), (`offSlice, offSliceExpr), (`inst, instExpr),
            (`targetBs, targetExpr),
            (`hpc, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
        return (bsLen, sgs, cg)
      closeMemmoveSideGoals w haddrStx (some htargetStx) sideGoals contGoal restGoals
  | _ => Lean.Elab.throwUnsupportedSyntax

/-! ## 1. In-Buffer Forward & Backward Loop Execution (`+0x38 .. +0x124`) -/

private theorem fwd_writeSlice_len {bufBs : List (BitVec 8)} {dstOff srcOff k n : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length) (hk : k ≤ n) :
    (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k)).length =
      bufBs.length :=
  AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)

private theorem bwd_writeSlice_len {bufBs : List (BitVec 8)} {dstOff srcOff n rem : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length) (hrem : rem ≤ n) :
    (AtomSep.Pure.writeSlice bufBs (dstOff + rem)
      (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem))).length = bufBs.length :=
  AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)

private theorem fwd_store1_target {bufBs : List (BitVec 8)} {dstOff srcOff n : Nat} (k : Nat)
    (hle : dstOff ≤ srcOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hkw : k + 1 ≤ n) :
    AtomSep.Pure.writeSlice (FwdBufBs bufBs dstOff srcOff k) (dstOff + k)
      [(((AtomSep.Pure.readSlice (FwdBufBs bufBs dstOff srcOff k) (srcOff + k) 1).getD 0 0#8).zeroExtend 64).truncate 8] =
    FwdBufBs bufBs dstOff srcOff (k + 1) := by
  have hlen : (FwdBufBs bufBs dstOff srcOff k).length = bufBs.length :=
    AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)
  rw [encode_b8_zext (by rw [hlen]; omega)]
  unfold FwdBufBs
  rw [fwd_read_eq hle hdst hsrc hkw]
  exact fwd_write_step hdst hsrc hkw

private theorem fwd_store8_target {bufBs : List (BitVec 8)} {dstOff srcOff n : Nat} (k : Nat)
    (hle : dstOff ≤ srcOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hkw : k + 8 ≤ n) :
    AtomSep.Pure.writeSlice (FwdBufBs bufBs dstOff srcOff k) (dstOff + k)
      (Arm64.leBytes64 (Arm64.word64OfBytesLE
        (AtomSep.Pure.readSlice (FwdBufBs bufBs dstOff srcOff k) (srcOff + k) 8) 0)) =
    FwdBufBs bufBs dstOff srcOff (k + 8) := by
  have hlen : (FwdBufBs bufBs dstOff srcOff k).length = bufBs.length :=
    AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)
  rw [encode_x64_readSlice (by rw [hlen]; omega)]
  unfold FwdBufBs
  rw [fwd_read_eq hle hdst hsrc hkw]
  exact fwd_write_step hdst hsrc hkw

private theorem bwd_store1_target {bufBs : List (BitVec 8)} {dstOff srcOff n : Nat} (rem : Nat)
    (hle : srcOff ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hrem : rem + 1 ≤ n) :
    AtomSep.Pure.writeSlice (BwdBufBs bufBs dstOff srcOff n (rem + 1)) (dstOff + rem)
      [(((AtomSep.Pure.readSlice (BwdBufBs bufBs dstOff srcOff n (rem + 1)) (srcOff + rem) 1).getD 0 0#8).zeroExtend 64).truncate 8] =
    BwdBufBs bufBs dstOff srcOff n rem := by
  have hlen : (BwdBufBs bufBs dstOff srcOff n (rem + 1)).length = bufBs.length :=
    AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)
  rw [encode_b8_zext (by rw [hlen]; omega)]
  have hrd := bwd_read_eq (w := 1) hle hdst hsrc hrem (by omega)
  have hwr := bwd_write_step (w := 1) hdst hsrc hrem (by omega)
  simp only [Nat.add_sub_cancel] at hrd hwr
  unfold BwdBufBs
  rw [hrd]
  exact hwr

private theorem bwd_store8_target {bufBs : List (BitVec 8)} {dstOff srcOff n : Nat} (r0 r1 : Nat)
    (hle : srcOff ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hr1 : r1 ≤ n) (hw : 8 ≤ r1) (hr0 : r1 - 8 = r0) :
    AtomSep.Pure.writeSlice (BwdBufBs bufBs dstOff srcOff n r1) (dstOff + r0)
      (Arm64.leBytes64 (Arm64.word64OfBytesLE
        (AtomSep.Pure.readSlice (BwdBufBs bufBs dstOff srcOff n r1) (srcOff + r0) 8) 0)) =
    BwdBufBs bufBs dstOff srcOff n r0 := by
  subst hr0
  have hlen : (BwdBufBs bufBs dstOff srcOff n r1).length = bufBs.length :=
    AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)
  rw [encode_x64_readSlice (by rw [hlen]; omega)]
  unfold BwdBufBs
  rw [bwd_read_eq (w := 8) hle hdst hsrc hr1 hw]
  exact bwd_write_step (w := 8) hdst hsrc hr1 hw

private theorem memmove_ret_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {outBs : List (BitVec 8)} {cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (_hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x120)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        StackBelow rb0.sp cap ∗ ptsTo base .full outBs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full outBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  sym_steps 1
  sym_ret

private theorem memmove_fwd_tail_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (tailLeft kBase idx : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : dstOff ≤ srcOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hsum : kBase + idx + tailLeft = n)
    (hx1 : rb.x1 = BitVec.ofNat 64 idx)
    (hx2 : rb.x2 = base + BitVec.ofNat 64 (dstOff + kBase))
    (hx3 : rb.x3 = BitVec.ofNat 64 (idx + tailLeft))
    (hx4 : rb.x4 = base + BitVec.ofNat 64 (srcOff + kBase))
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xa4)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (FwdBufBs bufBs dstOff srcOff (kBase + idx)) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction tailLeft generalizing idx rb with
  | zero =>
    sym_steps 1
    sym_branch heq
    · have hk_eq : kBase + idx = n := by omega
      rw [hk_eq]
      unfold FwdBufBs
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          StackBelow rb0.sp cap ∗
          ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)))
        (by sep_cancel) ?_
      apply memmove_ret_inbuf rb0
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hx31 : rb.x3 = rb.x1 := by rw [hx3, hx1, Nat.add_zero]
      simp [hx31] at heq
  | succ tailLeft ih =>
    sym_steps 1
    sym_branch heq
    · exfalso
      have hne : rb.x3 ≠ rb.x1 := by
        rw [hx3, hx1]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show idx + (tailLeft + 1) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)] at ht
        omega
      exact hne (by simpa using heq)
    · have hbuf_len := fwd_writeSlice_len hdst_bound hsrc_bound (k := kBase + idx) (by omega)
      memmove_load 0xac (srcOff + (kBase + idx)) 1
        (by rw [hx4, hx1, AtomSep.atomAddr_add_off_add, Nat.add_assoc])
      memmove_store_inbuf_to 0xb0 (dstOff + (kBase + idx))
        (FwdBufBs bufBs dstOff srcOff (kBase + idx + 1))
        (by rw [hx2, hx1, AtomSep.atomAddr_add_off_add, Nat.add_assoc])
        (fwd_store1_target (kBase + idx) hle hdst_bound hsrc_bound (by omega))
      sym_steps 2
      rw [show (kBase + idx) + 1 = kBase + (idx + 1) by omega]
      apply ih (idx + 1) (by omega)
      · change rb.x1 + 1#64 = BitVec.ofNat 64 (idx + 1)
        rw [hx1, ← BitVec.ofNat_add]
      · exact hx2
      · rw [hx3, show idx + (tailLeft + 1) = (idx + 1) + tailLeft by omega]
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_fwd_words_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (wordsLeft k wIdx rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : dstOff ≤ srcOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hrem_eq : k + rem = n)
    (hw_sum : wIdx + wordsLeft = rem / 8)
    (hx0 : rb.x0 = BitVec.ofNat 64 rem)
    (hx1 : rb.x1 = base + BitVec.ofNat 64 (dstOff + k))
    (hx3 : rb.x3 = BitVec.ofNat 64 (rem / 8))
    (hx4 : rb.x4 = base + BitVec.ofNat 64 (srcOff + k))
    (hx5 : rb.x5 = BitVec.ofNat 64 (wIdx * 8))
    (hx6 : rb.x6 = BitVec.ofNat 64 ((rem / 8) * 8))
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x84)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (FwdBufBs bufBs dstOff srcOff (k + wIdx * 8)) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction wordsLeft generalizing wIdx rb with
  | zero =>
    sym_steps 1
    sym_branch hne
    · exfalso
      have hx56 : rb.x5 = rb.x6 := by rw [hx5, hx6, show wIdx = rem / 8 by omega]
      simp [hx56] at hne
    · sym_steps 5
      have hw_eq : wIdx = rem / 8 := by omega
      have hrem_lt : rem < 2 ^ 64 := by omega
      have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      rw [← Nat.add_zero (k + wIdx * 8)]
      apply memmove_fwd_tail_inbuf (rem % 8) (k + wIdx * 8) 0 rb0
        hle hdst_bound hsrc_bound hn_lt (by rw [Nat.add_zero, hw_eq]; omega)
      · rfl
      · change rb.x1 + rb.x5 = base + BitVec.ofNat 64 (dstOff + (k + wIdx * 8))
        rw [hx1, hx5, AtomSep.atomAddr_add_off_add, Nat.add_assoc]
      · change rb.x0 - (rb.x3 <<< 3) = BitVec.ofNat 64 (0 + rem % 8)
        rw [hx0, hx3, sub_lsl3_div8_eq hrem_lt, Nat.zero_add]
      · change rb.x4 + rb.x5 = base + BitVec.ofNat 64 (srcOff + (k + wIdx * 8))
        rw [hx4, hx5, AtomSep.atomAddr_add_off_add, Nat.add_assoc]
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ wordsLeft ih =>
    sym_steps 1
    sym_branch hne
    · have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      have hbuf_len := fwd_writeSlice_len hdst_bound hsrc_bound (k := k + wIdx * 8) (by omega)
      memmove_load 0x78 (srcOff + (k + wIdx * 8)) 8
        (by rw [hx4, hx5, AtomSep.atomAddr_add_off_add, Nat.add_assoc])
      memmove_store_inbuf_to 0x7c (dstOff + (k + wIdx * 8))
        (FwdBufBs bufBs dstOff srcOff (k + wIdx * 8 + 8))
        (by rw [hx1, hx5, AtomSep.atomAddr_add_off_add, Nat.add_assoc])
        (fwd_store8_target (k + wIdx * 8) hle hdst_bound hsrc_bound (by omega))
      sym_steps 1
      rw [show (k + wIdx * 8) + 8 = k + (wIdx + 1) * 8 by omega]
      apply ih (wIdx + 1) (by omega)
      · exact hx0
      · exact hx1
      · exact hx3
      · exact hx4
      · change rb.x5 + 8#64 = BitVec.ofNat 64 ((wIdx + 1) * 8)
        rw [hx5, ← BitVec.ofNat_add, show wIdx * 8 + 8 = (wIdx + 1) * 8 by omega]
      · exact hx6
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      have hne56 : rb.x5 ≠ rb.x6 := by
        rw [hx5, hx6]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show wIdx * 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (rem / 8) * 8 < 2 ^ 64 by omega)] at ht
        omega
      exact hne56 (by simpa using hne)

private theorem memmove_fwd_head_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (rem k : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : dstOff ≤ srcOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hrem_eq : k + rem = n)
    (hx1 : rb.x1 = base + BitVec.ofNat 64 (dstOff + k))
    (hx2 : rb.x2 = base + BitVec.ofNat 64 (srcOff + n))
    (hx3 : rb.x3 = base + BitVec.ofNat 64 (srcOff + n))
    (hx4 : rb.x4 = base + BitVec.ofNat 64 (srcOff + k))
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x48)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (FwdBufBs bufBs dstOff srcOff k) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing k rb with
  | zero =>
    sym_steps 2
    sym_branch halign
    · sym_steps 3
      have hk_eq : k = n := by omega
      rw [← Nat.add_zero k]
      apply memmove_fwd_words_inbuf 0 k 0 0 rb0 hle hdst_bound hsrc_bound hn_lt hrem_eq rfl
      · change rb.x2 - rb.x4 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]
      · exact hx1
      · change (rb.x2 - rb.x4) >>> 3 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]; rfl
      · exact hx4
      · exact eq_of_beq halign
      · change (rb.x2 - rb.x4) &&& 0xfffffffffffffff8#64 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]; rfl
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_steps 1
      sym_branch hdone
      · have hk_eq : k = n := by omega
        rw [hk_eq]
        unfold FwdBufBs
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            StackBelow rb0.sp cap ∗
            ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)))
          (by sep_cancel) ?_
        apply memmove_ret_inbuf rb0
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exfalso
        have hx43 : rb.x4 = rb.x3 := by rw [hx4, hx3, show k = n by omega]
        simp [hx43] at hdone
  | succ rem ih =>
    sym_steps 2
    sym_branch halign
    · sym_steps 3
      have hrem_lt : rem + 1 < 2 ^ 64 := by omega
      have hx0_eq : rb.x2 - rb.x4 = BitVec.ofNat 64 (rem + 1) := by
        rw [hx2, hx4, sub_add_ofNat_eq base (by omega),
            show (srcOff + n) - (srcOff + k) = rem + 1 by omega]
      rw [← Nat.add_zero k]
      apply memmove_fwd_words_inbuf ((rem + 1) / 8) k 0 (rem + 1) rb0
        hle hdst_bound hsrc_bound hn_lt hrem_eq (Nat.zero_add _)
      · exact hx0_eq
      · exact hx1
      · change (rb.x2 - rb.x4) >>> 3 = BitVec.ofNat 64 ((rem + 1) / 8)
        rw [hx0_eq, lsr3_ofNat_eq hrem_lt]
      · exact hx4
      · exact eq_of_beq halign
      · change (rb.x2 - rb.x4) &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (((rem + 1) / 8) * 8)
        rw [hx0_eq, and_not7_ofNat_eq hrem_lt]
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_steps 1
      sym_branch hdone
      · exfalso
        have hne43 : rb.x4 ≠ rb.x3 := by
          rw [hx4, hx3, ← AtomSep.atomAddr_add_off_add base srcOff k,
              ← AtomSep.atomAddr_add_off_add base srcOff n]
          intro h
          have hk_eq := (add_ofNat_eq_iff (base + BitVec.ofNat 64 srcOff) (by omega) hn_lt).mp h
          omega
        exact hne43 (by simpa using hdone)
      · have hbuf_len := fwd_writeSlice_len hdst_bound hsrc_bound (k := k) (by omega)
        memmove_load 0x5c (srcOff + k) 1 hx4
        memmove_store_inbuf_to 0x60 (dstOff + k)
          (FwdBufBs bufBs dstOff srcOff (k + 1))
          hx1
          (fwd_store1_target k hle hdst_bound hsrc_bound (by omega))
        sym_steps 1
        apply ih (k + 1) (by omega)
        · change rb.x1 + 1#64 = base + BitVec.ofNat 64 (dstOff + (k + 1))
          rw [hx1, AtomSep.atomAddr_add_off_add, Nat.add_assoc]
        · exact hx2
        · exact hx3
        · change rb.x4 + 1#64 = base + BitVec.ofNat 64 (srcOff + (k + 1))
          rw [hx4, AtomSep.atomAddr_add_off_add, Nat.add_assoc]
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_fwd_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : dstOff ≤ srcOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hx0 : rb.x0 = base + BitVec.ofNat 64 dstOff)
    (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hx3 : rb.x3 = BitVec.ofNat 64 n)
    (hx4 : rb.x4 = base + BitVec.ofNat 64 srcOff)
    (hx5 : rb.x5 = (base + BitVec.ofNat 64 srcOff) - BitVec.ofNat 64 n)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x38)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full bufBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  conv => arg 3; rw [← fwdBufBs_zero bufBs dstOff srcOff]
  sym_branch hmisalign
  · sym_steps 2
    apply memmove_fwd_tail_inbuf n 0 0 rb0 hle hdst_bound hsrc_bound hn_lt (Nat.zero_add _)
    · rfl
    · change rb.x0 = base + BitVec.ofNat 64 (dstOff + 0); rw [hx0, Nat.add_zero]
    · change rb.x3 = BitVec.ofNat 64 (0 + n); rw [hx3, Nat.zero_add]
    · change rb.x4 = base + BitVec.ofNat 64 (srcOff + 0); rw [hx4, Nat.add_zero]
    · exact hx7
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps 3
    apply memmove_fwd_head_inbuf n 0 rb0 hle hdst_bound hsrc_bound hn_lt (Nat.zero_add _)
    · change rb.x0 = base + BitVec.ofNat 64 (dstOff + 0); rw [hx0, Nat.add_zero]
    · change rb.x5 + (rb.x2 <<< 1) = base + BitVec.ofNat 64 (srcOff + n)
      rw [hx5, hx2, memmove_src_end, AtomSep.atomAddr_add_off_add]
    · change rb.x4 + rb.x3 = base + BitVec.ofNat 64 (srcOff + n)
      rw [hx4, hx3, AtomSep.atomAddr_add_off_add]
    · change rb.x4 = base + BitVec.ofNat 64 (srcOff + 0); rw [hx4, Nat.add_zero]
    · exact hx7
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_bwd_bytes_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : srcOff ≤ dstOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hrem_le : rem ≤ n)
    (hx3 : rb.x3 = BitVec.ofNat 64 rem)
    (hx4 : rb.x4 = base + BitVec.ofNat 64 srcOff)
    (hx7 : rb.x7 = base + BitVec.ofNat 64 dstOff)
    (hx7_0 : rb0.x0 = base + BitVec.ofNat 64 dstOff)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xc0)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (BwdBufBs bufBs dstOff srcOff n rem) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing rb with
  | zero =>
    sym_branch hzero
    · rw [bwdBufBs_zero]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          StackBelow rb0.sp cap ∗
          ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)))
        (by sep_cancel) ?_
      apply memmove_ret_inbuf rb0
      · exact hx7.trans hx7_0.symm
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso; rw [hx3] at hzero; cases hzero
  | succ rem ih =>
    sym_branch hzero
    · exfalso
      have h0 : rb.x3 = 0#64 := eq_of_beq hzero
      have ht := congrArg BitVec.toNat (hx3.symm.trans h0)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega)] at ht
      omega
    · sym_steps 1
      have hx3' : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [bv64_ofNat_sub (show 1 ≤ rem + 1 by omega), Nat.add_sub_cancel]
      have hbuf_len := bwd_writeSlice_len hdst_bound hsrc_bound hrem_le
      memmove_load 0xc8 (srcOff + rem) 1
        (by rw [hx4, hx3, hx3', AtomSep.atomAddr_add_off_add])
      memmove_store_inbuf_to 0xcc (dstOff + rem)
        (BwdBufBs bufBs dstOff srcOff n rem)
        (by rw [hx7, hx3, hx3', AtomSep.atomAddr_add_off_add])
        (bwd_store1_target rem hle hdst_bound hsrc_bound hrem_le)
      sym_steps 1
      apply ih (by omega)
      · change rb.x3 - 1#64 = BitVec.ofNat 64 rem; rw [hx3, hx3']
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_bwd_words_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (words remOrig : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : srcOff ≤ dstOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hrem_le : remOrig ≤ n)
    (hw_le : remOrig % 8 + words * 8 ≤ remOrig)
    (hx1 : rb.x1 = BitVec.ofNat 64 (remOrig % 8 + words * 8))
    (hx2 : rb.x2 = BitVec.ofNat 64 (remOrig % 8))
    (hx3 : rb.x3 = BitVec.ofNat 64 remOrig)
    (hx4 : rb.x4 = base + BitVec.ofNat 64 srcOff)
    (hx7 : rb.x7 = base + BitVec.ofNat 64 dstOff)
    (hx7_0 : rb0.x0 = base + BitVec.ofNat 64 dstOff)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x10c)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (BwdBufBs bufBs dstOff srcOff n (remOrig % 8 + words * 8)) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction words generalizing rb with
  | zero =>
    sym_steps 2
    sym_branch hne
    · exfalso
      have hx12 : rb.x1 = rb.x2 := by rw [hx1, hx2, Nat.zero_mul, Nat.add_zero]
      simp [hx12] at hne
    · sym_steps 2
      rw [Nat.zero_mul, Nat.add_zero]
      apply memmove_bwd_bytes_inbuf (remOrig % 8) rb0
        hle hdst_bound hsrc_bound hn_lt (by omega)
      · change rb.x3 &&& 7#64 = BitVec.ofNat 64 (remOrig % 8)
        rw [hx3, and_7_ofNat_eq]
      · exact hx4
      · exact hx7
      · exact hx7_0
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ words ih =>
    sym_steps 2
    sym_branch hne
    · have hx1' : BitVec.ofNat 64 (remOrig % 8 + (words + 1) * 8) - 8#64 =
          BitVec.ofNat 64 (remOrig % 8 + words * 8) := by
        rw [bv64_ofNat_sub (by omega),
            show remOrig % 8 + (words + 1) * 8 - 8 = remOrig % 8 + words * 8 by omega]
      have hbuf_len := bwd_writeSlice_len hdst_bound hsrc_bound
        (rem := remOrig % 8 + (words + 1) * 8) (by omega)
      memmove_load 0x104 (srcOff + (remOrig % 8 + words * 8)) 8
        (by rw [hx4, hx1, hx1', AtomSep.atomAddr_add_off_add])
      memmove_store_inbuf_to 0x108 (dstOff + (remOrig % 8 + words * 8))
        (BwdBufBs bufBs dstOff srcOff n (remOrig % 8 + words * 8))
        (by rw [hx7, hx1, hx1', AtomSep.atomAddr_add_off_add])
        (bwd_store8_target (remOrig % 8 + words * 8) (remOrig % 8 + (words + 1) * 8)
          hle hdst_bound hsrc_bound (by omega) (by omega) (by omega))
      apply ih (by omega)
      · change rb.x1 - 8#64 = BitVec.ofNat 64 (remOrig % 8 + words * 8)
        rw [hx1, hx1']
      · exact hx2
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hne12 : rb.x1 ≠ rb.x2 := by
        rw [hx1, hx2]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show remOrig % 8 + (words + 1) * 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show remOrig % 8 < 2 ^ 64 by omega)] at ht
        omega
      exact hne12 (by simpa using hne)

private theorem memmove_bwd_tail_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : srcOff ≤ dstOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hrem_le : rem ≤ n)
    (hx3 : rb.x3 = BitVec.ofNat 64 rem)
    (hx4 : rb.x4 = base + BitVec.ofNat 64 srcOff)
    (hx7 : rb.x7 = base + BitVec.ofNat 64 dstOff)
    (hx7_0 : rb0.x0 = base + BitVec.ofNat 64 dstOff)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xd4)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full (BwdBufBs bufBs dstOff srcOff n rem) ∗
        StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing rb with
  | zero =>
    sym_steps 3
    sym_branch halign
    · sym_steps 3
      apply memmove_bwd_words_inbuf 0 0 rb0 hle hdst_bound hsrc_bound hn_lt hrem_le (by omega)
      · exact hx3
      · change rb.x3 &&& 7#64 = 0#64; rw [hx3]; rfl
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx7_0
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_branch hzero
      · rw [bwdBufBs_zero]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            StackBelow rb0.sp cap ∗
            ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)))
          (by sep_cancel) ?_
        apply memmove_ret_inbuf rb0
        · exact hx7.trans hx7_0.symm
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exfalso; rw [hx3] at hzero; cases hzero
  | succ rem ih =>
    sym_steps 3
    sym_branch halign
    · sym_steps 3
      have hdecomp : (rem + 1) % 8 + ((rem + 1) / 8) * 8 = rem + 1 := by omega
      rw [← hdecomp]
      apply memmove_bwd_words_inbuf ((rem + 1) / 8) (rem + 1) rb0
        hle hdst_bound hsrc_bound hn_lt hrem_le (by omega)
      · change rb.x3 = _; rw [hx3, hdecomp]
      · change rb.x3 &&& 7#64 = _; rw [hx3, and_7_ofNat_eq]
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx7_0
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_branch hzero
      · exfalso
        have h0 : rb.x3 = 0#64 := eq_of_beq hzero
        have ht := congrArg BitVec.toNat (hx3.symm.trans h0)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega)] at ht
        omega
      · have hx2' : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
          rw [bv64_ofNat_sub (show 1 ≤ rem + 1 by omega), Nat.add_sub_cancel]
        have hbuf_len := bwd_writeSlice_len hdst_bound hsrc_bound hrem_le
        memmove_load 0xe8 (srcOff + rem) 1
          (by rw [hx4, hx3, hx2', AtomSep.atomAddr_add_off_add])
        sym_steps 1
        memmove_store_inbuf_to 0xf0 (dstOff + rem)
          (BwdBufBs bufBs dstOff srcOff n rem)
          (by simp only [hx7, hx3, BitVec.ofNat_add, BitVec.add_sub_cancel, AtomSep.atomAddr_add_off_add])
          (bwd_store1_target rem hle hdst_bound hsrc_bound hrem_le)
        sym_steps 1
        apply ih (by omega)
        · change rb.x3 - 1#64 = BitVec.ofNat 64 rem; rw [hx3, hx2']
        · exact hx4
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_bwd_inbuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {base : BitVec 64} {bufBs : List (BitVec 8)} {dstOff srcOff n cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hle : srcOff ≤ dstOff)
    (hdst_bound : dstOff + n ≤ bufBs.length)
    (hsrc_bound : srcOff + n ≤ bufBs.length)
    (hn_lt : n < 2 ^ 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 n)
    (hx4 : rb.x4 = base + BitVec.ofNat 64 srcOff)
    (hx7 : rb.x7 = base + BitVec.ofNat 64 dstOff)
    (hx7_0 : rb0.x0 = base + BitVec.ofNat 64 dstOff)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xbc)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full bufBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ∗
          ⌜rb'.x0 = rb0.x0⌝)) := by
  conv => arg 3; rw [← bwdBufBs_full bufBs dstOff srcOff n]
  sym_branch halign
  · apply memmove_bwd_tail_inbuf n rb0 hle hdst_bound hsrc_bound hn_lt (Nat.le_refl _)
    · exact hx3
    · exact hx4
    · exact hx7
    · exact hx7_0
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply memmove_bwd_bytes_inbuf n rb0 hle hdst_bound hsrc_bound hn_lt (Nat.le_refl _)
    · exact hx3
    · exact hx4
    · exact hx7
    · exact hx7_0
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `memmove` Specifications & `@[fn_spec "memmove"]` Theorems -/

#derive_abi_frames memmoveUninitSpec
#derive_abi_frames memmoveSpec

/-- Disjoint `memmove(dst, src, n)` into `ptsToUninit dst n` with `dst ≠ src ∨ n = 0`
    (`stackNeed := 0`). -/
def memmoveUninitNeSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧
      (rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0) ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memmoveUninitNeSpec

/-- Overlapping or non-overlapping `memmove(base + dstOff, base + srcOff, n)` inside a
    single mutable buffer `ptsTo base .full bufBs` (`stackNeed := 0`). -/
def memmoveInBufSpec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo base .full bufBs
  post := fun rb rb' =>
    ptsTo base .full
      (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memmoveInBufSpec

/-- `memmoveAtom` satisfies `memmoveUninitNeSpec dq srcBs`. -/
theorem memmove_uninit_ne_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitNeSpec dq srcBs) := by
  have _ := hndef_memcpy
  intro rb cap hsp hcap
  dsimp only [memmoveUninitNeSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧
      (rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0) ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hne_or_z, hdst_bound, hsrc_bound⟩
  have hn_lt : srcBs.length < 2 ^ 64 := by rw [hlen]; exact rb.x2.isLt
  have hx2_eq : rb.x2 = BitVec.ofNat 64 srcBs.length := by
    rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  sym_steps 4
  sym_branch heq
  · have hz : srcBs.length = 0 := by
      have hx01 : rb.x0 = rb.x1 := by simpa using heq
      rcases hne_or_z with hne | hz
      · exact False.elim (hne hx01)
      · rw [hlen]; exact hz
    have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero hz
    subst hnil
    conv => arg 3; simp only [← hlen, List.length_nil, ptsToUninit_zero]
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
        StackBelow rb.sp cap ∗ ptsTo rb.x0 .full [] ∗ ptsTo rb.x1 dq [])
      (by simp only [ptsTo_nil]; sep_cancel) ?_
    apply memmove_ret_disj rb
    · rfl
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps 4
    sym_branch hls
    · sym_call (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
    · sym_steps 3
      sym_branch hhs
      · rw [← hlen]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            ptsToUninit rb.x0 srcBs.length ∗ ptsTo rb.x1 dq srcBs ∗ StackBelow rb.sp cap)
          (by sep_cancel) ?_
        apply memmove_bwd_disj rb hn_lt (by rw [hlen]; exact hdst_bound)
        · exact hx2_eq
        · rfl
        · rfl
        · rfl
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [← hlen]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            ptsToUninit rb.x0 srcBs.length ∗ ptsTo rb.x1 dq srcBs ∗ StackBelow rb.sp cap)
          (by sep_cancel) ?_
        apply memmove_fwd_disj rb hn_lt (by rw [hlen]; exact hdst_bound)
        · rfl
        · exact hx2_eq
        · exact hx2_eq
        · rfl
        · change rb.x1 - rb.x2 = rb.x1 - BitVec.ofNat 64 srcBs.length; rw [← hx2_eq]
        · rfl
        · rfl
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `memmoveAtom` satisfies `memmoveUninitSpec dq srcBs` whenever non-empty `ptsTo _ dq _`
    is disjoint from `ptsToUninit` at the same address. -/
theorem memmove_uninit_atom_ok_of_disjoint (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hdisj : ∀ addr (bs : List (BitVec 8)) (n : Nat),
      0 < bs.length → 0 < n → (ptsTo addr dq bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitSpec dq srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memmoveUninitSpec, memcpyUninitSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hdst_bound, hsrc_bound⟩
  by_cases hne_or_z : rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0
  · refine Reaches.mono_pre
      (P' := (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ (memmoveUninitNeSpec dq srcBs).pre rb)
      ?_ (memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy
            rb cap hsp hcap)
    dsimp only [memmoveUninitNeSpec]
    sep_frame
  · have heq : rb.x0 = rb.x1 := Classical.not_not.mp (not_or.mp hne_or_z).1
    have hpos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero (not_or.mp hne_or_z).2
    have hfalse :
        ((CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜srcBs.length = rb.x2.toNat ∧
              rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
              rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs)) ⊢ ⌜False⌝ := by
      rw [heq]
      refine Entails.trans ?_ (hdisj rb.x1 srcBs rb.x2.toNat (by omega) hpos)
      sep_cancel
    exact Reaches.assert_pure hfalse False.elim

/-- `memmoveAtom` satisfies `memmoveSpec dq dstBs srcBs` (from `Contracts.lean`). -/
theorem memmove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveSpec dq dstBs srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memmoveSpec, memcpySpec]
  apply Reaches.assert_pure
    (φ := dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hdst_len, hsrc_len, hdst_bound, hsrc_bound⟩
  by_cases hne_or_z : rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0
  · refine Reaches.bupd_left
      (Q := (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜srcBs.length = rb.x2.toNat ∧
            (rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0) ∧
            rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs))
      (by
        rw [← hdst_len]
        sep_frame
        refine ⟨by omega, ?_, by rw [hdst_len]; exact hdst_bound, by rw [hdst_len]; exact hsrc_bound⟩
        rcases hne_or_z with hne | hz
        · exact Or.inl hne
        · exact Or.inr (List.eq_nil_of_length_eq_zero (by omega)))
      (memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy
        rb cap hsp hcap)
  · have heq : rb.x0 = rb.x1 := Classical.not_not.mp (not_or.mp hne_or_z).1
    have hpos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero (not_or.mp hne_or_z).2
    have hfalse :
        ((CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
              rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs)) ⊢ ⌜False⌝ := by
      rw [heq]
      refine Entails.trans ?_
        (ptsTo_disjoint_full (addr := rb.x1) (dq := dq) (bs1 := dstBs) (bs2 := srcBs)
          (by omega) (by omega))
      sep_cancel
    exact Reaches.assert_pure hfalse False.elim

private theorem ptsTo_split3 (addr : BitVec 64) {b1 b2 b3 : List (BitVec 8)}
    (h : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    ptsTo addr .full (b1 ++ b2 ++ b3) =
      (ptsTo addr .full b1 ∗
        ptsTo (addr + BitVec.ofNat 64 b1.length) .full b2 ∗
        ptsTo (addr + BitVec.ofNat 64 (b1.length + b2.length)) .full b3) := by
  rw [List.append_assoc, ptsTo_append (by rw [List.length_append]; omega),
      ptsTo_append (by omega), AtomSep.atomAddr_add_off_add]

private theorem addr_off_len_bound {base : BitVec 64} {off n bufLen : Nat}
    (hn_pos : 0 < n) (hoff : off + n ≤ bufLen) (hbase : base.toNat + bufLen ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  let M := 2 ^ 64
  have hbaseM : base.toNat + bufLen ≤ M := hbase
  have hoff_lt : off < M := by omega
  have hsum_lt : base.toNat + off < M := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (base.toNat + off % M) % M + n ≤ M
  rw [Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum_lt]
  omega

private theorem ptsTo_writeSlice_split_lt (base : BitVec 64) (bufBs midBs : List (BitVec 8))
    {dstOff srcOff n : Nat} (hdisj : dstOff + n ≤ srcOff) (hsrc : srcOff + n ≤ bufBs.length)
    (hmid : midBs.length = n) (hlen : bufBs.length ≤ 2 ^ 64) :
    ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff midBs) =
      (ptsTo base .full (bufBs.take dstOff) ∗
        ptsTo (base + BitVec.ofNat 64 dstOff) .full midBs ∗
        (ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full
          (AtomSep.Pure.readSlice bufBs (dstOff + n) (srcOff - (dstOff + n))) ∗
          ptsTo (base + BitVec.ofNat 64 srcOff) .full (AtomSep.Pure.readSlice bufBs srcOff n) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full (bufBs.drop (srcOff + n)))) := by
  have htake : (bufBs.take dstOff).length = dstOff := List.length_take_of_le (by omega)
  have hdrop : (bufBs.drop (dstOff + n)).length = bufBs.length - (dstOff + n) := List.length_drop
  have hm : (AtomSep.Pure.readSlice bufBs (dstOff + n) (srcOff - (dstOff + n))).length =
      srcOff - (dstOff + n) := AtomSep.Pure.readSlice_length (by omega)
  have hs : (AtomSep.Pure.readSlice bufBs srcOff n).length = n := AtomSep.Pure.readSlice_length hsrc
  have ht : (bufBs.drop (srcOff + n)).length = bufBs.length - (srcOff + n) := List.length_drop
  unfold AtomSep.Pure.writeSlice
  rw [hmid, ptsTo_split3 base (by rw [htake, hmid, hdrop]; omega), htake, hmid]
  congr 2; congr 1
  rw [drop_split_slice n hdisj,
      ptsTo_split3 (base + BitVec.ofNat 64 (dstOff + n)) (by rw [hm, hs, ht]; omega),
      AtomSep.atomAddr_add_off_add, AtomSep.atomAddr_add_off_add, hm, hs,
      show dstOff + n + (srcOff - (dstOff + n)) = srcOff by omega,
      show dstOff + n + (srcOff - (dstOff + n) + n) = srcOff + n by omega]

private theorem ptsTo_writeSlice_split_gt (base : BitVec 64) (bufBs midBs : List (BitVec 8))
    {dstOff srcOff n : Nat} (hdisj : srcOff + n ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hmid : midBs.length = n) (hlen : bufBs.length ≤ 2 ^ 64) :
    ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff midBs) =
      ((ptsTo base .full (bufBs.take srcOff) ∗
          ptsTo (base + BitVec.ofNat 64 srcOff) .full (AtomSep.Pure.readSlice bufBs srcOff n) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full
            (AtomSep.Pure.readSlice bufBs (srcOff + n) (dstOff - (srcOff + n)))) ∗
        ptsTo (base + BitVec.ofNat 64 dstOff) .full midBs ∗
        ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (bufBs.drop (dstOff + n))) := by
  have htake_d : (bufBs.take dstOff).length = dstOff := List.length_take_of_le (by omega)
  have htake_s : (bufBs.take srcOff).length = srcOff := List.length_take_of_le (by omega)
  have hs : (AtomSep.Pure.readSlice bufBs srcOff n).length = n :=
    AtomSep.Pure.readSlice_length (by omega)
  have hm : (AtomSep.Pure.readSlice bufBs (srcOff + n) (dstOff - (srcOff + n))).length =
      dstOff - (srcOff + n) := AtomSep.Pure.readSlice_length (by omega)
  have ht : (bufBs.drop (dstOff + n)).length = bufBs.length - (dstOff + n) := List.length_drop
  unfold AtomSep.Pure.writeSlice
  rw [hmid, ptsTo_split3 base (by rw [htake_d, hmid, ht]; omega), htake_d, hmid]
  congr 1
  rw [take_split_slice hdisj (by omega),
      ptsTo_split3 base (by rw [htake_s, hs, hm]; omega), htake_s, hs]

/-- `memmoveAtom` satisfies `memmoveInBufSpec base bufBs dstOff srcOff`. -/
theorem memmove_in_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveInBufSpec base bufBs dstOff srcOff) := by
  intro rb cap hsp hcap
  dsimp only [memmoveInBufSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hx0, hx1, hdst_bound, hsrc_bound, hn_lt63, hbase_bound⟩
  by_cases hn0 : rb.x2.toNat = 0
  · have hcall := AbiCallOk.frame (ptsTo base .full bufBs)
      (memmove_uninit_ne_atom_ok onExit pl .full [] hsym_memcpy hndef_memcpy hven_memcpy)
      rb cap hsp hcap
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [AbiSpec.frame, memmoveUninitNeSpec]
      rw [hn0, ptsToUninit_zero, ptsTo_nil]
      sep_frame
    · intro pc'
      dsimp only [AbiSpec.frame, memmoveUninitNeSpec]
      rw [hn0, readSlice_zero, writeSlice_nil, ptsTo_nil]
      apply sepConj_mono_right
      apply sepExists_mono
      intro rb'
      sep_frame
  · have hn_pos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero hn0
    have hn_lt : rb.x2.toNat < 2 ^ 64 := by omega
    have hdst_lt : dstOff < 2 ^ 64 := by omega
    have hsrc_lt : srcOff < 2 ^ 64 := by omega
    have hx2_eq : rb.x2 = BitVec.ofNat 64 rb.x2.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases hdisj1 : dstOff + rb.x2.toNat ≤ srcOff
    · let dstSlice := AtomSep.Pure.readSlice bufBs dstOff rb.x2.toNat
      let srcSlice := AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat
      let R := ptsTo base .full (bufBs.take dstOff) ∗
        ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
          (AtomSep.Pure.readSlice bufBs (dstOff + rb.x2.toNat) (srcOff - (dstOff + rb.x2.toNat))) ∗
        ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full (bufBs.drop (srcOff + rb.x2.toNat))
      have hdst_len : dstSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hdst_bound
      have hsrc_len : srcSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hsrc_bound
      have hhd_dst := addr_off_len_bound hn_pos hdst_bound hbase_bound
      have hhd_src := addr_off_len_bound hn_pos hsrc_bound hbase_bound
      have hpre_eq : ptsTo base .full bufBs =
          (ptsTo base .full (bufBs.take dstOff) ∗
            ptsTo (base + BitVec.ofNat 64 dstOff) .full dstSlice ∗
            (ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
              (AtomSep.Pure.readSlice bufBs (dstOff + rb.x2.toNat) (srcOff - (dstOff + rb.x2.toNat))) ∗
              ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗
              ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
                (bufBs.drop (srcOff + rb.x2.toNat)))) := by
        conv => lhs; rw [← Pure.writeSlice_readSlice_self hdst_bound]
        exact ptsTo_writeSlice_split_lt base bufBs dstSlice hdisj1 hsrc_bound hdst_len (by omega)
      have hcall := AbiCallOk.frame R
        (memmove_atom_ok onExit pl .full dstSlice srcSlice hsym_memcpy hndef_memcpy hven_memcpy)
        rb cap hsp hcap
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
      · dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
        rw [hpre_eq, hx0, hx1]
        sep_frame
      · intro pc'
        dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
        apply sepConj_mono_right
        apply sepExists_mono
        intro rb'
        rw [ptsTo_writeSlice_split_lt base bufBs srcSlice hdisj1 hsrc_bound hsrc_len (by omega),
            hx0, hx1]
        sep_frame
    · by_cases hdisj2 : srcOff + rb.x2.toNat ≤ dstOff
      · let dstSlice := AtomSep.Pure.readSlice bufBs dstOff rb.x2.toNat
        let srcSlice := AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat
        let R := ptsTo base .full (bufBs.take srcOff) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
            (AtomSep.Pure.readSlice bufBs (srcOff + rb.x2.toNat) (dstOff - (srcOff + rb.x2.toNat))) ∗
          ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full (bufBs.drop (dstOff + rb.x2.toNat))
        have hdst_len : dstSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hdst_bound
        have hsrc_len : srcSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hsrc_bound
        have hhd_dst := addr_off_len_bound hn_pos hdst_bound hbase_bound
        have hhd_src := addr_off_len_bound hn_pos hsrc_bound hbase_bound
        have hpre_eq : ptsTo base .full bufBs =
            ((ptsTo base .full (bufBs.take srcOff) ∗
                ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗
                ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
                  (AtomSep.Pure.readSlice bufBs (srcOff + rb.x2.toNat) (dstOff - (srcOff + rb.x2.toNat)))) ∗
              ptsTo (base + BitVec.ofNat 64 dstOff) .full dstSlice ∗
              ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
                (bufBs.drop (dstOff + rb.x2.toNat))) := by
          conv => lhs; rw [← Pure.writeSlice_readSlice_self hdst_bound]
          exact ptsTo_writeSlice_split_gt base bufBs dstSlice hdisj2 hdst_bound hdst_len (by omega)
        have hcall := AbiCallOk.frame R
          (memmove_atom_ok onExit pl .full dstSlice srcSlice hsym_memcpy hndef_memcpy hven_memcpy)
          rb cap hsp hcap
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
        · dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
          rw [hpre_eq, hx0, hx1]
          sep_frame
        · intro pc'
          dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
          apply sepConj_mono_right
          apply sepExists_mono
          intro rb'
          rw [ptsTo_writeSlice_split_gt base bufBs srcSlice hdisj2 hdst_bound hsrc_len (by omega),
              hx0, hx1]
          sep_frame
      · sym_steps 4
        sym_branch heq
        · have hx01 : rb.x0 = rb.x1 := by simpa using heq
          have hoff_eq : dstOff = srcOff :=
            (add_ofNat_eq_iff base hdst_lt hsrc_lt).mp (hx0.symm.trans (hx01.trans hx1))
          subst hoff_eq
          rw [Pure.writeSlice_readSlice_self hdst_bound]
          refine Reaches.mono_pre
            (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
              StackBelow rb.sp cap ∗ ptsTo base .full bufBs)
            (by sep_cancel) ?_
          apply memmove_ret_inbuf rb
          · rfl
          · rfl
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · sym_steps 4
          sym_branch hls
          · exfalso
            have hle_bv : ((rb.x1 - rb.x2) - rb.x0) ≤ (0#64 - (rb.x2 <<< 1)) := by
              simpa [BitVec.le_def] using hls
            rw [hx0, hx1, hx2_eq] at hle_bv
            exact memmove_overlap_not_ls base hn_lt63 (by omega) (by omega) hle_bv
          · sym_steps 3
            sym_branch hhs
            · have hle_bv : rb.x1 ≤ rb.x0 := by simpa [BitVec.le_def] using hhs
              rw [hx0, hx1] at hle_bv
              have hsrc_le_dst : srcOff ≤ dstOff :=
                (add_ofNat_le_iff (by omega) (by omega)).mp hle_bv
              refine Reaches.mono_pre
                (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
                  ptsTo base .full bufBs ∗ StackBelow rb.sp cap)
                (by sep_cancel) ?_
              apply memmove_bwd_inbuf rb hsrc_le_dst hdst_bound hsrc_bound hn_lt
              · exact hx2_eq
              · exact hx1
              · exact hx0
              · exact hx0
              · rfl
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · have hlt_bv : ¬ (rb.x1 ≤ rb.x0) := by simpa [BitVec.le_def] using hhs
              rw [hx0, hx1] at hlt_bv
              have hdst_le_src : dstOff ≤ srcOff := by
                have hnot : ¬ (srcOff ≤ dstOff) := fun h =>
                  hlt_bv ((add_ofNat_le_iff (by omega) (by omega)).mpr h)
                omega
              refine Reaches.mono_pre
                (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
                  ptsTo base .full bufBs ∗ StackBelow rb.sp cap)
                (by sep_cancel) ?_
              apply memmove_fwd_inbuf rb hdst_le_src hdst_bound hsrc_bound hn_lt
              · exact hx0
              · exact hx2_eq
              · exact hx2_eq
              · exact hx1
              · change rb.x1 - rb.x2 = (base + BitVec.ofNat 64 srcOff) - BitVec.ofNat 64 rb.x2.toNat
                rw [hx1, ← hx2_eq]
              · rfl
              · rfl
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[fn_spec "memmove"]
theorem memmove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveSpec dq dstBs srcBs) := by
  rw [hsym]
  exact memmove_atom_ok onExit pl dq dstBs srcBs hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_in_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveInBufSpec base bufBs dstOff srcOff) := by
  rw [hsym]
  exact memmove_in_buf_atom_ok onExit pl base bufBs dstOff srcOff hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_uninit_ne_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitNeSpec dq srcBs) := by
  rw [hsym]
  exact memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_uninit_sym_ok_of_disjoint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hdisj : ∀ addr (bs : List (BitVec 8)) (n : Nat),
      0 < bs.length → 0 < n → (ptsTo addr dq bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitSpec dq srcBs) := by
  rw [hsym]
  exact memmove_uninit_atom_ok_of_disjoint onExit pl dq srcBs hdisj
    hsym_memcpy hndef_memcpy hven_memcpy

end VerifiedLibraries.MuslRust

end
