/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects
import ProofLib.Sep.Tactics

/-!
# Orthogonal Effect-Channel Resources & Composition Regression Tests (`ProofLib.Testing.Effects.ResourcesTest`)

Covers external sealing (`#guard_msgs`), orthogonal resource algebra laws, memory-bound-only
multi-function composition (zero `ditOwn`), existential `CtFnSpecAt` + `ct_nat_loop` /
`ct_mem_nat_loop`, public-operand `UDIV`/`SDIV`, 128-bit SIMD `STR Q`/`LDR Q`, and `.varTime` /
`EffExitObs` soundness.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.ResourcesTest

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.Effects

/-! ## 1. Strict External Sealing (`#guard_msgs`) -/

/--
error: Tactic `unfold` failed to unfold `effectsOwn` in
  effectsOwn eff = effectsOwn eff
-/
#guard_msgs in example (eff : List Effect) : effectsOwn eff = effectsOwn eff := by unfold effectsOwn
/--
error: Tactic `unfold` failed to unfold `effectsIgnored` in
  effectsIgnored = effectsIgnored
-/
#guard_msgs in example : effectsIgnored = effectsIgnored := by unfold effectsIgnored
/--
error: Tactic `unfold` failed to unfold `ctTraceOwn` in
  ctTraceOwn ct = ctTraceOwn ct
-/
#guard_msgs in example (ct : List Effect) : ctTraceOwn ct = ctTraceOwn ct := by unfold ctTraceOwn
/--
error: Tactic `unfold` failed to unfold `ctTraceIgnored` in
  ctTraceIgnored = ctTraceIgnored
-/
#guard_msgs in example : ctTraceIgnored = ctTraceIgnored := by unfold ctTraceIgnored
/--
error: Tactic `unfold` failed to unfold `syscallTraceOwn` in
  syscallTraceOwn st = syscallTraceOwn st
-/
#guard_msgs in example (st : List SyscallEvent) : syscallTraceOwn st = syscallTraceOwn st := by unfold syscallTraceOwn
/--
error: Tactic `unfold` failed to unfold `syscallTraceIgnored` in
  syscallTraceIgnored = syscallTraceIgnored
-/
#guard_msgs in example : syscallTraceIgnored = syscallTraceIgnored := by unfold syscallTraceIgnored
/--
error: Tactic `unfold` failed to unfold `ditOwn` in
  ditOwn dq d = ditOwn dq d
-/
#guard_msgs in example (dq : Dfrac) (d : Bool) : ditOwn dq d = ditOwn dq d := by unfold ditOwn
/--
error: Tactic `unfold` failed to unfold `memBoundCap` in
  memBoundCap B = memBoundCap B
-/
#guard_msgs in example (B : Nat) : memBoundCap B = memBoundCap B := by unfold memBoundCap
/--
error: Tactic `unfold` failed to unfold `memCredits` in
  memCredits k = memCredits k
-/
#guard_msgs in example (k : Nat) : memCredits k = memCredits k := by unfold memCredits
/--
error: Tactic `unfold` failed to unfold `memCreditsUnbounded` in
  memCreditsUnbounded = memCreditsUnbounded
-/
#guard_msgs in example : memCreditsUnbounded = memCreditsUnbounded := by unfold memCreditsUnbounded
/--
error: Tactic `unfold` failed to unfold `memSpent` in
  memSpent k = memSpent k
-/
#guard_msgs in example (k : Nat) : memSpent k = memSpent k := by unfold memSpent
/--
error: Tactic `unfold` failed to unfold `EffStep` in
  EffStep Pdelta Pdit ditNext Rpre Rpost
-/
#guard_msgs in example (Pdelta : List Effect → Prop) (Pdit : Bool → Prop) (ditNext : Bool → Bool)
    (Rpre Rpost : SepProp) (h : EffStep Pdelta Pdit ditNext Rpre Rpost) :
    EffStep Pdelta Pdit ditNext Rpre Rpost := by unfold EffStep; exact h
/--
error: Tactic `unfold` failed to unfold `EffExitObs` in
  EffExitObs Robs Pobs
-/
#guard_msgs in example (Robs : SepProp) (Pobs : List Effect → Prop) (h : EffExitObs Robs Pobs) :
    EffExitObs Robs Pobs := by unfold EffExitObs; exact h
/--
error: Tactic `unfold` failed to unfold `ExecAtEff` in
  ExecAtEff onExit pc = ExecAtEff onExit pc
-/
#guard_msgs in example (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    ExecAtEff onExit pc = ExecAtEff onExit pc := by unfold ExecAtEff
/--
error: Tactic `unfold` failed to unfold `ReachesEff` in
  ReachesEff onExit pc P post
-/
#guard_msgs in example (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) (h : ReachesEff onExit pc P post) :
    ReachesEff onExit pc P post := by unfold ReachesEff; exact h

/-! ## 2. Orthogonal Resource Algebra Laws -/

/-- `memCredits`, `memSpent`, and `memCreditsUnbounded` algebra: zero, split/join, mono, mint. -/
theorem test_mem_credits_spent_algebra (a b c : Nat) :
    (memCredits (a + b + 0) = (memCredits b ∗ memCredits a)) ∧ (memCredits (a + b + c) ⊢ memCredits a) ∧
    (memSpent (a + 0 + b) = (memSpent b ∗ memSpent a)) ∧ (memSpent (a + b + c) ⊢ memSpent b) ∧
    (memCreditsUnbounded = (memCreditsUnbounded ∗ memCreditsUnbounded)) ∧
    (memCreditsUnbounded ⊢ (memCreditsUnbounded ∗ memCredits a ∗ memCredits b)) ∧
    (memCreditsUnbounded ⊢ memCredits (a + b)) := by
  refine ⟨?_, memCredits_mono (by omega), ?_, memSpent_mono (by omega),
    pers_dup memCreditsUnbounded, ?_, memCreditsUnbounded_mint (a + b)⟩
  · rw [memCredits_add, memCredits_add, memCredits_zero]; sep_perm
  · rw [memSpent_add, memSpent_add, memSpent_zero]; sep_perm
  · have h := memCreditsUnbounded_split (a + b); rw [memCredits_add] at h
    exact Entails.trans (Entails.of_eq h) (by sep_perm)

/-- `ditOwn` fractional split, persistence (`ditOwn_persist`), duplication, and agreement. -/
theorem test_ditOwn_algebra (b1 b2 : Bool) :
    (ditOwn .full b1 = (ditOwn (.own Qp.half) b1 ∗ ditOwn (.own Qp.half) b1)) ∧
    (ditOwn .full b1 ⊢ |==> (ditOwn .discarded b1 ∗ ditOwn .discarded b1)) ∧
    ((ditOwn (.own Qp.half) b1 ∗ ditOwn .discarded b2) ⊢ ⌜b1 = b2⌝) := by
  refine ⟨?_, ?_, ditOwn_agree⟩
  · have hfull : Qp.full = Qp.half + Qp.half := Qp.full_eq_half_add_half
    unfold Dfrac.full; rw [hfull, ditOwn_split_own]
  · refine Entails.trans (ditOwn_persist .full b1) (bupd_mono ?_)
    have _ : SepPersistent (ditOwn .discarded b1) := inferInstance
    rw [← pers_dup (ditOwn .discarded b1)]; exact Entails.rfl

/-- `memBoundCap` agreement, channel discard updates, and mutual exclusivity (`⊢ ⌜False⌝`). -/
theorem test_cap_discards_and_exclusivity (B B1 B2 : Nat) (eff ct : List Effect)
    (st : List SyscallEvent) :
    ((memBoundCap B1 ∗ memBoundCap B2) ⊢ ⌜B1 = B2⌝) ∧
    (effectsOwn eff ⊢ |==> effectsIgnored) ∧ (ctTraceOwn ct ⊢ |==> ctTraceIgnored) ∧
    (syscallTraceOwn st ⊢ |==> syscallTraceIgnored) ∧
    ((effectsOwn eff ∗ effectsIgnored) ⊢ ⌜False⌝) ∧ ((ctTraceOwn ct ∗ ctTraceIgnored) ⊢ ⌜False⌝) ∧
    ((syscallTraceOwn st ∗ syscallTraceIgnored) ⊢ ⌜False⌝) ∧
    ((memBoundCap B ∗ memCreditsUnbounded) ⊢ ⌜False⌝) :=
  ⟨memBoundCap_agree, effectsOwn_discard eff, ctTraceOwn_discard ct, syscallTraceOwn_discard st,
   effectsOwn_ignored_false eff, ctTraceOwn_ignored_false ct,
   syscallTraceOwn_ignored_false st, memBoundCap_unbounded_false B⟩

/-! ## 3. Compositional Multi-Function `BL` / `STP` / `LDP` / `RET`, Loops, `UDIV`/`SDIV`, & SIMD -/

@[expose] def wStpFpLr : BitVec 32 := 0xa9bf7bfd#32 -- STP x29, x30, [sp, #-16]!
@[expose] def wLdpFpLr : BitVec 32 := 0xa8c17bfd#32 -- LDP x29, x30, [sp], #16
@[expose] def wRet     : BitVec 32 := 0xd65f03c0#32 -- RET
@[expose] def wRetX19  : BitVec 32 := 0xd65f0260#32 -- RET x19
@[expose] def wBl8     : BitVec 32 := 0x94000002#32 -- BL #+8
@[expose] def wEor001  : BitVec 32 := 0xca010000#32 -- EOR x0, x0, x1
@[expose] def wEor003  : BitVec 32 := 0xca030000#32 -- EOR x0, x0, x3
@[expose] def wBBack4  : BitVec 32 := 0x17ffffff#32 -- B #-4
@[expose] def wBBack8  : BitVec 32 := 0x17fffffe#32 -- B #-8
@[expose] def wLdrX3X4 : BitVec 32 := 0xf9400083#32 -- LDR x3, [x4]
@[expose] def wUdiv012 : BitVec 32 := 0x9ac20820#32 -- UDIV x0, x1, x2
@[expose] def wSdiv012 : BitVec 32 := 0x9ac20c20#32 -- SDIV x0, x1, x2
@[expose] def wStrQ0X0 : BitVec 32 := 0x3d800000#32 -- STR Q0, [x0]
@[expose] def wLdrQ1X0 : BitVec 32 := 0x3dc00001#32 -- LDR Q1, [x0]

private theorem sp_sub16_mod16 {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp - 16#64).toNat % 16 = 0 := by bv_omega

/-! ### Test 3A: Memory-Bound-Only Multi-Function Composition (Zero `ditOwn`) -/

/-- Callee spec: 16-byte stack frame, exact 32 bytes of memory accesses (`STP` + `LDP`). -/
@[expose] def memCalleeSpec : CallSpec :=
  CallSpec.withMemExact (CallSpec.fn0_void (stackNeed := 16) (pre := emp) (post := emp)) 32

/-- Callee `STP x29, x30, [sp, #-16]! ; LDP x29, x30, [sp], #16 ; RET` proved as `FnSpecEffAt`
    with `withMemExact 32` under `memOnlyCtx` (zero `ditOwn`, zero CT/raw/syscall churn). -/
theorem test_3a_mem_callee {onExit : ProcessOutcome → List Effect → Prop} {entryF : BitVec 64}
    (halign : entryF.toNat % 4 = 0) :
    (memOnlyCtx ∗ codeAt entryF (leBytes32 wStpFpLr) ∗
      codeAt (entryF + 4#64) (leBytes32 wLdpFpLr) ∗ codeAt (entryF + 8#64) (leBytes32 wRet)) ⊢
      FnSpecEffAt onExit entryF memCalleeSpec := by
  refine fnSpecEffAt_intro fun rb cap hsp hcap => ?_
  let sp1 := rb.sp - 16#64; let fpLr := leBytes64 rb.x29 ++ leBytes64 rb.x30
  let rb1 : MachineRegs := { rb with sp := sp1 }
  have hcap16 : 16 ≤ cap := hcap; have hsp16 : sp1.toNat % 16 = 0 := sp_sub16_mod16 hsp
  have hstp := by
    have hlen : fpLr.length = 16 := by simp [fpLr]
    simpa only [hlen] using step_mem_write_uninit_mem_spend (onExit := onExit) (pc := entryF)
      (nextPc := entryF + 4#64) (ea := sp1) (word := wStpFpLr)
      (inst := .stp .W64 .x29 .x30 (.PreIndex .sp (-16#64))) (rb := rb) (rb' := rb1) (newBs := fpLr)
      (effs := [.memWrite sp1 8, .memWrite (sp1 + 8#64) 8]) halign (by decide)
      (by eff_eval; simp [AddrMode.baseReg, spAligned_of_mod16 hsp])
      (by eff_eval; simp [rb1, sp1, fpLr, MachineRegs.readGpr, BitVec.sub_eq_add_neg])
      (by eff_eval; simp [sp1, BitVec.sub_eq_add_neg])
  have hldp := step_mem_read_mem_spend (onExit := onExit) (pc := entryF + 4#64) (nextPc := entryF + 8#64)
    (ea := sp1) (word := wLdpFpLr) (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 16#64)) (rb := rb1)
    (rb' := rb) (dq := .full) (width := 16) (bs := fpLr) (effs := [.memRead sp1 8, .memRead (sp1 + 8#64) 8])
    (align4_add4 halign) (by decide) (by eff_eval; simp [AddrMode.baseReg, spAligned_of_mod16 (rb := rb1) hsp16])
    (by eff_eval; rfl) (by simp [fpLr])
    (by eff_eval; simp [rb1, sp1, fpLr, decodeMemSizedPure, MachineRegs.writeGpr, BitVec.add_assoc, BitVec.sub_add_cancel])
    (by eff_eval)
  have hret := ReachesEffAt.frame (StackBelow rb.sp cap ∗ memSpent 32)
    (step_ret_mem (onExit := onExit) (pc := entryF + 8#64) (word := wRet) (rn := .lr) (rb := rb) (align4_add8 halign) (by decide))
  refine ReachesEff.conseq (P := ⌜16 ≤ rb.sp.toNat⌝ ∗
      (effectsIgnored ∗ ctTraceIgnored ∗ codeAt entryF (leBytes32 wStpFpLr) ∗
       codeAt (entryF + 4#64) (leBytes32 wLdpFpLr) ∗ codeAt (entryF + 8#64) (leBytes32 wRet) ∗
       regsOwn rb ∗ StackBelow sp1 (cap - 16) ∗ ptsToUninit sp1 16 ∗ memCredits 16 ∗ memCredits 16))
    ?_ (ReachesEff.pure_left fun hleSp => ?_) (fun _ => Entails.rfl)
  · dsimp only [memOnlyCtx, memCalleeSpec, CallSpec.withMemExact, CallSpec.fn0_void]
    rw [show (32 : Nat) = 16 + 16 by rfl, memCredits_add 16 16]
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_alloc hcap16)))) (by sep_perm)
  · refine ReachesEff.bind_at (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame
      (codeAt (entryF + 4#64) (leBytes32 wLdpFpLr) ∗ codeAt (entryF + 8#64) (leBytes32 wRet) ∗
        StackBelow sp1 (cap - 16) ∗ memCredits 16) hstp) Entails.rfl)
      (ReachesEff.bind_at (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame
        (codeAt (entryF + 8#64) (leBytes32 wRet) ∗ StackBelow sp1 (cap - 16) ∗ memSpent 16) hldp) Entails.rfl) ?_)
    have hfree : (StackBelow sp1 (cap - 16) ∗ ptsTo sp1 .full fpLr) ⊢ |==> StackBelow rb.sp cap := by
      simpa [sp1, show cap - 16 + 16 = cap by omega] using
        stackBelow_free (sp := rb.sp) (rem := cap - 16) (frame := 16) (bs := fpLr) (by simp [fpLr]) hleSp
    refine ReachesEff.bupd_left (Q := (codeAt (entryF + 8#64) (leBytes32 wRet) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗
      regsOwn rb) ∗ (StackBelow rb.sp cap ∗ memSpent 32)) ?_ (ReachesEff.conseq Entails.rfl hret fun pc' => ?_)
    · rw [show (32 : Nat) = 16 + 16 by rfl, memSpent_add 16 16]
      refine Entails.trans (Q := (codeAt (entryF + 8#64) (leBytes32 wRet) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗
          regsOwn rb ∗ memSpent 16 ∗ memSpent 16) ∗ (StackBelow sp1 (cap - 16) ∗ ptsTo sp1 .full fpLr)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_right _ hfree) (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))
    · change (⌜pc' = rb.x30⌝ ∗ _) ⊢ _
      refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ rb))
      refine pure_sepConj_intro_left (CalleeSavedPreserved.refl rb) ?_
      dsimp only [memCalleeSpec, CallSpec.withMemExact, CallSpec.fn0_void]; sep_perm

/-- Caller `BL callee ; RET x19` composes with `memCalleeSpec` via `step_bl_fnSpecEffAt_mem`
    and `step_ret_mem` under `memOnlyCtx` (zero `ditOwn`), preserving `x19` and spending `32` B. -/
theorem test_3a_mem_caller {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {cap : Nat}
    (halign : pc.toNat % 4 = 0) (hsp : rb.sp.toNat % 16 = 0) (hcap : 16 ≤ cap) :
    ReachesEffAt onExit pc
      (memOnlyCtx ∗ FnSpecEffAt onExit (pc + 8#64) memCalleeSpec ∗
        codeAt pc (leBytes32 wBl8) ∗ codeAt (pc + 4#64) (leBytes32 wRetX19) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ memCredits 32)
      rb.x19 (memOnlyCtx ∗ StackBelow rb.sp cap ∗ memSpent 32 ∗ ∃ₛ rb', regsOwn rb') := by
  have hbl := ReachesEffAt.frame (syscallTraceIgnored ∗ codeAt (pc + 4#64) (leBytes32 wRetX19))
    (step_bl_fnSpecEffAt_mem (onExit := onExit) (pc := pc) (offset := 8#64) (word := wBl8)
      (rb := rb) (cap := cap) (spec := memCalleeSpec) halign (by decide) hsp hcap)
  refine ReachesEff.bind_at (ReachesEffAt.conseq
    (by dsimp only [memOnlyCtx, memCalleeSpec, CallSpec.withMemExact, CallSpec.fn0_void]; sep_perm) hbl Entails.rfl) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_left]
  refine ReachesEff.exists_left fun rb' => ReachesEff.conseq (P :=
      ⌜CalleeSavedPreservedFor memCalleeSpec.sig.flavor (rb.writeReg64 Reg.lr (pc + 4#64)) rb'⌝ ∗
        (codeAt (pc + 4#64) (leBytes32 wRetX19) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb' ∗
          syscallTraceIgnored ∗ StackBelow rb.sp cap ∗ memSpent 32))
    (by dsimp only [memCalleeSpec, CallSpec.withMemExact, CallSpec.fn0_void]; sep_perm)
    (ReachesEff.pure_left fun hcs => ?_) (fun _ => Entails.rfl)
  have hret := ReachesEffAt.frame (syscallTraceIgnored ∗ StackBelow rb.sp cap ∗ memSpent 32)
    (step_ret_mem (onExit := onExit) (pc := pc + 4#64) (word := wRetX19) (rn := .x19) (rb := rb') (align4_add4 halign) (by decide))
  refine ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
  rw [show rb'.readReg64 .x19 = rb.x19 from hcs.x19_eq]; dsimp only [memOnlyCtx]
  exact sepConj_mono_right _ (Entails.trans (by sep_perm)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ rb')))))

/-! ### Test 3B: Existential `CtFnSpecAt` Composition + `ct_nat_loop` / `ct_mem_nat_loop` -/

/-- Branchless secret-mixing callee spec (`CallSpec.withCt`), preserving `ditOwn .discarded true`. -/
@[expose] def xorCalleeSpec (mask sec : BitVec 64) (ct0 ctDelta : List Effect) : CallSpec :=
  CallSpec.withCt (CallSpec.fn2 (stackNeed := 0) (pre := fun x0 x1 => ⌜x0 = sec ∧ x1 = mask⌝)
    (post := fun _ _ r => ⌜r = sec ^^^ mask⌝)) ct0 ctDelta

/-- Joint CT + exact memory-bound spec (`CallSpec.withCtMemExact`) shape check. -/
theorem test_3b_withCtMemExact_shape (ptr pubVal sec : BitVec 64) (ct0 ctDelta : List Effect) (rb rb' : MachineRegs) :
    let spec := CallSpec.withCtMemExact (CallSpec.fn2 (stackNeed := 0)
      (pre := fun x0 x1 => ⌜x0 = sec ∧ x1 = ptr⌝ ∗ ptsTo ptr .discarded (leBytes64 pubVal))
      (post := fun _ _ r => ⌜r = sec ^^^ pubVal⌝ ∗ ptsTo ptr .discarded (leBytes64 pubVal))) ct0 ctDelta 8
    spec.pre (spec.sig.readArgs rb) = (((⌜rb.x0 = sec ∧ rb.x1 = ptr⌝ ∗ ptsTo ptr .discarded (leBytes64 pubVal)) ∗ memCredits 8) ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) ∧
    spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') = (((⌜rb'.x0 = sec ^^^ pubVal⌝ ∗ ptsTo ptr .discarded (leBytes64 pubVal)) ∗ memSpent 8) ∗ ctTraceOwn (ct0 ++ ctDelta) ∗ ditOwn .discarded true) := ⟨rfl, rfl⟩

private theorem xorCalleeSpec_pre (m s : BitVec 64) (ct0 ctD : List Effect) (rb : MachineRegs) :
    (xorCalleeSpec m s ct0 ctD).pre ((xorCalleeSpec m s ct0 ctD).sig.readArgs rb) = (⌜rb.x0 = s ∧ rb.x1 = m⌝ ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true) := rfl
private theorem xorCalleeSpec_post (m s : BitVec 64) (ct0 ctD : List Effect) (rb rb' : MachineRegs) :
    (xorCalleeSpec m s ct0 ctD).post ((xorCalleeSpec m s ct0 ctD).sig.readArgs rb) ((xorCalleeSpec m s ct0 ctD).sig.readRets rb') = (⌜rb'.x0 = s ^^^ m⌝ ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn .discarded true) := rfl

/-- Prove `CtFnSpecAt` for `EOR x0, x0, x1 ; RET` with `ctDelta` independent of `sec`. -/
theorem test_3b_ct_callee {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    (halign : entry.toNat % 4 = 0) :
    (effectsIgnored ∗ codeAt entry (leBytes32 wEor001) ∗ codeAt (entry + 4#64) (leBytes32 wRet)) ⊢
      CtFnSpecAt onExit entry xorCalleeSpec := by
  refine ctFnSpecAt_intro fun mask => ⟨[.pc entry, .pc (entry + 4#64)], fun sec ct0 => ?_⟩
  refine fnSpecEffAt_intro fun rb cap _hsp _hcap => ?_
  rw [xorCalleeSpec_pre]
  refine ReachesEff.conseq (P := ⌜rb.x0 = sec ∧ rb.x1 = mask⌝ ∗
      (effectsIgnored ∗ codeAt entry (leBytes32 wEor001) ∗ codeAt (entry + 4#64) (leBytes32 wRet) ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (by sep_perm) (ReachesEff.pure_left fun ⟨hx0, hx1⟩ => ?_) (fun _ => Entails.rfl)
  let rb1 : MachineRegs := { rb with x0 := rb.x0 ^^^ rb.x1 }
  have h1 := ReachesEffAt.frame (codeAt (entry + 4#64) (leBytes32 wRet) ∗ StackBelow rb.sp cap)
    (step_pure_ct (onExit := onExit) (pc := entry) (nextPc := entry + 4#64) (word := wEor001)
      (inst := .logicalShift .W64 .EOR .x0 .x0 .x1 .LSL 0) (rb := rb) (rb' := rb1) (dq := .discarded) (ct0 := ct0)
      halign (by decide) (by eff_eval; simp [rb1, MachineRegs.readGpr, MachineRegs.writeGpr]))
  have h2 := ReachesEffAt.frame (StackBelow rb.sp cap)
    (step_ret_ct (onExit := onExit) (pc := entry + 4#64) (word := wRet) (rn := .lr) (rb := rb1)
      (dq := .discarded) (ct0 := ct0 ++ [.pc entry]) (align4_add4 halign) (by decide))
  refine ReachesEff.bind_at (ReachesEffAt.conseq (by sep_perm) h1 Entails.rfl)
    (ReachesEff.conseq (by sep_perm) h2 fun pc' => ?_)
  change (⌜pc' = rb.x30⌝ ∗ _) ⊢ _
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ({} : CalleeSavedPreserved rb rb1) ?_
  rw [xorCalleeSpec_post, show ct0 ++ [.pc entry] ++ [.pc (entry + 4#64)] =
    ct0 ++ [.pc entry, .pc (entry + 4#64)] by simp [List.append_assoc]]
  exact Entails.trans (pure_sepConj_intro_left (φ := rb1.x0 = sec ^^^ mask) (by simp [rb1, hx0, hx1]) Entails.rfl)
    (by sep_perm)

/-- Caller composes `BL` with a `CtFnSpecAt` callee via `step_bl_fnSpecEffAt_ct`, threading
    `ctTraceOwn` through the call so `.pc pc :: ctDelta` remains independent of `sec`. -/
theorem test_3b_ct_caller {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (mask : BitVec 64) {ctDelta : List Effect}
    (sec : BitVec 64) (ct0 : List Effect) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0 = sec) (hx1 : rb.x1 = mask) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 wBl8) ∗
        FnSpecEffAt onExit (pc + 8#64) (xorCalleeSpec mask sec (ct0 ++ [.pc pc]) ctDelta) ∗
        effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ regsOwn rb) (pc + 4#64)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: ctDelta)) ∗ ditOwn .discarded true ∗
        ∃ₛ rb', ⌜rb'.x0 = sec ^^^ mask⌝ ∗ regsOwn rb') := by
  let innerSpec := CallSpec.fn2 (stackNeed := 0)
    (pre := fun x0 x1 => ⌜x0 = sec ∧ x1 = mask⌝)
    (post := fun _ _ r => ⌜r = sec ^^^ mask⌝)
  have hbl := step_bl_fnSpecEffAt_ct (onExit := onExit) (pc := pc) (offset := 8#64)
    (word := wBl8) (rb := rb) (cap := 0) (dq := .discarded) (ct0 := ct0) (ctDelta := ctDelta)
    (spec := innerSpec) halign (by decide) hsp (Nat.le_refl 0)
  refine ReachesEffAt.conseq ?_ hbl ?_
  · have hpre : innerSpec.pre (innerSpec.sig.readArgs (rb.writeReg64 Reg.lr (pc + 4#64))) =
        ⌜rb.x0 = sec ∧ rb.x1 = mask⌝ := rfl
    rw [stackBelow_zero, hpre]
    dsimp only [xorCalleeSpec, innerSpec]
    exact Entails.trans (pure_sepConj_intro_left (show rb.x0 = sec ∧ rb.x1 = mask from ⟨hx0, hx1⟩) Entails.rfl)
      (by sep_perm)
  · have hpost : ∀ rb', innerSpec.post (innerSpec.sig.readArgs (rb.writeReg64 Reg.lr (pc + 4#64)))
        (innerSpec.sig.readRets rb') = ⌜rb'.x0 = sec ^^^ mask⌝ := fun _ => rfl
    rw [stackBelow_zero]
    simp only [hpost]
    refine Entails.trans (by sep_perm : _ ⊢
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: ctDelta)) ∗ ditOwn .discarded true ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor innerSpec.sig.flavor (rb.writeReg64 Reg.lr (pc + 4#64)) rb'⌝ ∗
          regsOwn rb' ∗ emp ∗ ⌜rb'.x0 = sec ^^^ mask⌝)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    sep_cancel

/-- Eliminating an abstract `CtFnSpecAt` hypothesis via `ctFnSpecAt_elim` yields a single
    secret-independent `ctDelta` usable across all `sec` and `ct0`. -/
theorem test_3b_ct_elim {onExit : ProcessOutcome → List Effect → Prop}
    {entry : BitVec 64} (mask : BitVec 64) :
    CtFnSpecAt onExit entry xorCalleeSpec ⊢
      ∃ₛ ctDelta : List Effect, ∀ₛ (sec : BitVec 64) (ct0 : List Effect),
        FnSpecEffAt onExit entry (xorCalleeSpec mask sec ct0 ctDelta) :=
  ctFnSpecAt_elim mask

/-- Exercise `ct_nat_loop` on `EOR x0, x0, x1 ; B #-4` with secret-independent `ctDelta`. -/
theorem test_3b_ct_nat_loop {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (rb0 : MachineRegs) (n : Nat) :
    let loopCode := codeAt pc (leBytes32 wEor001) ∗ codeAt (pc + 4#64) (leBytes32 wBBack4)
    let inv (_ : Nat) (sec : BitVec 64) : SepProp :=
      loopCode ∗ effectsIgnored ∗ ditOwn .discarded true ∗ regsOwn { rb0 with x0 := sec }
    ∃ ctDelta : List Effect, ∀ (sec0 : BitVec 64) (ct0 : List Effect),
      ReachesEffAt onExit pc (inv 0 sec0 ∗ ctTraceOwn ct0) pc
        (inv n ((List.range n).foldl (fun s _ => s ^^^ rb0.x1) sec0) ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  intro loopCode inv
  refine ct_nat_loop n inv (fun _ s => s ^^^ rb0.x1) fun _ _ => ⟨[.pc pc, .pc (pc + 4#64)], fun sec ct0 => ?_⟩
  have h1 := ReachesEffAt.frame loopCode (step_pure_ct (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (word := wEor001) (inst := .logicalShift .W64 .EOR .x0 .x0 .x1 .LSL 0) (rb := { rb0 with x0 := sec })
    (rb' := { rb0 with x0 := sec ^^^ rb0.x1 }) (dq := .discarded) (ct0 := ct0) halign (by decide)
    (by eff_eval; simp [MachineRegs.readGpr, MachineRegs.writeGpr]))
  have h2 := ReachesEffAt.frame loopCode (step_pure_ct (onExit := onExit) (pc := pc + 4#64) (nextPc := pc)
    (word := wBBack4) (inst := .b (-4#64)) (rb := { rb0 with x0 := sec ^^^ rb0.x1 })
    (rb' := { rb0 with x0 := sec ^^^ rb0.x1 }) (dq := .discarded) (ct0 := ct0 ++ [.pc pc]) (align4_add4 halign)
    (by decide) (by eff_eval; exact congrArg some (Prod.ext (by bv_omega) rfl)))
  have hdup : loopCode ⊢ (loopCode ∗ loopCode) := Entails.of_eq (pers_dup _)
  refine ReachesEffAt.bind (ReachesEffAt.conseq
    (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hdup)) (by dsimp [inv, loopCode]; sep_perm)) h1 Entails.rfl)
    (ReachesEffAt.conseq (Entails.trans (sepConj_mono_right _ hdup) (by dsimp [loopCode]; sep_perm)) h2 ?_)
  rw [show ct0 ++ [.pc pc] ++ [.pc (pc + 4#64)] = ct0 ++ [.pc pc, .pc (pc + 4#64)] by simp [List.append_assoc]]
  dsimp [inv]; sep_perm

/-- Exercise `ct_mem_nat_loop` on `LDR x3, [x4] ; EOR x0, x0, x3 ; B #-8` (`n * 8` bytes). -/
theorem test_3b_ct_mem_nat_loop {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (rb0 : MachineRegs) (pubVal : BitVec 64) (n : Nat) :
    let loopCode := codeAt pc (leBytes32 wLdrX3X4) ∗ codeAt (pc + 4#64) (leBytes32 wEor003) ∗ codeAt (pc + 8#64) (leBytes32 wBBack8)
    let inv (_ : Nat) (sec : BitVec 64) : SepProp :=
      loopCode ∗ effectsIgnored ∗ ditOwn .discarded true ∗
        ptsTo rb0.x4 .discarded (leBytes64 pubVal) ∗ regsOwn { rb0 with x0 := sec, x3 := pubVal }
    ∃ ctDelta : List Effect, ∀ (sec0 : BitVec 64) (ct0 : List Effect),
      ReachesEffAt onExit pc (inv 0 sec0 ∗ ctTraceOwn ct0 ∗ memCredits (n * 8)) pc
        (inv n ((List.range n).foldl (fun s _ => s ^^^ pubVal) sec0) ∗ ctTraceOwn (ct0 ++ ctDelta) ∗ memSpent (n * 8)) := by
  intro loopCode inv
  refine ct_mem_nat_loop n 8 inv (fun _ s => s ^^^ pubVal) fun _ _ =>
    ⟨[.pc pc, .memRead rb0.x4 8, .pc (pc + 4#64), .pc (pc + 8#64)], fun sec ct0 => ?_⟩
  let r0 : MachineRegs := { rb0 with x0 := sec, x3 := pubVal }
  let r1 : MachineRegs := { rb0 with x0 := sec ^^^ pubVal, x3 := pubVal }
  have h1 := ReachesEffAt.frame loopCode (step_mem_read_ct_spend (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (ea := rb0.x4) (word := wLdrX3X4) (inst := .ldr .W64 .X64 false .x3 (.Offset .x4 0#64)) (rb := r0) (rb' := r0)
    (dq := .discarded) (dqDit := .discarded) (width := 8) (bs := leBytes64 pubVal) (ct0 := ct0)
    (effs := [.memRead rb0.x4 8]) halign (by decide) (by eff_eval; rfl)
    (by eff_eval; simp [r0, MachineRegs.readGpr, MemWidth.bytes]) (by simp)
    (by eff_eval; simp [r0, decodeMemSizedPure, MachineRegs.writeGpr])
    (by eff_eval; simp [r0, MachineRegs.readGpr, MemWidth.bytes]))
  have h2 := ReachesEffAt.frame (loopCode ∗ ptsTo rb0.x4 .discarded (leBytes64 pubVal) ∗ memSpent 8)
    (step_pure_ct (onExit := onExit) (pc := pc + 4#64) (nextPc := pc + 8#64) (word := wEor003)
      (inst := .logicalShift .W64 .EOR .x0 .x0 .x3 .LSL 0) (rb := r0) (rb' := r1) (dq := .discarded)
      (ct0 := ct0 ++ [.pc pc, .memRead rb0.x4 8]) (align4_add4 halign) (by decide)
      (by eff_eval; simp [r0, r1, MachineRegs.readGpr, MachineRegs.writeGpr, BitVec.add_assoc]))
  have h3 := ReachesEffAt.frame (loopCode ∗ ptsTo rb0.x4 .discarded (leBytes64 pubVal) ∗ memSpent 8)
    (step_pure_ct (onExit := onExit) (pc := pc + 8#64) (nextPc := pc) (word := wBBack8) (inst := .b (-8#64))
      (rb := r1) (rb' := r1) (dq := .discarded) (ct0 := ct0 ++ [.pc pc, .memRead rb0.x4 8] ++ [.pc (pc + 4#64)])
      (align4_add8 halign) (by decide) (by eff_eval; exact congrArg some (Prod.ext (by bv_omega) rfl)))
  have hdup : loopCode ⊢ (loopCode ∗ loopCode) := Entails.of_eq (pers_dup _)
  refine ReachesEffAt.bind (ReachesEffAt.conseq
    (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hdup)) (by dsimp [inv, loopCode]; sep_perm)) h1 Entails.rfl)
    (ReachesEffAt.bind (ReachesEffAt.conseq (Entails.trans (sepConj_mono_right _ hdup) (by dsimp [loopCode]; sep_perm))
      h2 Entails.rfl) (ReachesEffAt.conseq
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdup)) (by dsimp [loopCode]; sep_perm)) h3 ?_))
  rw [show ct0 ++ [.pc pc, .memRead rb0.x4 8] ++ [.pc (pc + 4#64)] ++ [.pc (pc + 8#64)] =
    ct0 ++ [.pc pc, .memRead rb0.x4 8, .pc (pc + 4#64), .pc (pc + 8#64)] by simp [List.append_assoc]]
  dsimp [inv, r1]; sep_perm

/-! ### Test 3C: `UDIV`/`SDIV` With Public Operands + 128-Bit SIMD `STR Q0` / `LDR Q1` -/

/-- `UDIV` and `SDIV` under `ditOwn dq true` append tagged `.divOp` events with public operands. -/
theorem test_3c_udiv_sdiv_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {ct0 : List Effect} (halign : pc.toNat % 4 = 0) :
    let qS := if rb.x2 == 0#64 then 0#64 else BitVec.sdiv rb.x1 rb.x2
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 wUdiv012) ∗ codeAt (pc + 4#64) (leBytes32 wSdiv012) ∗
        effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb) (pc + 8#64)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .divOp .W64 false rb.x1 rb.x2,
        .pc (pc + 4#64), .divOp .W64 true rb.x1 rb.x2]) ∗ ditOwn dq true ∗ regsOwn { rb with x0 := qS }) := by
  intro qS; let qU := if rb.x2 == 0#64 then 0#64 else rb.x1 / rb.x2
  have h1 := ReachesEffAt.frame (codeAt (pc + 4#64) (leBytes32 wSdiv012))
    (step_div_ct (onExit := onExit) (pc := pc) (nextPc := pc + 4#64) (word := wUdiv012) (w := .W64) (op := .UDIV)
      (rd := .x0) (rn := .x1) (rm := .x2) (rb := rb) (rb' := { rb with x0 := qU }) (dq := dq) (ct0 := ct0)
      halign (by decide) (Or.inl rfl) (by eff_eval; simp [qU, MachineRegs.readGpr, MachineRegs.writeGpr]))
  have h2 := step_div_ct (onExit := onExit) (pc := pc + 4#64) (nextPc := pc + 8#64) (word := wSdiv012) (w := .W64)
    (op := .SDIV) (rd := .x0) (rn := .x1) (rm := .x2) (rb := { rb with x0 := qU }) (rb' := { rb with x0 := qS })
    (dq := dq) (ct0 := ct0 ++ [.pc pc, .divOp .W64 false rb.x1 rb.x2]) (align4_add4 halign) (by decide) (Or.inr rfl)
    (by eff_eval; simp [qS, MachineRegs.readGpr, MachineRegs.writeGpr, BitVec.add_assoc])
  dsimp only at h1 h2
  have hdiv1 : Effect.divOp .W64 (DataProc2Op.UDIV == DataProc2Op.SDIV) (rb.readReg .W64 .x1) (rb.readReg .W64 .x2) = .divOp .W64 false rb.x1 rb.x2 := rfl
  have hdiv2 : Effect.divOp .W64 (DataProc2Op.SDIV == DataProc2Op.SDIV) (({ rb with x0 := qU } : MachineRegs).readReg .W64 .x1) (({ rb with x0 := qU } : MachineRegs).readReg .W64 .x2) = .divOp .W64 true rb.x1 rb.x2 := rfl
  rw [hdiv1] at h1; rw [hdiv2] at h2
  refine ReachesEffAt.bind (ReachesEffAt.conseq (by sep_perm) h1 Entails.rfl) (ReachesEffAt.conseq (by sep_perm) h2 ?_)
  rw [show ct0 ++ [.pc pc, .divOp .W64 false rb.x1 rb.x2] ++ [.pc (pc + 4#64), .divOp .W64 true rb.x1 rb.x2] = ct0 ++ [.pc pc, .divOp .W64 false rb.x1 rb.x2, .pc (pc + 4#64), .divOp .W64 true rb.x1 rb.x2] by simp [List.append_assoc]]; sep_perm

/-- 128-bit SIMD `STR Q0, [x0]` + `LDR Q1, [x0]` spend `memCredits 16` each (`32` total) and
    record width-16 `.memWrite`/`.memRead` events in `ctTraceOwn`. -/
theorem test_3c_simd_q128_str_ldr_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {ct0 : List Effect} (halign : pc.toNat % 4 = 0) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 wStrQ0X0) ∗ codeAt (pc + 4#64) (leBytes32 wLdrQ1X0) ∗
        effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ memCredits 32 ∗ regsOwn rb ∗ ptsToUninit rb.x0 16) (pc + 8#64)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .memWrite rb.x0 16, .pc (pc + 4#64), .memRead rb.x0 16]) ∗
        ditOwn dq true ∗ memSpent 32 ∗ regsOwn { rb with simd := { rb.simd with v1 := rb.simd.v0 } } ∗
        ptsTo rb.x0 .full (leBytes128 rb.simd.v0)) := by
  have h1 := ReachesEffAt.frame (codeAt (pc + 4#64) (leBytes32 wLdrQ1X0) ∗ memCredits 16) (by
    have hlen : (leBytes128 rb.simd.v0).length = 16 := by simp
    simpa only [hlen] using step_mem_write_uninit_ct_spend (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
      (ea := rb.x0) (word := wStrQ0X0) (inst := .strSimd .Q128 0#5 (.Offset .x0 0#64)) (rb := rb) (rb' := rb)
      (dqDit := dq) (newBs := leBytes128 rb.simd.v0) (ct0 := ct0) (effs := [.memWrite rb.x0 16]) halign (by decide)
      (by eff_eval; rfl) (by eff_eval; simp [MachineRegs.readGpr, MachineRegs.readVReg128, SimdRegs.read])
      (by eff_eval; simp [MachineRegs.readGpr, SimdMemSize.bytes]))
  have h2 := ReachesEffAt.frame (memSpent 16) (step_mem_read_ct_spend (onExit := onExit) (pc := pc + 4#64)
    (nextPc := pc + 8#64) (ea := rb.x0) (word := wLdrQ1X0) (inst := .ldrSimd .Q128 1#5 (.Offset .x0 0#64)) (rb := rb)
    (rb' := { rb with simd := { rb.simd with v1 := rb.simd.v0 } }) (dq := .full) (dqDit := dq) (width := 16)
    (bs := leBytes128 rb.simd.v0) (ct0 := ct0 ++ [.pc pc, .memWrite rb.x0 16]) (effs := [.memRead rb.x0 16])
    (align4_add4 halign) (by decide) (by eff_eval; rfl) (by eff_eval; simp [MachineRegs.readGpr, SimdMemSize.bytes])
    (by simp) (by eff_eval; simp [decodeSimdSizedPure, MachineRegs.writeVReg128, SimdRegs.write, BitVec.add_assoc])
    (by eff_eval; simp [MachineRegs.readGpr, SimdMemSize.bytes]))
  refine ReachesEffAt.bind (ReachesEffAt.conseq
    (by rw [show (32 : Nat) = 16 + 16 by rfl, memCredits_add 16 16]; sep_perm) h1 Entails.rfl)
    (ReachesEffAt.conseq (by sep_perm) h2 (by
      rw [show (32 : Nat) = 16 + 16 by rfl, memSpent_add 16 16,
        show ct0 ++ [.pc pc, .memWrite rb.x0 16] ++ [.pc (pc + 4#64), .memRead rb.x0 16] =
          ct0 ++ [.pc pc, .memWrite rb.x0 16, .pc (pc + 4#64), .memRead rb.x0 16] by simp [List.append_assoc]]; sep_perm))

/-! ## 4. Negative Soundness & `EffExitObs` Composition Tests -/

/-- Unprotected `.varTime` alone or embedded in any trace can never project to `some ct`. -/
theorem test_varTime_ctTrace_none (xs ys : List Effect) :
    ctTrace? [.varTime] = none ∧ ctTrace? (xs ++ [.varTime] ++ ys) = none := by
  refine ⟨rfl, ?_⟩; rw [ctTrace?_append, ctTrace?_append]
  change (match (match ctTrace? xs, none with | some r1, some r2 => some (r1 ++ r2) | _, _ => none),
      ctTrace? ys with | some r1, some r2 => some (r1 ++ r2) | _, _ => none) = none
  cases ctTrace? xs <;> cases ctTrace? ys <;> rfl

/-- `EffExitObs.ct` and `EffExitObs.memExact` compose cleanly via `EffExitObs.sep`. -/
theorem test_effExitObs_ct_memExact_sep (ct : List Effect) (B : Nat) :
    EffExitObs (ctTraceOwn ct ∗ (memBoundCap B ∗ memSpent B)) (fun e => ctTrace? e = some ct ∧ memAccessBytes e = B) :=
  (EffExitObs.ct ct).sep (EffExitObs.memExact B)

end ProofLib.Testing.Effects.ResourcesTest

end
