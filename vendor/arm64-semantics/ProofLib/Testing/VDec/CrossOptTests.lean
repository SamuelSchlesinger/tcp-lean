/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.CrossOpt
import ProofLib.Sep.Tactics

/-!
# Cross-Optimization Relational Proof-Sharing Unit Tests (`VDec.Testing.CrossOpt`)

- **Layer / Role**: Untrusted regression test suite (`ProofLib:Testing`, `0` TCB edits).
- **Purpose**: Exercises:
  1. Signed bitfield normalization (`evalBitfield_w64_sbfm_{sxtw,sxtb,sxth}`,
     `evalBitfield_w32_sbfm_{sxtb,sxth}`) integrated into `vdec_norm`.
  2. Call-return-typed refinement helpers (`MProgTypedRefines.{of_eq, ite_congr, call_doCall0,
     call_doCall1, call_doCall2}`).
  3. `MProgSimEnv` across distinct `CalleeEnv`s with shifted `SymId`s (`0 ↦ 2`) via
     `vdec_tv_mprog_env`.
  4. `MProgSimEnv.call_right_doCall1_spec` simulating inline byte stores on `-O2` by an outlined
     `memset` callee on `-Os`.
  5. `sim_whileStepM_rel` on two `whileStepM` loops with permuted/different-arity tuple state,
     distinct exit inductive types, shifted `SymId`s, and `SBFM 0 31` vs `signExtend`.
  6. Alloca split/merge (`[256, 4]` vs `[260]`) via `AllocaSplitMergeRel` + read/write offset
     preservation + `EnvRelFrame`.
  7. Strict axiom pinning (`[propext, Classical.choice, Quot.sound]`).
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 AtomSep VDec.IR VDec.Extract VDec.High VDec.Transfer

/-! ## 1. Signed Bitfield Normalization (`vdec_norm`) -/

theorem sbfm_sxtw_vdec_norm_test (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 31 = (src.truncate 32).signExtend 64 := by
  vdec_norm

theorem sbfm_sxtb_sxth_vdec_norm_test (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 7 = (src.truncate 8).signExtend 64 ∧
    Arm64.evalBitfield .W64 .SBFM dst src 0 15 = (src.truncate 16).signExtend 64 ∧
    Arm64.evalBitfield .W32 .SBFM dst src 0 7 = ((src.truncate 8).signExtend 32).zeroExtend 64 ∧
    Arm64.evalBitfield .W32 .SBFM dst src 0 15 = ((src.truncate 16).signExtend 32).zeroExtend 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> vdec_norm

theorem sbfm_sxtw_trunc32_vdec_norm_test (dst src : BitVec 64) :
    (Arm64.evalBitfield .W64 .SBFM dst src 0 31).truncate 32 = src.truncate 32 := by
  vdec_norm

/-! ## 2. `MProgTypedRefines` Loop-Bridge Combinators -/

theorem typed_refines_ite_call_test (c : Bool) (sym : SymId) (x : BitVec 64)
    (dead : List Val → MProg (BitVec 64)) :
    MProgTypedRefines
      (if c then (doCall1 sym [.i64 x]).bind (fun r => .ret (r + 1#64)) else .ret x)
      (if c then .call sym [.i64 x] 1 (fun | [.i64 r] => .ret (r + 1#64) | rv => dead rv)
       else .ret x) := by
  refine MProgTypedRefines.ite_congr (fun _ => ?_) (fun _ => .refl _)
  exact MProgTypedRefines.call_doCall1 (fun r => MProgTypedRefines.of_eq rfl)

/-! ## 3. Test 1 — Distinct `CalleeEnv` (`SymId` Remapping `0 ↦ 2`) -/

def helperSpec : IRCallSpec :=
  { pre := fun _ => emp
    post := fun _ rv => ⌜rv.length = 1⌝ }

def dummySpec : IRCallSpec :=
  { pre := fun _ => emp
    post := fun _ _ => emp }

def cEnvSrc : CalleeEnv :=
  { symAddr := fun _ => 0#64
    hasCall := fun sid sp => sid = 0 ∧ sp = helperSpec
    hasCallAddr := fun _ _ => False }

def cEnvBin : CalleeEnv :=
  { symAddr := fun _ => 0#64
    hasCall := fun sid sp =>
      (sid = 0 ∧ sp = dummySpec) ∨
      (sid = 1 ∧ sp = dummySpec) ∨
      (sid = 2 ∧ sp = helperSpec)
    hasCallAddr := fun _ _ => False }

private theorem cEnv_map_0_to_2 : ∀ sp, cEnvSrc.hasCall 0 sp → cEnvBin.hasCall 2 sp := by
  intro sp ⟨_, hsp⟩
  exact Or.inr (Or.inr ⟨rfl, hsp⟩)

theorem crossOpt_symId_remap_test (x : BitVec 64) :
    MProgSimEnv cEnvSrc cEnvBin [] [] Eq Eq
      ((doCall1 0 [.i64 x]).bind fun r =>
        if r == 0#64 then .ret (x + 1#64) else (doCall1 0 [.i64 r]).bind fun r2 => .ret r2)
      ((doCall1 2 [.i64 x]).bind fun r =>
        if r == 0#64 then .ret (x + 1#64) else (doCall1 2 [.i64 r]).bind fun r2 => .ret r2) := by
  have hEF : EnvRelFrame [] [] Eq := EnvRelFrame.eq []
  have hmap := cEnv_map_0_to_2
  vdec_tv_mprog_env

/-! ## 4. Test 2 — `call_right_spec` (`memset` Call on Target vs Inline Byte Stores on Source) -/

def memset4Spec (ptr : BitVec 64) : IRCallSpec :=
  { pre := fun args =>
      ⌜args = [.i64 ptr, .i64 0#64, .i64 4#64]⌝ ∗ ptsToUninit ptr 4
    post := fun _ rv =>
      ⌜rv = [.i64 ptr]⌝ ∗ ptsTo ptr .full [0#8, 0#8, 0#8, 0#8] }

def cEnvMemset (ptr : BitVec 64) : CalleeEnv :=
  { symAddr := fun _ => 0#64
    hasCall := fun sid sp => sid = 1 ∧ sp = memset4Spec ptr
    hasCallAddr := fun _ _ => False }

def inlineZero4 (ptr : BitVec 64) : MProg Unit :=
  MProg.writeMem ptr [0#8]
    (MProg.writeMem (ptr + 1#64) [0#8]
      (MProg.writeMem (ptr + 2#64) [0#8]
        (MProg.writeMem (ptr + 3#64) [0#8] (.ret ()))))

def zero4RRel (ptr : BitVec 64) (rwSrc rwBin : List RWRegion) : Prop :=
  rwSrc = rwBin ∧ ∃ obs : List (Option (BitVec 8)), rwSrc = [(ptr, obs)] ∧ obs.length = 4

private theorem evalMProgPure_inlineZero4 (ptr : BitVec 64) (obs : List (Option (BitVec 8)))
    (hlen : obs.length = 4) :
    evalMProgPure [] (inlineZero4 ptr) [(ptr, obs)] =
      some ((), [RWRegion.init ptr [0#8, 0#8, 0#8, 0#8]]) := by
  rcases obs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have h1 : (ptr + 1#64 - ptr).toNat = 1 := bv64_sub_add_ofNat_toNat ptr (by decide)
  have h2 : (ptr + 2#64 - ptr).toNat = 2 := bv64_sub_add_ofNat_toNat ptr (by decide)
  have h3 : (ptr + 3#64 - ptr).toNat = 3 := bv64_sub_add_ofNat_toNat ptr (by decide)
  simp [inlineZero4, evalMProgPure, writeRWRegions, writeOptSlice, RWRegion.init, h1, h2, h3]

theorem crossOpt_call_right_memset_test (ptr : BitVec 64) :
    MProgSimEnv cEnvSrc (cEnvMemset ptr) [] [] (zero4RRel ptr) Eq
      ((inlineZero4 ptr).bind fun _ => .ret ptr)
      ((doCall1 1 [.i64 ptr, .i64 0#64, .i64 4#64]).bind fun r0 => .ret r0) := by
  refine MProgSimEnv.call_right_doCall1_spec
    (specBin := memset4Spec ptr)
    (PostVal := fun _ r0 => r0 = ptr)
    ⟨rfl, rfl⟩ ?_ ?_
  · intro rwSrc rwBin ⟨hEq, obs, hRw, hlen⟩
    subst hEq; subst hRw
    refine ⟨(), [RWRegion.init ptr [0#8, 0#8, 0#8, 0#8]], emp,
      fun _ => [RWRegion.init ptr [0#8, 0#8, 0#8, 0#8]],
      evalMProgPure_inlineZero4 ptr obs hlen, ?_, ?_⟩
    · simp only [rwRegionsOwn, regionsOwn, sepConj_emp, memset4Spec]
      have h1 : rwBytesOwn ptr obs ⊢ |==> ptsToUninit ptr 4 := by
        simpa [hlen] using rwBytesOwn_to_ptsToUninit ptr obs
      exact Entails.trans h1 (bupd_mono (pure_sepConj_intro_left trivial Entails.rfl))
    · intro r0
      refine ⟨?_, ?_⟩
      · simp only [memset4Spec, rwRegionsOwn, regionsOwn, sepConj_emp]
        refine pure_sepConj_elim_left fun hrv => ?_
        have hr0 : r0 = ptr := by simpa using hrv
        have h1 : ptsTo ptr .full [0#8, 0#8, 0#8, 0#8] ⊢
            rwBytesOwn ptr ([0#8, 0#8, 0#8, 0#8].map some) :=
          ptsTo_to_rwBytesOwn ptr [0#8, 0#8, 0#8, 0#8]
        exact Entails.trans h1
          (Entails.trans (Entails.trans (pure_sepConj_intro_left hr0 Entails.rfl) (by sep_perm))
            (bupd_intro _))
      · intro _
        exact ⟨rfl, [0#8, 0#8, 0#8, 0#8].map some, rfl, rfl⟩
  · intro _ r0 hr0
    exact MProgSimEnv.ret hr0.symm

/-! ## 5. Test 3 — `sim_whileStepM_rel` (Permuted Tuple State + Distinct Exit Types + `SBFM 0 31`) -/

inductive SrcLoopExit where
  | ok (val : BitVec 64)
  deriving DecidableEq

inductive BinLoopExit where
  | finished (val : BitVec 64)
  | aborted
  deriving DecidableEq

def loopStepSrc (s : BitVec 64 × BitVec 64) :
    MProg (LoopStep (BitVec 64 × BitVec 64) SrcLoopExit) :=
  let (acc, cnt) := s
  if cnt == 0#64 then
    .ret (.done (.ok acc))
  else
    (doCall1 0 [.i64 (Arm64.evalBitfield .W64 .SBFM 0#64 acc 0 31)]).bind fun r =>
      .ret (.cont (acc + r, cnt - 1#64))

def loopStepBin (s : BitVec 64 × BitVec 64 × BitVec 64) :
    MProg (LoopStep (BitVec 64 × BitVec 64 × BitVec 64) BinLoopExit) :=
  let (cnt, tag, acc) := s
  if cnt == 0#64 then
    .ret (.done (.finished acc))
  else
    (doCall1 2 [.i64 ((acc.truncate 32).signExtend 64)]).bind fun r =>
      .ret (.cont (cnt - 1#64, tag + 1#64, acc + r))

def loopStateRel (s₁ : BitVec 64 × BitVec 64)
    (s₂ : BitVec 64 × BitVec 64 × BitVec 64) : Prop :=
  s₁.1 = s₂.2.2 ∧ s₁.2 = s₂.1

def loopExitRel (e₁ : SrcLoopExit) (e₂ : BinLoopExit) : Prop :=
  match e₁, e₂ with
  | .ok v₁, .finished v₂ => v₁ = v₂
  | _, _ => False

theorem crossOpt_whileStepM_rel_test (fuel : Nat) (acc cnt tag : BitVec 64) :
    MProgSimEnv cEnvSrc cEnvBin [] [] Eq loopExitRel
      (whileStepM loopStepSrc fuel (acc, cnt))
      (whileStepM loopStepBin fuel (cnt, tag, acc)) := by
  refine sim_whileStepM_rel loopStateRel loopExitRel loopStepSrc loopStepBin ?_ ⟨rfl, rfl⟩
  intro ⟨acc1, cnt1⟩ ⟨cnt2, tag2, acc2⟩ ⟨hacc, hcnt⟩
  subst hacc; subst hcnt
  simp only [loopStepSrc, loopStepBin]
  have hEF : EnvRelFrame [] [] Eq := EnvRelFrame.eq []
  have hmap := cEnv_map_0_to_2
  refine MProgSimEnv.ite (fun _ => MProgSimEnv.ret rfl) (fun _ => ?_)
  vdec_norm
  refine MProgSimEnv.bind (MProgSimEnv.doCall1_map hEF hmap) ?_
  intro r1 r2 hr
  subst hr
  exact MProgSimEnv.ret ⟨rfl, rfl⟩

/-! ## 6. Test 4 — Alloca Split/Merge (`[256, 4]` vs `[260]`) -/

def allocaSplitMergeProg (b0 : BitVec 64) (vByte : BitVec 8) (vWord : List (BitVec 8)) :
    MProg (BitVec 64) :=
  MProg.writeMem (b0 + 12#64) [vByte]
    (MProg.writeMem (b0 + BitVec.ofNat 64 256) vWord
      (MProg.readMem (b0 + 12#64) .B8 fun bs0 =>
        MProg.readMem (b0 + BitVec.ofNat 64 256) .W32 fun bs1 =>
          .ret ((bs0.getD 0 0#8).zeroExtend 64 + (Arm64.word32OfBytesLE bs1 0).zeroExtend 64)))

def splitMerge256_4 (b0 : BitVec 64) (rwSrc rwBin : List RWRegion) : Prop :=
  ∃ obs0 obs1 rest,
    obs0.length = 256 ∧
    obs1.length = 4 ∧
    rwSrc = (b0, obs0) :: (b0 + BitVec.ofNat 64 256, obs1) :: rest ∧
    rwBin = (b0, obs0 ++ obs1) :: rest

theorem crossOpt_alloca_split_merge_envRelFrame (b0 : BitVec 64) :
    EnvRelFrame [] [] (AllocaSplitMergeRel b0 256 4) :=
  AllocaSplitMergeRel.envRelFrame [] (by decide)

theorem crossOpt_alloca_split_merge_test (b0 : BitVec 64) (vByte : BitVec 8)
    (vWord : List (BitVec 8)) (hwLen : vWord.length = 4) :
    MProgSimEnv cEnvSrc cEnvBin [] [] (splitMerge256_4 b0) Eq
      (allocaSplitMergeProg b0 vByte vWord)
      (allocaSplitMergeProg b0 vByte vWord) := by
  have h12 : (b0 + 12#64 - b0).toNat = 12 := bv64_sub_add_ofNat_toNat b0 (by decide)
  have h256 : (b0 + BitVec.ofNat 64 256 - b0).toNat = 256 := bv64_sub_add_ofNat_toNat b0 (by decide)
  have h0_256 : (b0 + BitVec.ofNat 64 256 - (b0 + BitVec.ofNat 64 256)).toNat = 0 := by simp
  simp only [allocaSplitMergeProg]
  refine MProgSimEnv.writeMem ?_ ?_
  · rintro rwSrc rwBin rwSrc' ⟨obs0, obs1, rest, hl0, hl1, rfl, rfl⟩ hwSrc
    obtain ⟨obs0', hl0', hwS, hwB, _⟩ :=
      AllocaSplitMergeRel.writeRWRegions_slot0 (b0 := b0) (addr := b0 + 12#64) (n0 := 256)
        (n1 := 4) (obs0 := obs0) (obs1 := obs1) (rest := rest) (patch := [vByte])
        hl0 hl1 (by rw [h12]; simp)
    have hEq : rwSrc' = (b0, obs0') :: (b0 + BitVec.ofNat 64 256, obs1) :: rest :=
      Option.some.inj (hwSrc.symm.trans hwS)
    subst hEq
    exact ⟨(b0, obs0' ++ obs1) :: rest, hwB, obs0', obs1, rest, hl0', hl1, rfl, rfl⟩
  refine MProgSimEnv.writeMem ?_ ?_
  · rintro rwSrc rwBin rwSrc' ⟨obs0, obs1, rest, hl0, hl1, rfl, rfl⟩ hwSrc
    obtain ⟨obs1', hl1', hwS, hwB, _⟩ :=
      AllocaSplitMergeRel.writeRWRegions_slot1 (b0 := b0) (addr := b0 + BitVec.ofNat 64 256)
        (n0 := 256) (n1 := 4) (obs0 := obs0) (obs1 := obs1) (rest := rest) (patch := vWord)
        hl0 hl1 (by omega) (by rw [h0_256]; omega) (by rw [h256, h0_256])
    have hEq : rwSrc' = (b0, obs0) :: (b0 + BitVec.ofNat 64 256, obs1') :: rest :=
      Option.some.inj (hwSrc.symm.trans hwS)
    subst hEq
    exact ⟨(b0, obs0 ++ obs1') :: rest, hwB, obs0, obs1', rest, hl0, hl1', rfl, rfl⟩
  refine MProgSimEnv.readMem_rw ?_ fun bs0 => ?_
  · rintro rwSrc rwBin bs ⟨obs0, obs1, rest, hl0, _, rfl, rfl⟩ hr
    simp only [readStateMem] at hr ⊢
    rw [AllocaSplitMergeRel.readRWRegions_slot0 hl0 (by rw [h12]; decide)]
    exact hr
  refine MProgSimEnv.readMem_rw ?_ fun bs1 => ?_
  · rintro rwSrc rwBin bs ⟨obs0, obs1, rest, hl0, hl1, rfl, rfl⟩ hr
    simp only [readStateMem] at hr ⊢
    rw [AllocaSplitMergeRel.readRWRegions_slot1 hl0 hl1 (by rw [h0_256]; decide)
      (by rw [h256, h0_256])]
    exact hr
  exact MProgSimEnv.ret rfl

/-! ## 7. Test 5 — Alignment-Agnostic Alloca Bounds (`off = 4`, `allAllocasAligned8 = false`) -/

/-- A 4-byte-aligned C/Rust stack frame (`off = 4, sz = 12`, `off = 28, sz = 4`)
    satisfies `allAllocasNonNull` even though `allAllocasAligned8 = false`, and
    `allocaBaseOf_nonNull` proves both alloca bases are non-null. -/
theorem crossOpt_alloca_bounds_unaligned4_test (sp0 : BitVec 64)
    (hlo : 48 ≤ sp0.toNat) :
    let lay : VDec.Lift.FrameLayout :=
      { frameSize := 48
        maxCalleeStack := 0
        regions := [.pad 0 4, .alloca 0 4 12, .pad 16 12, .alloca 1 28 4, .pad 32 16] }
    lay.checkValid = true ∧
    lay.allAllocasAligned8 = false ∧
    lay.allAllocasNonNull = true ∧
    ∀ i sz, lay.allocaSizes[i]? = some sz →
      0 < sz ∧ VDec.Lift.allocaBaseOf lay sp0 i ≠ 0#64 := by
  refine ⟨by decide, by decide, by decide, fun i sz hi => ?_⟩
  exact VDec.Lift.allocaBaseOf_nonNull (by decide) (by decide) hlo hi

/-! ## 8. Strict 3-Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/--
info: 'VDec.Testing.CrossOpt.sbfm_sxtw_vdec_norm_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sbfm_sxtw_vdec_norm_test

/--
info: 'VDec.Testing.CrossOpt.crossOpt_symId_remap_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms crossOpt_symId_remap_test

/--
info: 'VDec.Testing.CrossOpt.crossOpt_call_right_memset_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms crossOpt_call_right_memset_test

/--
info: 'VDec.Testing.CrossOpt.crossOpt_whileStepM_rel_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms crossOpt_whileStepM_rel_test

/--
info: 'VDec.Testing.CrossOpt.crossOpt_alloca_split_merge_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms crossOpt_alloca_split_merge_test

/--
info: 'VDec.Testing.CrossOpt.crossOpt_alloca_bounds_unaligned4_test' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms crossOpt_alloca_bounds_unaligned4_test

/--
info: 'VDec.Transfer.liftFnAtom_crossOpt_monadic_sound_alloca_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VDec.Transfer.liftFnAtom_crossOpt_monadic_sound_alloca_bounds

/--
info: 'VDec.Transfer.liftFnAtom_crossOpt_monadic_sret_sound_alloca_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VDec.Transfer.liftFnAtom_crossOpt_monadic_sret_sound_alloca_bounds

end VDec.Testing.CrossOpt
