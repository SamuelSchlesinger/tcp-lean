/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.Core
public import ProofLib.IPM.Core
public import ProofLib.Effects.Theory
public import ProofLib.BV.EvalPure
public import ProofLib.BV.MemEval

/-!
# Traced Weakest Preconditions, Mode Bundles, ISA Steppers, & Loop Combinators (`ProofLib.Effects.Hoare`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: Ergonomic separation-logic layer over `ExecAtEff` / `ReachesEff` and orthogonal
  effect channels:
  1. First-class weakest precondition `WpAtEff` (`reachesEff_iff_wpAtEff`, `ElimBupd` integration
     with `ProofLib.IPM`), plus single-destination `ReachesEffAt`.
  2. Persistent mode bundles (`ctModeCtx`, `ctUnboundedCtx`, `memOnlyCtx`, `syscOnlyCtx`) so proofs
     pay zero framing churn for unused channels.
  3. Full-ISA pure, `UDIV`/`SDIV`, `MSR DIT`, `MRS TPIDR_EL0`, scalar/pair/literal/SIMD load &
     store (`evalMemReadEff?`/`evalMemWriteEff?`), and Linux syscall steppers across CT,
     memory-bound, and syscall-equivalence modes.
  4. Compositional existential CT and additive memory-credit loop combinators (`ct_nat_loop`,
     `mem_nat_loop`, `ct_mem_nat_loop`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-! ## 1. Weakest Precondition `WpAtEff`, IPM Integration, & `ReachesEffAt` -/

/-- First-class weakest precondition for traced execution (`ExecAtEff`):
    `WpAtEff onExit pc Q := (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc`. -/
@[expose] def WpAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (Q : BitVec 64 → SepProp) : SepProp :=
  (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc

theorem reachesEff_iff_wpAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} :
    ReachesEff onExit pc P Q ↔ (P ⊢ WpAtEff onExit pc Q) := by
  rw [ReachesEff.iff_execAtEff]
  unfold WpAtEff
  exact ⟨sepImp_intro, sepImp_elim⟩

theorem wpAtEff_of_reachesEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : ReachesEff onExit pc P Q) :
    P ⊢ WpAtEff onExit pc Q :=
  reachesEff_iff_wpAtEff.mp h

theorem reachesEff_of_wpAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : P ⊢ WpAtEff onExit pc Q) :
    ReachesEff onExit pc P Q :=
  reachesEff_iff_wpAtEff.mpr h

instance instElimBupdExecAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    ElimBupd (ExecAtEff onExit pc) where
  elim_bupd := ExecAtEff.bupd

instance instElimBupdWpAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (Q : BitVec 64 → SepProp) : ElimBupd (WpAtEff onExit pc Q) := by
  unfold WpAtEff
  infer_instance

theorem wpAtEff_mono {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q1 Q2 : BitVec 64 → SepProp} (h : ∀ pc', Q1 pc' ⊢ Q2 pc') :
    WpAtEff onExit pc Q1 ⊢ WpAtEff onExit pc Q2 :=
  wpAtEff_of_reachesEff
    (ReachesEff.conseq Entails.rfl (reachesEff_of_wpAtEff Entails.rfl) h)

theorem wpAtEff_frame {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} (R : SepProp) :
    (WpAtEff onExit pc Q ∗ R) ⊢ WpAtEff onExit pc (fun pc' => Q pc' ∗ R) :=
  wpAtEff_of_reachesEff (ReachesEff.frame R (reachesEff_of_wpAtEff Entails.rfl))

theorem wpAtEff_bind {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {mid Q : BitVec 64 → SepProp} :
    (WpAtEff onExit pc mid ∗ (∀ₛ pc', mid pc' -∗ WpAtEff onExit pc' Q)) ⊢
      WpAtEff onExit pc Q := by
  refine wpAtEff_of_reachesEff ?_
  refine ReachesEff.bind (ReachesEff.frame _ (reachesEff_of_wpAtEff Entails.rfl)) fun pc' => ?_
  refine reachesEff_of_wpAtEff ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm (mid pc') _)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_elim Entails.rfl)

theorem wpAtEff_to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp}
    (hwp : P ⊢ WpAtEff onExit pc Q) (hcont : ∀ pc', Q pc' ⊢ ExecAtEff onExit pc') :
    P ⊢ ExecAtEff onExit pc :=
  ReachesEff.to_exec (reachesEff_of_wpAtEff hwp) hcont

/-- Single-destination shorthand for `ReachesEff`. -/
@[expose] def ReachesEffAt (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (P : SepProp) (nextPc : BitVec 64) (Q : SepProp) : Prop :=
  ReachesEff onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)

namespace ReachesEffAt

theorem refl {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} {P : SepProp} :
    ReachesEffAt onExit pc P pc P :=
  ReachesEff.refl

theorem conseq {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P P' Q Q' : SepProp} (hpre : P' ⊢ P) (h : ReachesEffAt onExit pc P nextPc Q)
    (hpost : Q ⊢ Q') : ReachesEffAt onExit pc P' nextPc Q' :=
  ReachesEff.conseq hpre h (fun _ => sepConj_mono_right _ hpost)

theorem frame {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (R : SepProp) (h : ReachesEffAt onExit pc P nextPc Q) :
    ReachesEffAt onExit pc (P ∗ R) nextPc (Q ∗ R) :=
  ReachesEff.conseq Entails.rfl (ReachesEff.frame R h) (fun _ => by rw [sepConj_assoc]; exact Entails.rfl)

theorem bind {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 pc2 : BitVec 64}
    {P Q R : SepProp}
    (h1 : ReachesEffAt onExit pc P pc1 Q) (h2 : ReachesEffAt onExit pc1 Q pc2 R) :
    ReachesEffAt onExit pc P pc2 R :=
  ReachesEff.bind_at h1 h2

theorem to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (h : ReachesEffAt onExit pc P nextPc Q)
    (hcont : Q ⊢ ExecAtEff onExit nextPc) : P ⊢ ExecAtEff onExit pc :=
  ReachesEff.to_exec h (fun _ => ExecAtEff.pure_left fun hpc => hpc ▸ hcont)

theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P P' Q : SepProp} (hupd : P ⊢ |==> P') (h : ReachesEffAt onExit pc P' nextPc Q) :
    ReachesEffAt onExit pc P nextPc Q :=
  ReachesEff.bupd_left hupd h

theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {φ : Prop} {P Q : SepProp} (h : φ → ReachesEffAt onExit pc P nextPc Q) :
    ReachesEffAt onExit pc (⌜φ⌝ ∗ P) nextPc Q :=
  ReachesEff.pure_left h

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, ReachesEffAt onExit pc (Φ x) nextPc Q) :
    ReachesEffAt onExit pc (∃ₛ x, Φ x) nextPc Q :=
  ReachesEff.exists_left h

end ReachesEffAt

/-! ## 2. Persistent Mode Context Bundles -/

/-- Persistent context for constant-time + memory-access-bounded proofs
    (raw trace and syscall trace discarded; `ctTraceOwn` and `memCredits`/`memSpent` active). -/
@[expose] def ctModeCtx : SepProp :=
  effectsIgnored ∗ syscallTraceIgnored

instance sepPersistent_ctModeCtx : SepPersistent ctModeCtx := by
  unfold ctModeCtx; infer_instance

/-- Persistent context for constant-time-only proofs (unbounded memory access). -/
@[expose] def ctUnboundedCtx : SepProp :=
  effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded

instance sepPersistent_ctUnboundedCtx : SepPersistent ctUnboundedCtx := by
  unfold ctUnboundedCtx; infer_instance

/-- Persistent context for memory-access-bound-only proofs (raw, CT, and syscall channels discarded;
    no `ditOwn` needed). -/
@[expose] def memOnlyCtx : SepProp :=
  effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored

instance sepPersistent_memOnlyCtx : SepPersistent memOnlyCtx := by
  unfold memOnlyCtx; infer_instance

/-- Persistent context for syscall-equivalence proofs (raw and CT channels discarded, memory
    credits unbounded; `syscallTraceOwn` frames automatically across non-syscall instructions). -/
@[expose] def syscOnlyCtx : SepProp :=
  effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded

instance sepPersistent_syscOnlyCtx : SepPersistent syscOnlyCtx := by
  unfold syscOnlyCtx; infer_instance

private theorem bupd_sep (P Q : SepProp) :
    ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) :=
  Entails.trans (bupd_frame_r P (|==> Q))
    (Entails.trans (bupd_mono (bupd_frame_l P Q)) (Entails.of_eq (bupd_trans (P ∗ Q))))

/-- Enter `ctModeCtx` from the initial adequacy bundle (discarding `effectsOwn []` and
    `syscallTraceOwn []`). -/
theorem enter_ctModeCtx {B : Nat} :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
    |==> (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B) := by
  have h1 : (effectsOwn [] ∗ syscallTraceOwn []) ⊢ |==> ctModeCtx :=
    Entails.trans (sepConj_mono (effectsOwn_discard []) (syscallTraceOwn_discard [])) (bupd_sep _ _)
  have hrearr1 :
      (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
        ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
      ((effectsOwn [] ∗ syscallTraceOwn []) ∗
        (ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) := by
    refine Entails.of_eq ?_
    rw [sepConj_comm (ctTraceOwn []) _, ← sepConj_assoc, ← sepConj_assoc,
      sepConj_assoc (effectsOwn [] ∗ syscallTraceOwn []),
      sepConj_comm (ditOwn .full false ∗ memBoundCap B ∗ memCredits B) (ctTraceOwn [])]
  exact Entails.trans hrearr1 (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))

/-- Enter `ctUnboundedCtx` from the initial unbounded adequacy bundle. -/
theorem enter_ctUnboundedCtx :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memCreditsUnbounded) ⊢
    |==> (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false) := by
  have h1 : (effectsOwn [] ∗ syscallTraceOwn []) ⊢ |==> (effectsIgnored ∗ syscallTraceIgnored) :=
    Entails.trans (sepConj_mono (effectsOwn_discard []) (syscallTraceOwn_discard [])) (bupd_sep _ _)
  have hrearr1 :
      (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
        ditOwn .full false ∗ memCreditsUnbounded) ⊢
      ((effectsOwn [] ∗ syscallTraceOwn []) ∗
        (memCreditsUnbounded ∗ ctTraceOwn [] ∗ ditOwn .full false)) := by
    refine Entails.of_eq ?_
    rw [sepConj_comm (ctTraceOwn []) _, ← sepConj_assoc, ← sepConj_assoc,
      sepConj_assoc (effectsOwn [] ∗ syscallTraceOwn []),
      sepConj_comm (ditOwn .full false) memCreditsUnbounded,
      sepConj_assoc memCreditsUnbounded (ditOwn .full false) (ctTraceOwn []),
      sepConj_comm (ditOwn .full false) (ctTraceOwn [])]
  refine Entails.trans hrearr1 (Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  unfold ctUnboundedCtx
  exact Entails.of_eq (by simp only [sepConj_assoc])

/-- Enter `memOnlyCtx` from the initial budgeted adequacy bundle (discarding `effectsOwn []`,
    `ctTraceOwn []`, `syscallTraceOwn []`, and dropping `ditOwn`). -/
theorem enter_memOnlyCtx {B : Nat} :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
    |==> (memOnlyCtx ∗ memBoundCap B ∗ memCredits B) := by
  have h1 : (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn []) ⊢ |==> memOnlyCtx :=
    Entails.trans
      (sepConj_mono (effectsOwn_discard [])
        (Entails.trans (sepConj_mono (ctTraceOwn_discard []) (syscallTraceOwn_discard []))
          (bupd_sep _ _)))
      (bupd_sep _ _)
  have hdrop :
      (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
        ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
      ((effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn []) ∗
        (memBoundCap B ∗ memCredits B)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_elim_right (ditOwn .full false) _)))) ?_
    exact Entails.of_eq (by simp only [sepConj_assoc])
  exact Entails.trans hdrop (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))

/-- Enter `syscOnlyCtx` from the initial unbounded adequacy bundle (discarding `effectsOwn []`
    and `ctTraceOwn []`, dropping `ditOwn`, and keeping `syscallTraceOwn []`). -/
theorem enter_syscOnlyCtx :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memCreditsUnbounded) ⊢
    |==> (syscOnlyCtx ∗ syscallTraceOwn []) := by
  have h1 : (effectsOwn [] ∗ ctTraceOwn []) ⊢ |==> (effectsIgnored ∗ ctTraceIgnored) :=
    Entails.trans (sepConj_mono (effectsOwn_discard []) (ctTraceOwn_discard [])) (bupd_sep _ _)
  have hdrop :
      (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
        ditOwn .full false ∗ memCreditsUnbounded) ⊢
      ((effectsOwn [] ∗ ctTraceOwn []) ∗ (memCreditsUnbounded ∗ syscallTraceOwn [])) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_elim_right (ditOwn .full false) memCreditsUnbounded)))) ?_
    exact Entails.of_eq (by
      simp only [sepConj_assoc]
      rw [sepConj_comm (syscallTraceOwn []) memCreditsUnbounded])
  refine Entails.trans hdrop (Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  unfold syscOnlyCtx
  exact Entails.of_eq (by simp only [sepConj_assoc])

/-! ## 3. Pure, `UDIV`/`SDIV`, `MSR DIT`, & `MRS TPIDR_EL0` Steppers -/

private theorem writeReg_dit (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).dit = s.dit := by
  cases w <;> simp [CpuState.writeReg, CpuState.writeReg64]

/-- Fast decidable predicate for core integer ALU, branch, call, return, and division instructions
    whose `execInstPure` preserves `PSTATE.DIT`. -/
@[expose] def isPureAluBranch (inst : Instr) : Bool :=
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc2 .. | .dataProc3 .. | .crc32 .. => true
  | _ => false

theorem execInstPure_dit_of_isPureAluBranch {inst : Instr} (h : isPureAluBranch inst = true)
    (s : State) : (execInstPure inst s).dit = s.dit := by
  cases inst with
  | adr _ _ _ => simp [execInstPure, CpuState.advancePC, CpuState.writeReg64]
  | addSubImm _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubImm]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | logicalImm _ _ _ _ _ =>
    dsimp only [execInstPure, execLogicalImm]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | moveWide _ _ _ _ _ =>
    dsimp only [execInstPure, execMoveWide]; simp [CpuState.advancePC, writeReg_dit]
  | bitfield _ _ _ _ _ _ =>
    dsimp only [execInstPure, execBitfield]; simp [CpuState.advancePC, writeReg_dit]
  | extr _ _ _ _ _ =>
    dsimp only [execInstPure]; simp [CpuState.advancePC, writeReg_dit]
  | b _ => rfl
  | bl _ => rfl
  | br _ => rfl
  | blr _ => rfl
  | ret _ => rfl
  | nop => rfl
  | hint _ => rfl
  | barrier _ _ => rfl
  | bCond _ _ => dsimp only [execInstPure]; split <;> rfl
  | cbz _ _ _ _ => dsimp only [execInstPure]; split <;> split <;> rfl
  | tbz _ _ _ _ _ => dsimp only [execInstPure]; split <;> rfl
  | logicalShift _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execLogicalShift]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubShift _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubShift]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubExt _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubExt]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubCarry _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubCarry]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | condCompareReg _ _ _ _ _ _ =>
    dsimp only [execInstPure, execCondCompare]; split <;> first | (split <;> rfl) | rfl
  | condCompareImm _ _ _ _ _ _ =>
    dsimp only [execInstPure, execCondCompare]; split <;> first | (split <;> rfl) | rfl
  | condSelect _ _ _ _ _ _ =>
    dsimp only [execInstPure, execCondSelect]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc1 _ _ _ _ =>
    dsimp only [execInstPure, execDataProc1]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc2 _ _ _ _ _ =>
    dsimp only [execInstPure, execDataProc2]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc3 _ _ _ _ _ _ =>
    dsimp only [execInstPure, execDataProc3]; simp [CpuState.advancePC, writeReg_dit]
  | crc32 _ _ _ _ _ =>
    dsimp only [execInstPure]; simp [CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64]
  | _ => cases h

private theorem evalPure_to_state_eq {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {s : State} (hrun : s.status = .Running) (hpc : s.pc = pc) (hrb : MachineRegs.ofState s = rb)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hdit_eq : (execInstPure inst s).dit = s.dit) :
    let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
    s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧ s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧ s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧ s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit := by
  have hs := evalPureInstr?_sound (s := s) hpc (hrb ▸ heval)
  rw [hdit_eq] at hs
  dsimp only
  rw [hs]
  exact ⟨hrun, rfl, MachineRegs.ofState_applyToState _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalPure_not_svc {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    inst ≠ .system false 0#16 := by
  intro h; subst h; cases heval

/-- CT-mode pure/branch instruction step under `PSTATE.DIT = 1` (zero memory credits spent,
    zero syscall trace mutation; appends `[.pc pc]` to `ctTraceOwn ct0`). -/
theorem step_pure_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval)
  intro s hrun hpc hrb hdit
  have hst := evalPure_to_state_eq hrun hpc hrb heval (hdit_pres s)
  have hie : instEffects s (execInstPure inst s) inst = [] :=
    instEffects_dit_eq_nil_of_isCtPureNoEff hdit hpure
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- Memory-bound-only pure/branch instruction step (works for ANY `PSTATE.DIT` without needing
    `ditOwn` or `memCredits`!). -/
theorem step_pure_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff halign hdec
    (EffStep.mem_zero (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = 0)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ (evalPure_not_svc heval)
  intro s hrun hpc hrb _
  have hst := evalPure_to_state_eq hrun hpc hrb heval (hdit_pres s)
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  refine ⟨hst.1, hst.2.1, hst.2.2.1, ?_, hst.2.2.2⟩
  exact ⟨hsy0,
    by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add,
      memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩

/-- Syscall-equivalence pure/branch instruction step (`syscallTraceOwn` frames automatically,
    zero `ditOwn` needed). -/
theorem step_pure_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ syscOnlyCtx ∗ regsOwn rb)
      nextPc
      (syscOnlyCtx ∗ regsOwn rb') := by
  unfold syscOnlyCtx
  refine ReachesEff.step_pure_instr_eff halign hdec
    (EffStep.sysc_unchanged (Pdelta := fun d => syscallTrace d = []) (fun _ h => h))
    ?_ (evalPure_not_svc heval)
  intro s hrun hpc hrb _
  have hst := evalPure_to_state_eq hrun hpc hrb heval (hdit_pres s)
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hsy0, hst.2.2.2⟩

/-- CT-mode integer division (`UDIV`/`SDIV`) step under `PSTATE.DIT = 1`: emits
    `[.pc pc, .divOp w (op == .SDIV) (rb.readReg w rn) (rb.readReg w rm)]` (public operands
    succeed in CT proofs while secret operands fail equality). Zero memory credits spent. -/
theorem step_div_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {w : RegWidth} {op : DataProc2Op}
    {rd rn rm : Reg} {rb rb' : MachineRegs} {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.dataProc2 w op rd rn rm))
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : evalPureInstr? pc (.dataProc2 w op rd rn rm) rb = some (nextPc, rb')) :
    let ev := Effect.divOp w (op == .SDIV) (rb.readReg w rn) (rb.readReg w rm)
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, ev]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  intro ev
  refine ReachesEff.step_pure_instr_eff halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, ev])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval)
  intro s hrun hpc hrb hdit
  have hst := evalPure_to_state_eq hrun hpc hrb heval
    (execInstPure_dit_of_isPureAluBranch (inst := .dataProc2 w op rd rn rm) rfl s)
  have hread : ∀ r, s.readReg w r = rb.readReg w r := by
    intro r; subst hrb; exact (MachineRegs.readReg_ofState s w r).symm
  have hie : instEffects s (execInstPure (.dataProc2 w op rd rn rm) s) (.dataProc2 w op rd rn rm) = [ev] := by
    rw [instEffects_dit_divOp hdit hdiv, hread rn, hread rm]
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- CT-mode `MSR DIT, #<imm4>` step updating `ditOwn .full oldDit` to `ditOwn .full (imm4.getLsbD 0)`. -/
theorem step_msr_dit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit))
      (pc + 4#64)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .full (imm4.getLsbD 0)) :=
  ReachesEff.step_msr_dit_imm_eff halign hdec
    (EffStep.dit_write_ct (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    rfl

/-- Memory-bound-only `MSR DIT, #<imm4>` step (raw/CT channels ignored). -/
theorem step_msr_dit_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full oldDit))
      (pc + 4#64)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full (imm4.getLsbD 0)) :=
  ReachesEff.step_msr_dit_imm_eff halign hdec
    (EffStep.dit_write_ignored (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    rfl

/-- CT-mode `MRS Xt, TPIDR_EL0` step under `PSTATE.DIT = 1` (`mrs.xml` is outside Arm's
    `FEAT_DIT` list, so the read thread-pointer value is recorded in `.nonDit`). -/
theorem step_mrs_tpidr_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp dqDit : Dfrac} {tp : BitVec 64} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true) ∗
        (regsOwn rb ∗ tpidrOwn dqTp tp))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [ReachesEff.mrsWriteVal rt tp]]) ∗ ditOwn dqDit true) ∗
        (regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dqTp tp)) :=
  ReachesEff.step_mrs_tpidr_eff halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [ReachesEff.mrsWriteVal rt tp]])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    (fun _ _ => rfl)

/-! ## 4. Full-ISA Scalar, Pair, Literal, & SIMD Memory Load/Store Steppers -/

private theorem bv_add_ofNat_succ (addr : BitVec 64) (n : Nat) :
    addr + 1#64 + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add n 1).symm]

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allPerm p addr (n1 + n2) =
        (m.allPerm p addr n1 && m.allPerm p (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allPerm]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allPerm]
    rw [allPerm_add m p (addr + 1#64) n1 n2, bv_add_ofNat_succ, Bool.and_assoc]

private theorem allMetaReadable_add (m : Memory) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allMetaReadable addr (n1 + n2) =
        (m.allMetaReadable addr n1 && m.allMetaReadable (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allMetaReadable]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allMetaReadable]
    rw [allMetaReadable_add m (addr + 1#64) n1 n2, bv_add_ofNat_succ, Bool.and_assoc]

private theorem canRead_split {m : Memory} {ea : BitVec 64} {n : Nat}
    (h : m.canRead ea (n + n) = true) :
    m.canRead ea n = true ∧ m.canRead (ea + BitVec.ofNat 64 n) n = true := by
  simp only [Mem.canRead, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {n : Nat}
    (h : m.canWrite ea (n + n) = true) :
    m.canWrite ea n = true ∧ m.canWrite (ea + BitVec.ofNat 64 n) n = true := by
  simp only [Mem.canWrite, allPerm_add, Bool.and_eq_true] at h ⊢
  exact h

/-- Pure effect list emitted by a scalar, literal, pair, or SIMD load instruction (`LDR*`,
    `LDR` literal, `LDP`, `LDNP`, `LDR` SIMD, `LDR` SIMD literal, `LDP`/`LDNP` SIMD). -/
@[expose] def evalMemReadEff? (pc : BitVec 64) (inst : Instr) (rb : MachineRegs) :
    Option (List Effect) :=
  match inst with
  | .ldr _w sz _signed _rt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes]
  | .ldrLit w signed _rt offset =>
    let sz : MemWidth := if signed then .W32 else (w : MemWidth)
    some [.memRead (pc + offset) sz.bytes]
  | .ldp w signed _rt1 _rt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    let sz : MemWidth := pairMemWidth w signed
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .ldnp sz rn _rt _rt2 offset =>
    let ea := rb.readReg64 rn + offset
    let msz : MemWidth := match sz with | .X64 => .X64 | _ => .W32
    some [.memRead ea msz.bytes, .memRead (ea + BitVec.ofNat 64 msz.bytes) msz.bytes]
  | .ldrSimd sz _vt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes]
  | .ldrSimdLit sz _vt offset =>
    some [.memRead (pc + offset) sz.bytes]
  | .ldpSimd sz _vt1 _vt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .ldnpSimd sz _vt1 _vt2 rn offset =>
    let ea := rb.readReg64 rn + offset
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | _ => none

/-- Pure effect list emitted by a scalar, pair, or SIMD store instruction (`STR*`, `STP`, `STNP`,
    `STR` SIMD, `STP`/`STNP` SIMD). -/
@[expose] def evalMemWriteEff? (inst : Instr) (rb : MachineRegs) : Option (List Effect) :=
  match inst with
  | .str sz _rt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes]
  | .stp w _rt1 _rt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    let sz : MemWidth := pairMemWidth w false
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .stnp sz rn _rt _rt2 offset =>
    let ea := rb.readReg64 rn + offset
    let msz : MemWidth := match sz with | .X64 => .X64 | _ => .W32
    some [.memWrite ea msz.bytes, .memWrite (ea + BitVec.ofNat 64 msz.bytes) msz.bytes]
  | .strSimd sz _vt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes]
  | .stpSimd sz _vt1 _vt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .stnpSimd sz _vt1 _vt2 rn offset =>
    let ea := rb.readReg64 rn + offset
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | _ => none

private theorem evalMemReadEff?_sound {pc ea : BitVec 64} {inst : Instr} {rb : MachineRegs}
    {width : Nat} {effs : List Effect} {s s' : State}
    (hpc : s.pc = pc) (hrb : MachineRegs.ofState s = rb)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hcan : s.mem.canRead ea width = true) :
    instEffectsBase s s' inst = effs ∧
    memAccessBytes effs = width ∧
    syscallTrace effs = [] ∧
    ctTrace? effs = some effs ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hcan]
  | ldrLit w signed rt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hpc, hcan]
  | ldp w signed rt1 rt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    cases signed <;> cases w <;>
    · obtain ⟨hc1, hc2⟩ := canRead_split hcan
      simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hc1 hc2
      refine ⟨?_, by simp [memAccessBytes, pairMemWidth, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      simp [instEffectsBase, hsp', hea, pairMemWidth, MemWidth.bytes, hc1, hc2]
  | ldnp sz rn rt rt2 offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
      exact h1
    cases sz <;>
    · obtain ⟨hc1, hc2⟩ := canRead_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      refine ⟨?_, by simp [memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      simp [instEffectsBase, evalAddrMode, hsp', pairMemWidth, MemWidth.bytes, hc1, hc2]
  | ldrSimd sz vt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hcan]
  | ldrSimdLit sz vt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hpc, hcan]
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    obtain ⟨hc1, hc2⟩ := canRead_split hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hc1, hc2]
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
    obtain ⟨hc1, hc2⟩ := canRead_split hcan
    simp only [MachineRegs.readReg64_ofState] at hc1 hc2
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hc1, hc2]
  | _ => cases heff

private theorem evalMemWriteEff?_sound {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : MachineRegs} {newBs : List (BitVec 8)} {effs : List Effect} {s s' : State}
    (hrb : MachineRegs.ofState s = rb)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs)
    (hcan : s.mem.canWrite ea newBs.length = true) :
    instEffectsBase s s' inst = effs ∧
    memAccessBytes effs = newBs.length ∧
    syscallTrace effs = [] ∧
    ctTrace? effs = some effs ∧
    isDitCovered inst = true ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | str sz rt addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen : (encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 rt)).length = sz.bytes :=
      length_encodeMemSizedPure _ _
    rw [hlen] at hcan
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hcan]
  | stp w rt1 rt2 addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    cases w <;>
    · rw [List.length_append, length_encodeMemSizedPure, length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := canWrite_split hcan
      simp only [MemWidth.bytes] at hc1 hc2
      refine ⟨?_, by simp [memAccessBytes, length_encodeMemSizedPure, pairMemWidth, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      simp [instEffectsBase, hsp', hea, pairMemWidth, MemWidth.bytes, hc1, hc2]
  | stnp sz rn rt rt2 offset =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
      exact h1
    cases sz <;>
    · rw [List.length_append, length_encodeMemSizedPure, length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := canWrite_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      refine ⟨?_, by simp [memAccessBytes, length_encodeMemSizedPure, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      simp [instEffectsBase, evalAddrMode, hsp', pairMemWidth, MemWidth.bytes, hc1, hc2]
  | strSimd sz vt addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen : (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt)).length = sz.bytes :=
      length_encodeSimdSizedPure _ _
    rw [hlen] at hcan
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hcan]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen :
        (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt1) ++
         encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := canWrite_split hcan
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hea, hc1, hc2]
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
    have hlen :
        (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt1) ++
         encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := canWrite_split hcan
    simp only [MachineRegs.readReg64_ofState] at hc1 hc2
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    simp [instEffectsBase, hsp', hc1, hc2]
  | _ => cases heff

/-- CT + exact memory-credit step for ANY `FEAT_DIT`-covered scalar, pair, or SIMD load under
    `PSTATE.DIT = 1` (excludes non-DIT literal loads `LDR`/`LDRSW` literal). -/
theorem step_mem_read_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq bs))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq bs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_read_eff halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = width)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc
  intro s hrun hpc hrb hdit hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hsp had hlen hfin hcan hread8
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, hct, _⟩ := evalMemReadEff?_sound hpc hrb hsp had heff hcan'
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, literal, pair, or SIMD load (zero `ditOwn` needed!). -/
theorem step_mem_read_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {width : Nat} {bs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq bs))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq bs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_read_eff halign hdec
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = width)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc
  intro s hrun hpc hrb _ hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hsp had hlen hfin hcan hread8
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, _, _⟩ := evalMemReadEff?_sound hpc hrb hsp had heff hcan'
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = width := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-- CT + exact memory-credit step for ANY scalar, pair, or SIMD store onto `ptsTo ea .full oldBs`
    under `PSTATE.DIT = 1`. -/
theorem step_mem_write_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_write_eff halign hdec hlen
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = newBs.length)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc
  intro s hrun hpc hrb hdit hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hsp heval hcan
  obtain ⟨hbase, hm, hsy, hct, hditCov, _⟩ := evalMemWriteEff?_sound hrb hsp heval heff hcan
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-- CT + exact memory-credit step for ANY scalar, pair, or SIMD store initializing
    `ptsToUninit ea newBs.length` under `PSTATE.DIT = 1`. -/
theorem step_mem_write_uninit_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsToUninit ea newBs.length))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_write_uninit_eff halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = newBs.length)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc
  intro s hrun hpc hrb hdit hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hsp heval hcan
  obtain ⟨hbase, hm, hsy, hct, hditCov, _⟩ := evalMemWriteEff?_sound hrb hsp heval heff hcan
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, pair, or SIMD store onto `ptsTo ea .full oldBs`
    (zero `ditOwn` needed!). -/
theorem step_mem_write_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_write_eff halign hdec hlen
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = newBs.length)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc
  intro s hrun hpc hrb _ hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hsp heval hcan
  obtain ⟨hbase, hm, hsy, _, _, _⟩ := evalMemWriteEff?_sound hrb hsp heval heff hcan
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = newBs.length := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, pair, or SIMD store onto `ptsToUninit ea newBs.length`
    (zero `ditOwn` needed!). -/
theorem step_mem_write_uninit_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsToUninit ea newBs.length))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  refine ReachesEff.step_mem_write_uninit_eff halign hdec
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = newBs.length)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc
  intro s hrun hpc hrb _ hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hsp heval hcan
  obtain ⟨hbase, hm, hsy, _, _, _⟩ := evalMemWriteEff?_sound hrb hsp heval heff hcan
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = newBs.length := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl⟩

/-! ## 5. Linux Syscall Steppers (`read`, `write`, `exit_group`) -/

/-- Public CT projection of one `SYS_read` (`63`) on `stdin` (`fd = 0`, requested `rb.x2`, returned
    chunk length `k`, buffer address `rb.x1`) — note: completely independent of the read bytes! -/
@[expose] def ctReadStdinDelta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) : List Effect :=
  .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
    ((if k > 0 then [.memWrite rb.x1 k] else []) ++
     [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 k))])

/-- Public CT projection of one `SYS_write` (`64`) on `stdout` (`fd = 1`, length `k`, buffer
    address `rb.x1`) — note: `ctEffect?` zeroes the written bytes to `List.replicate k 0#8`! -/
@[expose] def ctWriteStdoutDelta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) : List Effect :=
  .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
    ((if k > 0 then [.memRead rb.x1 k] else []) ++
     [.syscall (.write 1#32 (some (List.replicate k 0#8)) (BitVec.ofNat 64 k))])

private theorem ctTrace?_write_stdout_delta (pc : BitVec 64) (rb : MachineRegs)
    (bs : List (BitVec 8)) :
    ctTrace? (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
       [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])) =
    some (ctWriteStdoutDelta pc rb bs.length) := by
  unfold ctWriteStdoutDelta
  by_cases h : bs.length > 0 <;>
    simp only [h, ↓reduceIte, List.cons_append, List.nil_append] <;>
    rfl

private theorem ctTrace?_read_stdin_delta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) :
    ctTrace? (ctReadStdinDelta pc rb k) = some (ctReadStdinDelta pc rb k) := by
  unfold ctReadStdinDelta
  by_cases h : k > 0 <;> simp [h, ctTrace?_cons, ctEffect?, ctTrace?_nil]

private theorem memAccessBytes_read_stdin_delta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) :
    memAccessBytes (ctReadStdinDelta pc rb k) = k := by
  unfold ctReadStdinDelta
  by_cases h : k > 0
  · simp [h, memAccessBytes]
  · have hk : k = 0 := by omega
    subst hk; simp [memAccessBytes]

private theorem memAccessBytes_write_stdout_delta (pc : BitVec 64) (rb : MachineRegs)
    (bs : List (BitVec 8)) :
    memAccessBytes (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
       [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])) = bs.length := by
  by_cases h : bs.length > 0
  · simp [h, memAccessBytes]
  · have hk : bs.length = 0 := by omega
    simp [hk, memAccessBytes]

/-- CT + exact memory-credit `SYS_read` (`63`) on `stdin` over `ptsToUninit`. -/
theorem step_sys_read_stdin_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits chunk.length) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
          syscallTraceIgnored ∗ memSpent chunk.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_eff halign hnr hfd
    (EffStep.ct_svc_spend (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by subst h; exact ctTrace?_read_stdin_delta pc rb chunk.length)
      (fun _ h => by subst h; exact memAccessBytes_read_stdin_delta pc rb chunk.length))
    rfl hmax hzero

/-- CT + exact memory-credit `SYS_read` (`63`) on `stdin` over initialized `ptsTo`. -/
theorem step_sys_read_stdin_ptsTo_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits chunk.length) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
          syscallTraceIgnored ∗ memSpent chunk.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_ptsTo_eff halign hnr hfd hlen
    (EffStep.ct_svc_spend (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by subst h; exact ctTrace?_read_stdin_delta pc rb chunk.length)
      (fun _ h => by subst h; exact memAccessBytes_read_stdin_delta pc rb chunk.length))
    rfl hmax hzero

/-- CT + exact memory-credit `SYS_write` (`64`) on `stdout`. Note that `ctWriteStdoutDelta` strips
    the written bytes `bs` automatically so secret outputs never enter the CT trace. -/
theorem step_sys_write_stdout_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits bs.length) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctWriteStdoutDelta pc rb bs.length) ∗
          syscallTraceIgnored ∗ memSpent bs.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
         ptsTo rb.x1 dq bs ∗
         stdoutStream (outBytes ++ bs))) :=
  ReachesEff.step_sys_write_stdout_eff halign hnr hfd hlen
    (EffStep.ct_svc_spend
      (Pdelta := fun d => d =
        .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
           [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))]))
      (fun _ h => by subst h; exact ctTrace?_write_stdout_delta pc rb bs)
      (fun _ h => by subst h; exact memAccessBytes_write_stdout_delta pc rb bs))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_read` (`63`) on `stdin` over `ptsToUninit`. -/
theorem step_sys_read_stdin_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_eff halign hnr hfd
    (EffStep.sysc_svc (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by
        subst h; unfold ctReadStdinDelta
        by_cases hgt : chunk.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_read` (`63`) on `stdin` over initialized `ptsTo`. -/
theorem step_sys_read_stdin_ptsTo_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_ptsTo_eff halign hnr hfd hlen
    (EffStep.sysc_svc (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by
        subst h; unfold ctReadStdinDelta
        by_cases hgt : chunk.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_write` (`64`) on `stdout`. -/
theorem step_sys_write_stdout_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.write 1#32 (some bs) (BitVec.ofNat 64 bs.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
         ptsTo rb.x1 dq bs ∗
         stdoutStream (outBytes ++ bs))) :=
  ReachesEff.step_sys_write_stdout_eff halign hnr hfd hlen
    (EffStep.sysc_svc
      (Pdelta := fun d => d =
        .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
           [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))]))
      (fun _ h => by
        subst h
        by_cases hgt : bs.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-! ## 6. Compositional Loop Combinators (`ct_nat_loop`, `mem_nat_loop`, `ct_mem_nat_loop`) -/

/-- Existential constant-time `Nat` loop combinator: if each iteration `i < n` executes from `pc`
    back to `pc` while advancing `ctTraceOwn ct0` by a secret-independent `ctStep i` (independent
    of the secret loop state `sec`), then `n` iterations advance `ctTraceOwn ct0` by a single
    existential public trace `ctDelta` without manually constructing a shadow trace list! -/
theorem ct_nat_loop {Sec : Type} {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n : Nat)
    (inv : Nat → Sec → SepProp)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Effect, ∀ (sec : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv i sec ∗ ctTraceOwn ct0)
          pc
          (inv (i + 1) (stepSec i sec) ∗ ctTraceOwn (ct0 ++ ctStep))) :
    ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
      ReachesEffAt onExit pc
        (inv 0 sec0 ∗ ctTraceOwn ct0)
        pc
        (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0) ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  suffices h : ∀ k (hk : k ≤ n),
      ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv 0 sec0 ∗ ctTraceOwn ct0)
          pc
          (inv k ((List.range k).foldl (fun s i => stepSec i s) sec0) ∗ ctTraceOwn (ct0 ++ ctDelta)) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], fun sec0 ct0 => ?_⟩
    simpa using ReachesEffAt.refl (onExit := onExit) (pc := pc) (P := inv 0 sec0 ∗ ctTraceOwn ct0)
  | succ k ih =>
    intro hle
    obtain ⟨ctPrev, hprev⟩ := ih (by omega)
    obtain ⟨ctOne, hone⟩ := hstep k (by omega)
    refine ⟨ctPrev ++ ctOne, fun sec0 ct0 => ?_⟩
    have h1 := hprev sec0 ct0
    have h2 := hone ((List.range k).foldl (fun s i => stepSec i s) sec0) (ct0 ++ ctPrev)
    have hfold : (List.range (k + 1)).foldl (fun s i => stepSec i s) sec0 =
        stepSec k ((List.range k).foldl (fun s i => stepSec i s) sec0) := by
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hfold, ← List.append_assoc]
    exact ReachesEffAt.bind h1 h2

/-- Additive memory-credit `Nat` loop combinator: if each iteration `i < n` spends `cost` memory
    credits and produces `memSpent cost`, then `n` iterations spend `memCredits (n * cost)` and
    produce `memSpent (n * cost)`. -/
theorem mem_nat_loop {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → SepProp)
    (hstep : ∀ i : Nat, i < n →
      ReachesEffAt onExit pc
        (inv i ∗ memCredits cost)
        pc
        (inv (i + 1) ∗ memSpent cost)) :
    ReachesEffAt onExit pc
      (inv 0 ∗ memCredits (n * cost))
      pc
      (inv n ∗ memSpent (n * cost)) := by
  suffices h : ∀ k (hk : k ≤ n),
      ReachesEffAt onExit pc
        (inv 0 ∗ memCredits (k * cost))
        pc
        (inv k ∗ memSpent (k * cost)) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.zero_mul, memCredits_zero, memSpent_zero]
    exact ReachesEffAt.refl
  | succ k ih =>
    intro hle
    have hmul : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost
    rw [hmul, memCredits_add, memSpent_add]
    have h1 := ReachesEffAt.frame (memCredits cost) (ih (by omega))
    have h2 := ReachesEffAt.frame (memSpent (k * cost)) (hstep k (by omega))
    refine ReachesEffAt.bind (ReachesEffAt.conseq (Entails.of_eq (by rw [sepConj_assoc])) h1
      (Entails.of_eq (by
        rw [sepConj_assoc, sepConj_comm (memSpent (k * cost)) (memCredits cost), ← sepConj_assoc]))) ?_
    exact ReachesEffAt.conseq Entails.rfl h2
      (Entails.of_eq (by rw [sepConj_assoc, sepConj_comm (memSpent cost) (memSpent (k * cost))]))

/-- Joint existential constant-time + additive memory-credit `Nat` loop combinator. -/
theorem ct_mem_nat_loop {Sec : Type} {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → Sec → SepProp)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Effect, ∀ (sec : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv i sec ∗ ctTraceOwn ct0 ∗ memCredits cost)
          pc
          (inv (i + 1) (stepSec i sec) ∗ ctTraceOwn (ct0 ++ ctStep) ∗ memSpent cost)) :
    ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
      ReachesEffAt onExit pc
        (inv 0 sec0 ∗ ctTraceOwn ct0 ∗ memCredits (n * cost))
        pc
        (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0) ∗
          ctTraceOwn (ct0 ++ ctDelta) ∗ memSpent (n * cost)) := by
  suffices h : ∀ k (hk : k ≤ n),
      ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv 0 sec0 ∗ ctTraceOwn ct0 ∗ memCredits (k * cost))
          pc
          (inv k ((List.range k).foldl (fun s i => stepSec i s) sec0) ∗
            ctTraceOwn (ct0 ++ ctDelta) ∗ memSpent (k * cost)) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], fun sec0 ct0 => ?_⟩
    simp only [Nat.zero_mul, memCredits_zero, memSpent_zero, List.append_nil]
    exact ReachesEffAt.refl
  | succ k ih =>
    intro hle
    obtain ⟨ctPrev, hprev⟩ := ih (by omega)
    obtain ⟨ctOne, hone⟩ := hstep k (by omega)
    refine ⟨ctPrev ++ ctOne, fun sec0 ct0 => ?_⟩
    have hmul : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost
    rw [hmul, memCredits_add, memSpent_add]
    have hfold : (List.range (k + 1)).foldl (fun s i => stepSec i s) sec0 =
        stepSec k ((List.range k).foldl (fun s i => stepSec i s) sec0) := by
      rw [List.range_succ, List.foldl_append]; rfl
    rw [hfold, ← List.append_assoc]
    have h1 := ReachesEffAt.frame (memCredits cost) (hprev sec0 ct0)
    have h2 := ReachesEffAt.frame (memSpent (k * cost))
      (hone ((List.range k).foldl (fun s i => stepSec i s) sec0) (ct0 ++ ctPrev))
    refine ReachesEffAt.bind
      (ReachesEffAt.conseq (Entails.of_eq (by simp only [sepConj_assoc])) h1
        (Entails.of_eq (by
          simp only [sepConj_assoc]
          rw [sepConj_comm (memSpent (k * cost)) (memCredits cost)]))) ?_
    exact ReachesEffAt.conseq (Entails.of_eq (by simp only [sepConj_assoc])) h2
      (Entails.of_eq (by
        simp only [sepConj_assoc]
        rw [sepConj_comm (memSpent cost) (memSpent (k * cost))]))

end AtomSep.Effects

end
