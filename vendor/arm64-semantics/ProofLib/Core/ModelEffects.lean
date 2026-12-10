/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
import ProofLib.Core.Model

/-!
# Effect-Trace Operational Model, Step Rules, & Adequacy (`ProofLib.Core.ModelEffects`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Core`).
- **Purpose**: Connects the core `StopTraceUR` effect-trace component (`ownEffects`) in
  `ProofLib.Core.World` to trusted `Arm64.StepsTrace` and `Arm64.Process.ProcessRunsTo` without
  impacting trace-unaware `ExecAtRaw` / `Reaches` proofs:
  1. Inductive traced safety witness `SafeRunEff` and `SafeRunEff.to_processRunsTo`.
  2. Continuation-passing traced execution anchor `ExecAtEffRaw`, `bupd_execAtEffRaw`,
     `execAtEffRaw_mono`, and generic single-step rule `step_exec_eff_raw`.
  3. Traced primitive step rules reusing `ProofLib.Core.Model`'s `MachineRelProp` machinery:
     `step_pure_instr_eff`, `step_mem_read_eff`, `step_mem_write_uninit_eff`, `step_mem_write_eff`,
     `step_sys_read_stdin_eff`, `step_sys_read_stdin_ptsTo_eff`, `step_sys_write_stdout_eff`, and
     `step_sys_exit_eff`.
  4. Adequacy (`adequacy_safeRunEff_raw`, `adequacy_processRunsTo_eff_raw`,
     `elf_loadState_adequacy_eff_raw`) bridging directly to core `ProcessRunsTo`.
-/

set_option autoImplicit false

@[expose] public section

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. Traced Inductive Total Safety (`SafeRunEff`) -/

/-- Inductive total-correctness witness over `Step Program.pureMem` accumulating the exact
    `stepEffects Program.pureMem s s'` trace prefix `eff`. -/
inductive SafeRunEff (onExit : ProcessOutcome → List Effect → Prop) :
    List Effect → State → Prop where
  | exited {eff : List Effect} {s : State} {code : BitVec 64}
      (hst : s.status = .Exited code)
      (hout : onExit (ProcessOutcome.ofState code s) eff) :
      SafeRunEff onExit eff s
  | signaled {eff : List Effect} {s : State} {sig : BitVec 7}
      (hst : s.status = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofSignal sig s) eff) :
      SafeRunEff onExit eff s
  | step {eff : List Effect} {s : State}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step Program.pureMem s s')
      (hnext : ∀ s', Step Program.pureMem s s' →
        SafeRunEff onExit (eff ++ stepEffects Program.pureMem s s') s') :
      SafeRunEff onExit eff s

namespace SafeRunEff

theorem mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Effect} {s : State}
    (h : SafeRunEff onExit1 eff s) : SafeRunEff onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_exits {onExit : ProcessOutcome → List Effect → Prop} {eff : List Effect} {s0 : State}
    (h : SafeRunEff onExit eff s0) :
    ∃ out tr, ProcessExitsWithTrace Program.pureMem s0 out tr ∧ onExit out (eff ++ tr) := by
  induction h with
  | exited hst hout =>
    exact ⟨_, [], ⟨_, .refl _, Or.inl ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | signaled hst hout =>
    exact ⟨_, [], ⟨_, .refl _, Or.inr ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨out, tr, ⟨sf, hsteps, hterm⟩, hout⟩ := ih s' hstep
    refine ⟨out, _, ⟨sf, .step hstep hsteps, hterm⟩, ?_⟩
    simpa [List.append_assoc] using hout

theorem stepsTrace_inv {onExit : ProcessOutcome → List Effect → Prop}
    {eff tr : List Effect} {s0 s' : State}
    (h : SafeRunEff onExit eff s0) (hsteps : StepsTrace Program.pureMem s0 s' tr) :
    SafeRunEff onExit (eff ++ tr) s' := by
  induction hsteps generalizing eff with
  | refl => simpa using h
  | @step s1 s2 s3 tr1 h1 _ ih =>
    cases h with
    | exited hst _ =>
      have hr := step_status_running h1; rw [hst] at hr; cases hr
    | signaled hst _ =>
      have hr := step_status_running h1; rw [hst] at hr; cases hr
    | step _ _ hnext =>
      have hres := ih (hnext _ h1)
      simpa [List.append_assoc] using hres

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost := by
  intro s' tr hsteps
  have hinv := h.stepsTrace_inv hsteps
  simp only [List.nil_append] at hinv
  cases hinv with
  | exited hst hout =>
    exact Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | signaled hst hout =>
    exact Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- `SafeRunEff` implies core trusted `ProcessRunsTo Program.pureMem` with `tracePost`. -/
theorem to_processRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost := by
  unfold ProcessRunsTo
  generalize heff : ([] : List Effect) = eff at h ⊢
  clear heff
  induction h with
  | exited hst hout =>
    exact .here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | signaled hst hout =>
    exact .here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | step hrun hprog _ ih =>
    exact .step hrun hprog ih

end SafeRunEff

/-! ## 2. Traced Execution Anchor `ExecAtEffRaw`, `EffFragStep`, & Generic Step Rule -/

/-- Continuation-passing traced execution anchor at `pc` in `UPred WorldUR`. -/
def ExecAtEffRaw (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    Iris.UPred WorldUR :=
  iprop(∀ (box : DiscreteVal StopPred) (tr : List State) (eff : List Effect)
      (memCap : Option Nat) (s : State),
    ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
    (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap) -∗
    |==> ⌜SafeRunEff onExit eff s⌝)

/-- `ExecAtEffRaw` absorbs leading basic updates (`|==> ExecAtEffRaw onExit pc ⊢ ExecAtEffRaw onExit pc`). -/
theorem bupd_execAtEffRaw {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRaw onExit pc) ⊢ ExecAtEffRaw onExit pc := by
  let Body := ExecAtEffRaw onExit pc
  change (|==> Body) ⊢ ExecAtEffRaw onExit pc
  unfold ExecAtEffRaw
  refine Iris.BI.forall_intro fun box => ?_
  refine Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.forall_intro fun eff => ?_
  refine Iris.BI.forall_intro fun memCap => ?_
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have h1 :
      iprop(((|==> Body) ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap)) ⊢
      iprop(|==> ((Body ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap))) :=
    (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
  refine h1.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  have hb : Body ⊢ iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
      (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap) -∗
      |==> ⌜SafeRunEff onExit eff s⌝) := by
    dsimp only [Body]
    unfold ExecAtEffRaw
    exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem execAtEffRaw_mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffRaw onExit1 pc ⊢ ExecAtEffRaw onExit2 pc := by
  let Body1 := ExecAtEffRaw onExit1 pc
  change Body1 ⊢ ExecAtEffRaw onExit2 pc
  unfold ExecAtEffRaw
  refine Iris.BI.forall_intro fun box => ?_
  refine Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.forall_intro fun eff => ?_
  refine Iris.BI.forall_intro fun memCap => ?_
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hb1 : Body1 ⊢ iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
      (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap) -∗
      |==> ⌜SafeRunEff onExit1 eff s⌝) := by
    dsimp only [Body1]
    unfold ExecAtEffRaw
    exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
  have h1 :
      iprop((Body1 ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff s.dit memCap)) ⊢
      iprop(|==> ⌜SafeRunEff onExit1 eff s⌝) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine h1.trans (Iris.BIUpdate.mono ?_)
  exact Iris.BI.pure_mono (SafeRunEff.mono himp)

private theorem getLast?_concat' (tr : List State) (s' : State) :
    (tr ++ [s']).getLast? = some s' := by
  induction tr with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

/-! ### Composable Channel Specifications (`EffFragStep` & `EffExitObsRaw`) -/

/-- Frame-preserving channel transition specification for one traced step emitting `delta`
    satisfying `Pdelta`, with `PSTATE.DIT` constrained by `Pdit` and updated by `ditNext`. -/
structure EffFragStep (Pdelta : List Effect → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (fPre fPost : EffFrag) : Prop where
  dit_ok : ∀ a : EffAuth, EffFragRel a fPre → Pdit a.dit
  upd : ∀ (eff delta : List Effect) (d : Bool) (memCap : Option Nat) (bf : EffFrag),
    Pdelta delta →
    EffFragRel ⟨eff, d, memCap⟩ (fPre • bf) →
    EffFragRel ⟨eff ++ delta, ditNext d, memCap⟩ (fPost • bf)

/-- Per-channel raw-effect slot transition. -/
inductive RawSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop where
  | own (eff delta : List Effect) (h : ∀ d, Pdelta d → d = delta) :
      RawSlotSpec Pdelta (.own eff) (.own (eff ++ delta))
  | ignored : RawSlotSpec Pdelta .ignored .ignored

/-- Per-channel constant-time trace slot transition. -/
inductive CtSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop where
  | own (ct ctD : List Effect) (h : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtSlotSpec Pdelta (.own ct) (.own (ct ++ ctD))
  | ignored : CtSlotSpec Pdelta .ignored .ignored

/-- Per-channel external syscall-trace slot transition. -/
inductive SyscSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List SyscallEvent) → TrackSlot (List SyscallEvent) → Prop where
  | own (st stD : List SyscallEvent) (h : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscSlotSpec Pdelta (.own st) (.own (st ++ stD))
  | ignored : SyscSlotSpec Pdelta .ignored .ignored
  | unchanged (h : ∀ d, Pdelta d → syscallTrace d = []) :
      SyscSlotSpec Pdelta .none .none

/-- Per-channel memory-access credit/spent transition. -/
inductive MemSlotSpec (Pdelta : List Effect → Prop) :
    MemCredit → NatAdd → MemCredit → NatAdd → Prop where
  | spend (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d = k) :
      MemSlotSpec Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨k⟩
  | spendLe (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d ≤ k) :
      MemSlotSpec Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨0⟩
  | unbounded :
      MemSlotSpec Pdelta .unbounded ⟨0⟩ .unbounded ⟨0⟩
  | zero (h : ∀ d, Pdelta d → memAccessBytes d = 0) :
      MemSlotSpec Pdelta (.finite 0) ⟨0⟩ (.finite 0) ⟨0⟩

/-- Per-channel `PSTATE.DIT` transition. -/
inductive DitSlotSpec :
    (Bool → Prop) → (Bool → Bool) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) → Prop where
  | any : DitSlotSpec (fun _ => True) id none none
  | read (dq : Iris.DFrac) (d : Bool) :
      DitSlotSpec (fun x => x = d) id
        (some (dq, Iris.toAgree ⟨d⟩)) (some (dq, Iris.toAgree ⟨d⟩))
  | write (oldDit newDit : Bool) :
      DitSlotSpec (fun x => x = oldDit) (fun _ => newDit)
        (some (.own 1, Iris.toAgree ⟨oldDit⟩)) (some (.own 1, Iris.toAgree ⟨newDit⟩))

/-- Assemble an `EffFragStep` from five orthogonal per-channel specifications. -/
theorem EffFragStep.of_channels {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {r1 r2 : TrackSlot (List Effect)} {c1 c2 : TrackSlot (List Effect)}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    {mc1 mc2 : MemCredit} {ms1 ms2 : NatAdd}
    {d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool))}
    (hr : RawSlotSpec Pdelta r1 r2)
    (hc : CtSlotSpec Pdelta c1 c2)
    (hs : SyscSlotSpec Pdelta s1 s2)
    (hm : MemSlotSpec Pdelta mc1 ms1 mc2 ms2)
    (hd : DitSlotSpec Pdit ditNext d1 d2) :
    EffFragStep Pdelta Pdit ditNext
      { eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 }
      { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } where
  dit_ok := fun a hrel => by
    cases hd with
    | any => trivial
    | read dq d =>
      have heq : (⟨d⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
    | write oldDit _ =>
      have heq : (⟨oldDit⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
  upd := fun eff delta d memCap bf hpd hrel => by
    rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hr with
      | own eff0 d0 heq =>
        obtain ⟨hbf, heff_eq⟩ := TrackSlot.op_own_frame_none h1
        change eff = eff0 at heff_eq
        change TrackSlot.Rel (fun e => eff ++ delta = e) (TrackSlot.own (eff0 ++ d0) • bf.eff)
        rw [hbf, heq delta hpd, heff_eq]
        exact rfl
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h1)
    · cases hc with
      | own ct0 ctD hct =>
        obtain ⟨hbf, hct_eq⟩ := TrackSlot.op_own_frame_none h2
        change TrackSlot.Rel (fun ct => ctTrace? (eff ++ delta) = some ct)
          (TrackSlot.own (ct0 ++ ctD) • bf.ct)
        rw [hbf]
        exact ctTrace?_append_some_world hct_eq (hct delta hpd)
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h2)
    · cases hs with
      | own st0 stD hsy =>
        obtain ⟨hbf, hst_eq⟩ := TrackSlot.op_own_frame_none h3
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          (TrackSlot.own (st0 ++ stD) • bf.sysc)
        rw [hbf]
        change syscallTrace (eff ++ delta) = st0 ++ stD
        rw [syscallTrace_append_world, hst_eq, hsy delta hpd]
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h3)
      | unchanged hnil =>
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          ((TrackSlot.none : TrackSlot (List SyscallEvent)) • bf.sysc)
        rw [syscallTrace_append_world, hnil delta hpd, List.append_nil]
        exact h3
    · cases hd with
      | any => exact h4
      | read _ _ => exact h4
      | write oldDit newDit =>
        obtain ⟨hbf, _⟩ := dfracAgreeOptRel_op_own_one_frame_none h4
        change DfracAgreeOptRel newDit
          (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk newDit)) • bf.dit)
        rw [hbf]
        exact ⟨Iris.DFrac.valid_own_one, rfl⟩
    · exact h5
    · change MemCredit.Rel (memAccessBytes (eff ++ delta)) memCap (mc2 • bf.memCred)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        exact MemCredit.rel_spend h6
      | spendLe k hle =>
        have hmle := hle delta hpd
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.finite k • bf.memCred) at h6
          cases hbfc : bf.memCred with
          | finite f =>
            rw [hbfc] at h6
            change memAccessBytes eff + (k + f) ≤ B at h6
            change (memAccessBytes eff + memAccessBytes delta) + (0 + f) ≤ B
            omega
          | unbounded =>
            rw [hbfc] at h6
            exact False.elim h6
      | unbounded =>
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.unbounded • bf.memCred) at h6
          cases hbfc : bf.memCred <;> (rw [hbfc] at h6; exact False.elim h6)
      | zero hz =>
        rw [hz delta hpd, Nat.add_zero]
        exact h6
    · change (ms2 • bf.memSpent).val ≤ memAccessBytes (eff ++ delta)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change k + bf.memSpent.val ≤ memAccessBytes eff + k
        omega
      | spendLe _ _ | unbounded | zero _ =>
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change 0 + bf.memSpent.val ≤ memAccessBytes eff + memAccessBytes delta
        omega

/-- Frame-compatible exit observation `EffExitObsRaw fObs Pobs`: owning `ownEffFrag fObs` at
    termination guarantees `Pobs eff` for the accumulated effect trace `eff` prior to `SVC #0` exit. -/
structure EffExitObsRaw (fObs : EffFrag) (Pobs : List Effect → Prop) : Prop where
  extract : ∀ (eff : List Effect) (d : Bool) (memCap : Option Nat),
    EffFragRel ⟨eff, d, memCap⟩ fObs → Pobs eff

namespace EffExitObsRaw

theorem emp : EffExitObsRaw ({} : EffFrag) (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial⟩

theorem raw (eff : List Effect) :
    EffExitObsRaw { eff := .own eff } (fun e => e = eff) :=
  ⟨fun _ _ _ hr => hr.1⟩

theorem ct (ct : List Effect) :
    EffExitObsRaw { ct := .own ct } (fun e => ctTrace? e = some ct) :=
  ⟨fun _ _ _ hr => hr.2.1⟩

theorem sysc (st : List SyscallEvent) :
    EffExitObsRaw { sysc := .own st } (fun e => syscallTrace e = st) :=
  ⟨fun _ _ _ hr => hr.2.2.1⟩

theorem memBound (B : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩) }
      (fun e => memAccessBytes e ≤ B) :=
  ⟨fun e _ memCap hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    have hle : memAccessBytes e + 0 ≤ B := hr.2.2.2.2.2.1
    omega⟩

theorem memBoundCredits (B r : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }
      (fun e => memAccessBytes e + r ≤ B) :=
  ⟨fun e _ memCap hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    exact hr.2.2.2.2.2.1⟩

theorem memSpent (k : Nat) :
    EffExitObsRaw { memSpent := ⟨k⟩ } (fun e => k ≤ memAccessBytes e) :=
  ⟨fun _ _ _ hr => hr.2.2.2.2.2.2⟩

theorem sep {f1 f2 : EffFrag} {P1 P2 : List Effect → Prop}
    (h1 : EffExitObsRaw f1 P1) (h2 : EffExitObsRaw f2 P2) :
    EffExitObsRaw (f1 • f2) (fun e => P1 e ∧ P2 e) :=
  ⟨fun e d cap hr =>
    ⟨h1.extract e d cap (effFragRel_mono hr),
     h2.extract e d cap (effFragRel_mono (by rw [Iris.CMRA.comm]; exact hr))⟩⟩

end EffExitObsRaw

/-- Helper lifting a fixed-`nextPc` continuation into the universal `∀ pc'` continuation form. -/
private theorem cont_fixed_pc_eff {onExit : ProcessOutcome → List Effect → Prop}
    {nextPc : BitVec 64} {R Q : Iris.UPred WorldUR} :
    iprop((R ∗ Q) -∗ ExecAtEffRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (R ∗ (⌜pc' = nextPc⌝ ∗ Q)) -∗ ExecAtEffRaw onExit pc') := by
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  have h1 : iprop(R ∗ (⌜pc' = nextPc⌝ ∗ Q)) ⊢ iprop(⌜pc' = nextPc⌝ ∗ (R ∗ Q)) :=
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
  refine ((Iris.BI.sep_mono .rfl h1).trans
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      Iris.BI.sep_assoc.mp))).trans (pure_sep_elim_l fun hpc' => ?_)
  subst hpc'
  exact Iris.BI.wand_elim .rfl

/-- Unified relational single-step traced transition rule over any `EffFragStep Pdelta Pdit ditNext fPre fPost`. -/
theorem step_exec_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' inst)⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  let Cont : Iris.UPred WorldUR :=
    iprop(∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)
  change iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗ Cont) ⊢
    ExecAtEffRaw onExit pc
  unfold ExecAtEffRaw
  refine Iris.BI.forall_intro fun box => ?_
  refine Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.forall_intro fun eff0 => ?_
  refine Iris.BI.forall_intro fun memCap => ?_
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let onStop := box.val
  have hpure :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗ Cont) ∗
        ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp onStop tr true eff0 s.dit memCap)) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
        (((StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗
          (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗ Cont) ∗
          ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterp s ∗ StopTraceEffInterp onStop tr true eff0 s.dit memCap)) ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
          ((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗ Cont) ∗
            (StateInterp s ∗ StopTraceEffInterp onStop tr true eff0 s.dit memCap))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗ Cont) ⊢
        iprop(((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗ ownEffFrag fPre) ∗ Cont) := by
      have ha : iprop(ownEffFrag fPre ∗ P ∗ Cont) ⊢ iprop((P ∗ ownEffFrag fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc, _⟩ => ?_
  have hdit_agree :
      iprop(StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre) ⊢
      iprop(⌜Pdit s.dit⌝ ∗
        (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) :=
    assert_pure_l (stopTraceEffInterp_ownEffFrag_extract onStop tr eff0 s.dit memCap fPre
      fun hr => heff.dit_ok ⟨eff0, s.dit, memCap⟩ hr)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun hdit_ok => ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  have hfetch_pre :
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
        (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    refine assert_pure_l ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
    refine pure_sep_elim_l fun hrel_code => ?_
    apply Iris.BI.pure_intro
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UCMRA.unit) halign hdec (by
      rw [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
      exact hrel_code)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono hfetch_pre .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun hfetch => ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  refine SafeRunEff.step hrun (step_pureMem_exists_of_running hrun) fun s' hmstep => ?_
  have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat' tr s'
  let delta := stepEffects Program.pureMem s s'
  have hdelta_eq : delta = .pc pc :: instEffects s s' inst := by
    unfold delta stepEffects
    rw [hfetch, hpc]
  have hbranch :
      iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗
        (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunEff onExit (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep s hrun hpc hdit_ok hfetch s' hmstep
    have h1 :
        iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗
          (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont) ⊢
        iprop(|==> (((∃ nextPc : BitVec 64,
            ⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧ Pdelta delta⌝ ∗
            StateInterp s' ∗ Q nextPc) ∗
          (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont)) := by
      have hstep' :
          iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          iprop(|==> ∃ nextPc : BitVec 64,
            ⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧ Pdelta delta⌝ ∗
            StateInterp s' ∗ Q nextPc) := by
        rw [hdelta_eq]; exact hstep_bupd
      exact (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep' .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧ Pdelta delta⌝ ∗
            StateInterp s' ∗ Q nextPc) ∗
          (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont) ⊢
        iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧ Pdelta delta⌝ ∗
          (((StateInterp s' ∗ Q nextPc) ∗
            (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre) ⊢
        iprop(|==> (StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap ∗
          ownEffFrag fPost)) := by
      rw [hdit']
      exact stopTraceEffInterp_step_update_general onStop tr eff0 delta s.dit (ditNext s.dit)
        memCap s' fPre fPost (fun bf hr => heff.upd eff0 delta s.dit memCap bf hpd hr)
    have h2 :
        iprop(((StateInterp s' ∗ Q nextPc) ∗
          (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterp s' ∗ Q nextPc) ∗
          (StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap ∗
            ownEffFrag fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterp s' ∗ Q nextPc) ∗
            (StopTraceEffInterp onStop tr true eff0 s.dit memCap ∗ ownEffFrag fPre)) ⊢
          iprop(|==> ((StateInterp s' ∗ Q nextPc) ∗
            (StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap ∗
              ownEffFrag fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterp s' ∗ Q nextPc) ∗
          (StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap ∗
            ownEffFrag fPost)) ∗
          ((ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
        iprop(((ownEffFrag fPost ∗ Q nextPc) ∗
            ((ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ∗
          (StateInterp s' ∗ StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap)) := by
      have ha1 :
          iprop((StateInterp s' ∗ Q nextPc) ∗
            (StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap ∗
              ownEffFrag fPost)) ⊢
          iprop((StateInterp s' ∗
              StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap) ∗
            (ownEffFrag fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact .rfl
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFrag fPost ∗ Q nextPc) ∗
          ((ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
        iprop((StateInterp s' ∗ StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap) -∗
          |==> ⌜SafeRunEff onExit (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFrag fPost ∗ Q nextPc) ∗
            ((ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
          ExecAtEffRaw onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRaw onExit nextPc ⊢
          iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ -∗
            (StateInterp s' ∗ StopTraceEffInterp onStop (tr ++ [s']) true (eff0 ++ delta) s'.dit memCap) -∗
            |==> ⌜SafeRunEff onExit (eff0 ++ delta) s'⌝) := by
        unfold ExecAtEffRaw
        exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l ⟨hrun', hpc', hlast'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim) n x hA

/-- Deterministic non-`SVC #0` traced step rule over any `EffFragStep`. -/
theorem step_exec_eff_frag_det_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc ∧
                 (execInstPure inst s).dit = ditNext s.dit ∧
                 Pdelta (.pc pc :: instEffects s (execInstPure inst s) inst)⌝ ∗
                StateInterp (execInstPure inst s) ∗ Q nextPc))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign hdec heff fun s hrun hpc hdit hfetch s' hmstep => by
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
    exact hstep s hrun hpc hdit

/-- Machine-code word encoding `SVC #0` (`0xd4000001`). -/
abbrev svc0WordEff : BitVec 32 := 0xd4000001#32

/-- Relational traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign decode_svc0Word heff fun s hrun hpc hdit hfetch s' hmstep => by
    obtain ⟨sRaw, hsRaw, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    exact hstep s hrun hpc hdit sRaw hsRaw

/-- Deterministic traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_det_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
        ∃ s' : State,
          iprop(⌜∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s'⌝ ∗
            |==> ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                     Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                    StateInterp s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_svc_eff_frag_raw halign heff fun s hrun hpc hdit sRaw hsRaw => by
    refine (hstep s hrun hpc hdit).trans ?_
    refine Iris.BI.exists_elim fun s' => ?_
    refine pure_sep_elim_l fun hdet => ?_
    rw [hdet sRaw hsRaw]

/-! ## 3. Traced Primitive Step Rules -/

private theorem stateInterp_setDit_advancePC (s : State) (d : Bool) :
    StateInterp s ⊢ |==> StateInterp ((s.setDit d).advancePC) := by
  have h0 : StateInterp s ⊢ iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) := by
    rw [ownFrag_unit]; exact Iris.BI.sep_emp.mpr
  have h1 : iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) ⊢
      iprop(|==> (StateInterp ((s.setDit d).advancePC) ∗ ownFrag ({} : MachineFrag))) :=
    stateInterp_ownFrag_bupd_update (fun _ hrel => hrel) (fun h => h) (fun h => h)
  exact h0.trans (h1.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))

/-- Traced `MSR DIT, #<imm4>` (`Instr.msrDitImm imm4`) step over any `EffFragStep` updating `PSTATE.DIT`
    to `imm4.getLsbD 0` and emitting `[.pc pc]`. -/
theorem step_msr_dit_imm_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4))
    (heff : EffFragStep Pdelta Pdit (fun _ => imm4.getLsbD 0) fPre fPost)
    (hpd : Pdelta [.pc pc]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .msrDitImm imm4) (P := iprop(emp))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ emp))
    halign hdec heff ?_
  · have hcont :
        iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
        iprop(∀ pc' : BitVec 64, (ownEffFrag fPost ∗ (⌜pc' = pc + 4#64⌝ ∗ emp)) -∗
          ExecAtEffRaw onExit pc') := by
      have h0 : iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
          iprop((ownEffFrag fPost ∗ emp) -∗ ExecAtEffRaw onExit (pc + 4#64)) := by
        apply Iris.BI.wand_intro
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans (Iris.BI.wand_elim .rfl)
      exact h0.trans cont_fixed_pc_eff
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)).trans h
    exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl hcont)
  · intro s hrun hpc _
    have hdrop : iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ emp) ⊢
        StateInterp s := Iris.BI.sep_elim_left
    refine hdrop.trans ((stateInterp_setDit_advancePC s (imm4.getLsbD 0)).trans ?_)
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hie : instEffects s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := by
      rw [instEffects]
      have hb : instEffectsBase s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := rfl
      have hnd : nonDitDataVals s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) [] = [] := rfl
      rw [hb]
      cases s.dit <;> simp [hnd]
    refine pure_sep_intro_l ⟨hrun, by simp [execInstPure, CpuState.advancePC, CpuState.setDit, hpc],
      rfl, by rw [hie]; exact hpd⟩ ?_
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Traced pure/branching register-only instruction step over any `EffFragStep`. -/
theorem step_pure_instr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(⌜MachineRegs.ofState s = rb⌝ ∗ (StateInterp s ∗ ownFrag (fragRegs rb))) := by
      refine assert_pure_l ?_
      refine (stateInterp_ownFrag_rel s (fragRegs rb)).trans ?_
      exact Iris.BI.pure_mono fun hr => hr.1
    refine hrel_pre.trans (pure_sep_elim_l fun hrb => ?_)
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa'
        hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Value observed in destination register `rt` immediately after writing `v` via `MRS`. -/
def mrsWriteResult (rt : Reg) (v : BitVec 64) : BitVec 64 :=
  match rt with
  | .xzr => 0#64
  | .gpr idx => if idx == 31#5 then 0#64 else v
  | .sp => v

/-- Traced `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step over
    `ownFrag (fragTpidr dqTp tp)` and any `EffFragStep`. -/
theorem step_mrs_tpidr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp : Iris.DFrac} {tp : BitVec 64}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : ∀ d, Pdit d →
      Pdelta [.pc pc, .nonDit [mrsWriteResult rt tp]]) :
    let rb' := rb.writeReg64 rt tp
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro rb'
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))))
    halign hdec heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dqTp tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have ht := hrel0.2.1
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) ht.2)
      exact (congrArg DiscreteVal.val heq).symm
    have hs'_eq : execInstPure (.sysReg true 0x5e82#15 rt) s = (s.writeReg64 rt tp).advancePC := by
      simp [execInstPure, htp]
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = .Running := by
      rw [hs'_eq]; exact hrun
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      simp [hs'_eq, CpuState.advancePC, CpuState.writeReg64, hpc]
    have hrb' : MachineRegs.ofState (execInstPure (.sysReg true 0x5e82#15 rt) s) = rb' := by
      simp only [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb, rb']
    have hdit' : (execInstPure (.sysReg true 0x5e82#15 rt) s).dit = s.dit := by
      rw [hs'_eq]; rfl
    have hrt' : (execInstPure (.sysReg true 0x5e82#15 rt) s).readReg64 rt = mrsWriteResult rt tp := by
      rw [hs'_eq]
      change (s.writeReg64 rt tp).readReg64 rt = mrsWriteResult rt tp
      cases rt with
      | gpr idx =>
        by_cases h31 : idx = 31#5
        · subst h31; rfl
        · have h31b : (idx == 31#5) = false := beq_false_of_ne h31
          dsimp only [CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read,
            mrsWriteResult]
          simp only [h31b, Bool.false_eq_true, ↓reduceIte]
      | sp => rfl
      | xzr => rfl
    have hie' : Pdelta (.pc pc :: instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s)
        (.sysReg true 0x5e82#15 rt)) := by
      have hie_eq :
          instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s) (.sysReg true 0x5e82#15 rt) =
            [.nonDit [mrsWriteResult rt tp]] := by
        rw [instEffects]
        have hb : instEffectsBase s (execInstPure (.sysReg true 0x5e82#15 rt) s) (.sysReg true 0x5e82#15 rt) = [] := rfl
        have hnd : nonDitDataVals s (execInstPure (.sysReg true 0x5e82#15 rt) s) (.sysReg true 0x5e82#15 rt) [] =
            [mrsWriteResult rt tp] := by
          change [(execInstPure (.sysReg true 0x5e82#15 rt) s).readReg64 rt] = _
          rw [hrt']
        have hcov : isDitCovered (.sysReg true 0x5e82#15 rt) = false := rfl
        rw [hb, hcov, Bool.and_false]
        simp only [Bool.false_eq_true, ↓reduceIte, hnd, List.nil_append]
      rw [hie_eq]
      exact hpd s.dit hdit
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragTpidr dqTp tp)
      (b' := fragRegs rb' • fragTpidr dqTp tp) (fun bf hrel => by
        rw [← Iris.CMRA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          ⟨by rw [hs'_eq]; rfl, by rw [hs'_eq]; rfl⟩ (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          hrel (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Every non-`SVC #0` instruction emits zero `SyscallEvent`s (`syscallTrace (instEffects ...) = []`),
    regardless of `PSTATE.DIT`. -/
theorem syscallTrace_instEffects_non_svc (s s' : State) (inst : Instr)
    (h_not_svc : inst ≠ .system false 0#16) :
    syscallTrace (instEffects s s' inst) = [] := by
  have hbase : syscallTrace (instEffectsBase s s' inst) = [] := by
    cases inst <;>
      first
      | rfl
      | (rename_i _ op _ _ _; cases op <;> rfl)
      | (rename_i isHalt imm
         have hcond : (!isHalt && imm == 0#16) = false := by
           cases isHalt with
           | true => rfl
           | false =>
             by_cases himm : imm = 0#16
             · exact absurd (by subst himm; rfl) h_not_svc
             · simp [Bool.eq_false_iff, beq_iff_eq, himm]
         simp [instEffectsBase, hcond, syscallTrace])
      | (simp only [instEffectsBase]; repeat (first | rfl | (split <;> try rfl)))
  have happ : ∀ xs ys : List Effect, syscallTrace (xs ++ ys) = syscallTrace xs ++ syscallTrace ys := by
    intro xs ys; simp [syscallTrace, List.filterMap_append]
  unfold instEffects
  split
  · exact hbase
  · dsimp only
    split
    · exact hbase
    · rw [happ, hbase]; rfl


/-- Traced memory load instruction step (`LDR*`, `LDP*`, `LDR` literal, `LDR`/`LDP` SIMD) over
    `fragPtsTo ea dq bs` and any `EffFragStep`. -/
theorem step_mem_read_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.CMRA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.CMRA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) onto uninitialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_uninit_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [Iris.CMRA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcw
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [Iris.CMRA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.CMRA.assoc]
          rwa [← heq]
        have hmem_upd := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hcomm_out : (fragRegs rb' • fragPtsTo ea (.own 1) newBs) • bf =
            fragRegs rb' • (fragPtsTo ea (.own 1) newBs • bf) :=
          Iris.CMRA.assoc.symm
        rw [hcomm_out]
        have hcomm_in : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
            fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
          rw [Iris.CMRA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb • bf),
              ← Iris.CMRA.assoc,
              Iris.CMRA.comm (x := bf) (y := fragPtsTo ea (.own 1) newBs)]
        rw [hcomm_in] at hmem_upd
        exact machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hmem_upd hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) overwriting initialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have h1 :
      iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc)) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc)) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid1 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc)))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact h1.trans ((Iris.BIUpdate.mono (step_mem_write_uninit_eff_frag halign hdec heff heval h_not_svc)).trans bupd_execAtEffRaw)

private theorem instEffects_svc0 (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split <;> simp [instEffectsBase, nonDitDataVals]

private theorem canWrite_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canWrite addr n = true) : m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem freeDynamicFds_setFd_zero' (fs : FsState) (e : Option FdEntry) :
    freeDynamicFds (fs.setFd 0#64 e) = freeDynamicFds fs := by
  unfold freeDynamicFds
  apply List.countP_congr
  intro i hi
  have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
  have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := by
    intro heq
    have hval : (BitVec.ofNat 64 (i + 3)).toNat = (0#64).toNat :=
      congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, FsState.maxOpenFds] at hlt hval
    omega
  simp [FsState.setFd, hne]

private theorem ofNat64_slt_zero_false (k : Nat) (hk : k ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 k).slt 0#64 = false := by
  have hmax : MAX_RW_COUNT < 2 ^ 63 := by decide
  have hlt64 : k < 2 ^ 64 := by omega
  have htoNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have htoInt : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, htoNat]
    simp [show 2 * k < 2 ^ 64 by omega]
  simp only [BitVec.slt, decide_eq_false_iff_not, htoInt, BitVec.toInt_zero]
  omega

/-- Traced `SYS_write` (`64`) on `stdout` (`W0 = 1`) over any `EffFragStep` accepting `delta`. -/
theorem step_sys_write_stdout_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
         [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])))
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 bs.length }) ∗
         ownFrag (fragPtsTo rb.x1 dq bs) ∗
         ownFrag (fragStdout (outBytes ++ bs)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
       [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 bs.length }) ∗
       ownFrag (fragPtsTo rb.x1 dq bs) ∗
       ownFrag (fragStdout (outBytes ++ bs)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_pts_op : MachineRelProp s (fragPtsTo rb.x1 dq bs • fragStdout outBytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.CMRA.comm⟩
    obtain ⟨hlen_u64, hcanRead, hreadBytes, _⟩ := canRead_and_readBytes_of_fragPtsTo hr_pts_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      rw [hlen]
      cases bs with
      | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
      | cons _ _ => exact va_bound_of_canRead hva (by simp) hlen_u64 hcanRead
    have hn_eq : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 1#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 1#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    let s_post := ((s.appendTrace (TraceEvent.ofBytes .stdout bs)).writeReg64
      Reg.x0 (BitVec.ofNat 64 bs.length)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execWrite s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execWrite
        rw [hx0_32, hx1, hx2]
        dsimp only
        have hgt : decide (rb.x1.toNat + rb.x2.toNat > USER_VA_LIMIT) = false :=
          decide_eq_false (by omega)
        simp only [show ((1#32 : BitVec 32).slt 0#32) = false from rfl,
          show ((1#32 : BitVec 32).zeroExtend 64 == 1#64) = true from rfl,
          Bool.true_or, hgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : (rb.x2 == 0#64) = true
        · have hx2_eq : rb.x2 = 0#64 := eq_of_beq hc0
          have hbs0 : bs.length = 0 := by rw [← hlen, hx2_eq]; rfl
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0
          subst hbs_nil
          simp [hc0, s_post, CpuState.appendTrace, TraceEvent.ofBytes]
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hn_eq, hcanRead, hreadBytes,
            OutputStream.ofFd, s_post]
          rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hgt : decide (rb.x1.toNat + rb.x2.toNat > USER_VA_LIMIT) = false :=
        decide_eq_false (by omega)
      have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 bs.length := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      have hret_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        have hlt : bs.length < 2 ^ 64 := by
          have : MAX_RW_COUNT < 2 ^ 64 := by decide
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hret_slt : (BitVec.ofNat 64 bs.length).slt 0#64 = false :=
        ofNat64_slt_zero_false bs.length hmax
      have hpost_run : s_post.status = .Running := hrun
      have hnr_nat : rb.x8.toNat = 64 := by rw [hnr]; rfl
      have hreadBuf : readLogicalWriteBuf s.mem rb.x1 rb.x2 = some bs := by
        unfold readLogicalWriteBuf
        rw [hgt]
        simp only [Bool.false_eq_true, ↓reduceIte, hlen, hn_eq, hcanRead, hreadBytes]
      simp only [instEffects_svc0,
        linuxSvcEffects, hpost_run, hx8, hx0, hx0_32, hx1, hx2, hret_eq, hnr_nat,
        hreadBuf, hret_slt, hret_toNat, delta]
      by_cases hpos : bs.length > 0
      · simp [hpos]
      · simp [hpos]
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 bs.length } •
        (fragPtsTo rb.x1 dq bs • fragStdout (outBytes ++ bs))) (fun bf hrel => by
        rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se,
          hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
        obtain ⟨hbf_so, hso_eq⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun b0 => ProcessOutcome.traceStreamBytes .stdout s.trace = b0)
            ((fragStdout outBytes).stdout • bf.stdout) from hr_so)
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, ?_, ?_, hr_fs, hr_vas,
          hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := BitVec.ofNat 64 bs.length }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 bs.length }
          simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have htr : MachineRegs.ofState (s.appendTrace (TraceEvent.ofBytes .stdout bs)) =
              MachineRegs.ofState s := rfl
          rw [htr, hrb]; rfl
        · show ExclOptRel (fun b0 => ProcessOutcome.traceStreamBytes .stdout s_post.trace = b0)
            ((fragStdout (outBytes ++ bs)).stdout • bf.stdout)
          rw [hbf_so]
          show ProcessOutcome.traceStreamBytes .stdout (s.trace ++ TraceEvent.ofBytes .stdout bs) =
            outBytes ++ bs
          rw [traceStreamBytes_append, hso_eq, traceStreamBytes_ofBytes_self]
        · show ExclOptRel (fun b0 => ProcessOutcome.traceStreamBytes .stderr s_post.trace = b0) bf.stderr
          have htr_err : ProcessOutcome.traceStreamBytes .stderr s_post.trace =
              ProcessOutcome.traceStreamBytes .stderr s.trace := by
            show ProcessOutcome.traceStreamBytes .stderr (s.trace ++ TraceEvent.ofBytes .stdout bs) = _
            rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
          rw [htr_err]
          exact hr_se)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.appendTrace, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over `fragPtsToUninit rb.x1 rb.x2.toNat` and any
    `EffFragStep`. -/
theorem step_sys_read_stdin_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
       [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
      ownFrag (fragStdin rem)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
       ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
       ownFrag (fragStdin (rem.drop rb.x2.toNat)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_uninit_op : MachineRelProp s (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem) :=
      machineRelProp_mono hrel0 ⟨_, Iris.CMRA.comm⟩
    obtain ⟨hlen_u64, hcw_full⟩ := canWrite_of_fragPtsToUninit hr_uninit_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      by_cases hc0 : rb.x2 = 0#64
      · have h0 := hzero hc0; rw [hc0]; simp only [BitVec.toNat_ofNat]; omega
      · have hpos : 0 < rb.x2.toNat := by
          apply Nat.pos_of_ne_zero; intro hz; exact hc0 (BitVec.eq_of_toNat_eq hz)
        exact va_bound_of_canWrite hva hpos hlen_u64 hcw_full
    have hr_stdin : MachineRelProp s (fragStdin rem) :=
      machineRelProp_mono hr_uninit_op ⟨_, Iris.CMRA.comm⟩
    obtain ⟨pos, hfd0, hdrop_pos⟩ :
        ∃ pos : Nat, s.fs.fds 0#64 = some (stdioStdinFd pos) ∧ s.fs.stdin.drop pos = rem :=
      hr_stdin.2.2.2.2.2.2.2.2.2.1
    have hchunk_le : chunk.length ≤ rb.x2.toNat := by
      simp only [chunk, List.length_take]; exact Nat.min_le_left _ _
    have hcw_chunk : s.mem.canWrite rb.x1 chunk.length = true :=
      canWrite_prefix' hchunk_le hcw_full
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 0#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 0#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    let s1 := s.setMem (s.mem.writeBytes rb.x1 chunk)
    let s_post := ((s1.setFs (s1.fs.setFd 0#64 (some (stdioStdinFd (pos + chunk.length))))).writeReg64
      Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC
    have hmin_eq : min rb.x2.toNat MAX_RW_COUNT = rb.x2.toNat := Nat.min_eq_left hmax
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execRead execReadCommon
        rw [hx0_32, hx1, hx2]
        dsimp only
        have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
        have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
        rw [hcond2, hfd_zero, hfd0]
        have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
        have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
        have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
        have hgt : decide (rb.x1.toNat + rb.x2.toNat > USER_VA_LIMIT) = false :=
          decide_eq_false (by omega)
        simp only [stdioStdinFd, FdAccessMode.canRead, FsState.fdBytes, hdir, hst, hlf, hgt,
          Bool.false_and, Bool.true_and, Bool.or_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hmin_eq]
        simp only [hdrop_pos, hcw_chunk, ↓reduceIte, s_post, s1, chunk, stdioStdinFd]
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun a hf => writeBytes_preserves_frozen hcw_chunk a hf) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 chunk.length := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      have hchunk_max : chunk.length ≤ MAX_RW_COUNT := Nat.le_trans hchunk_le hmax
      have hret_toNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
        have hlt : chunk.length < 2 ^ 64 := by
          have : MAX_RW_COUNT < 2 ^ 64 := by decide
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hret_slt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false :=
        ofNat64_slt_zero_false chunk.length hchunk_max
      have hpost_run : s_post.status = .Running := hrun
      have hnr_nat : rb.x8.toNat = 63 := by rw [hnr]; rfl
      simp only [instEffects_svc0,
        linuxSvcEffects, hpost_run, hx8, hx0, hx0_32, hx1, hx2, hret_eq, hnr_nat,
        hret_slt, hret_toNat, delta]
      by_cases hpos : chunk.length > 0
      · simp [hpos]
      · simp [hpos]
    have hsplit_uninit :
        fragPtsToUninit rb.x1 rb.x2.toNat =
          fragPtsToUninit rb.x1 chunk.length •
            fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) := by
      have hsum : chunk.length + (rb.x2.toNat - chunk.length) = rb.x2.toNat :=
        Nat.add_sub_of_le hchunk_le
      rw [← fragPtsToUninit_add (by omega), hsum]
    rw [hsplit_uninit]
    let remUninit := fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
        (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop rb.x2.toNat)))) (fun bf hrel => by
        have hreassoc1 :
            (fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem)) • bf =
              fragPtsToUninit rb.x1 chunk.length •
                (fragRegs rb • (remUninit • (fragStdin rem • bf))) := by
          simp only [Iris.CMRA.assoc]
          rw [Iris.CMRA.comm (x := fragRegs rb) (y := fragPtsToUninit rb.x1 chunk.length)]
        rw [hreassoc1] at hrel
        have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
          (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
        have hreassoc2 :
            (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
              (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop rb.x2.toNat)))) • bf =
              fragPtsTo rb.x1 (.own 1) chunk •
                (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                  (remUninit • (fragStdin (rem.drop rb.x2.toNat) • bf))) := by
          simp only [Iris.CMRA.assoc]
          rw [Iris.CMRA.comm (x := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })
            (y := fragPtsTo rb.x1 (.own 1) chunk)]
        rw [hreassoc2]
        rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so,
          hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        have hregs_eq :
            (fragPtsTo rb.x1 (.own 1) chunk •
              (fragRegs rb • (remUninit • (fragStdin rem • bf)))).regs =
            (fragRegs rb).regs • bf.regs := rfl
        rw [hregs_eq] at hr_r
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none hr_r
        have hsi_eq :
            (fragPtsTo rb.x1 (.own 1) chunk •
              (fragRegs rb • (remUninit • (fragStdin rem • bf)))).stdin =
            (fragStdin rem).stdin • bf.stdin := rfl
        rw [hsi_eq] at hr_si
        obtain ⟨hbf_si, _⟩ := exclOptRel_op_some_frame_none hr_si
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, hr_so, hr_se, hr_fs, hr_vas,
          hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 chunk.length }
          simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have hs1_r : MachineRegs.ofState (s1.setFs (s1.fs.setFd 0#64 (some (stdioStdinFd (pos + chunk.length))))) =
              MachineRegs.ofState s := rfl
          rw [hs1_r, hrb]; rfl
        · intro fd x hfd_x
          obtain ⟨hne0, hdq_x, entry, hag_x, hsfd⟩ := hr_f fd x hfd_x
          refine ⟨hne0, hdq_x, entry, hag_x, ?_⟩
          show (s1.fs.setFd 0#64 (some (stdioStdinFd (pos + chunk.length)))).fds fd = some entry
          have hbeq_f : (fd == 0#64) = false := Bool.eq_false_iff.mpr fun h => hne0 (eq_of_beq h)
          simp only [FsState.setFd, hbeq_f]
          exact hsfd
        · show _ ≤ freeDynamicFds (s1.fs.setFd 0#64 (some (stdioStdinFd (pos + chunk.length))))
          rw [freeDynamicFds_setFd_zero']
          exact hr_fc
        · show ExclOptRel (fun r => ∃ pos0, s_post.fs.fds 0#64 = some (stdioStdinFd pos0) ∧
              s_post.fs.stdin.drop pos0 = r)
            ((fragStdin (rem.drop rb.x2.toNat)).stdin • bf.stdin)
          rw [hbf_si]
          refine ⟨pos + chunk.length, rfl, ?_⟩
          show s.fs.stdin.drop (pos + chunk.length) = rem.drop rb.x2.toNat
          rw [← List.drop_drop, hdrop_pos]
          simp only [chunk, List.length_take]
          by_cases hle : rb.x2.toNat ≤ rem.length
          · rw [Nat.min_eq_left hle]
          · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)])
      (fun h => evalSvcRel_standard_userVaMapped (evalSvcRel_standard_of_det hdet) h)
      (fun h => h)).trans ?_
    rw [ownFrag_op, ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.setFs, s1, CpuState.setMem, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable buffer `fragPtsTo`
    and any `EffFragStep`. -/
theorem step_sys_read_stdin_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  have huninit :
      ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) := by
    have h1 :
        iprop(ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
        iprop(|==> (ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) :=
      (Iris.BI.sep_mono huninit .rfl).trans Iris.BIUpdate.frame_right
    exact (Iris.BI.sep_mono .rfl h1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hstep := step_sys_read_stdin_eff_frag (onExit := onExit) (pc := pc) (rb := rb) (rem := rem)
    halign hnr hfd heff hpd hmax hzero
  have hlift :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid2 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid2).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact hlift.trans ((Iris.BIUpdate.mono hstep).trans bupd_execAtEffRaw)

/-- General traced `SYS_exit` (`93`) and `SYS_exit_group` (`94`) rule parameterized by any
    `EffExitObsRaw fObs Pobs`, extracting `Pobs eff` for the trace prefix before termination and
    appending `[.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)]`. -/
theorem step_sys_exit_eff_obs {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fObs : EffFrag} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObsRaw fObs Pobs)
    (hexit : ∀ (fs : FsState) (eff : List Effect), fs.entries = entries → Pobs eff →
      onExit { exitCode := rb.x0, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)])) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fObs ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtEffRaw onExit pc := by
  unfold ExecAtEffRaw
  refine Iris.BI.forall_intro fun box => ?_
  refine Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.forall_intro fun eff0 => ?_
  refine Iris.BI.forall_intro fun memCap => ?_
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let fAll : MachineFrag :=
    fragCodeAt pc (leBytes32 svc0WordEff) •
      (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
          ownEffFrag fObs ∗
          ownFrag (fragRegs rb) ∗
          ownFrag (fragStdout outBytes) ∗
          ownFrag (fragStderr errBytes) ∗
          ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff0 s.dit memCap)) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
        ((StateInterp s ∗ ownFrag fAll) ∗
         (StopTraceEffInterp box.val tr true eff0 s.dit memCap ∗ ownEffFrag fObs))) := by
    have hpack :
        iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
          ownEffFrag fObs ∗
          ownFrag (fragRegs rb) ∗
          ownFrag (fragStdout outBytes) ∗
          ownFrag (fragStderr errBytes) ∗
          ownFrag (fragFsEntries dq entries)) ⊢
        iprop(ownFrag fAll ∗ ownEffFrag fObs) := by
      dsimp only [fAll]
      rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_symm
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc, _⟩ => ?_
  refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s fAll)
    (stopTraceEffInterp_ownEffFrag_extract box.val tr eff0 s.dit memCap fObs
      (fun hr => hobs.extract eff0 s.dit memCap hr))).trans ?_
  refine pure_sep_elim_l fun hrel => ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  intro hpobs
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
    machineRelProp_mono hrel ⟨_, Iris.CMRA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)) :=
    machineRelProp_mono hrest1 ⟨_, Iris.CMRA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
    machineRelProp_mono hrest2 ⟨_, Iris.CMRA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2
  have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
    machineRelProp_mono hrest3 ⟨_, Iris.CMRA.comm⟩
  have hent : s.fs.entries = entries := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _, _, _⟩
    have heq : (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) = ⟨s.fs.entries⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr_fs4.2)
    cases heq; rfl
  have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UCMRA.unit) halign decode_svc0Word (by
      rw [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited rb.x0) := by
    intro sRaw hrel_svc
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel_svc, execExit, hx0]
  have hstepeff : stepEffects Program.pureMem s (s.setStatus (.Exited rb.x0)) =
      [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)] := by
    unfold stepEffects
    rw [hfetch, hpc]
    rcases hnr with h | h <;> (
      simp only [instEffects_svc0,
        linuxSvcEffects, hx8, hx0, h, SYS_EXIT, SYS_EXIT_GROUP]
      rfl)
  refine SafeRunEff.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, hsRaw, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited rb.x0) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = s.setStatus (.Exited rb.x0) := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunEff.exited rfl ?_
  rw [hstepeff]
  show onExit (ProcessOutcome.ofState rb.x0 (s.setStatus (.Exited rb.x0)))
    (eff0 ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)])
  have htr : (s.setStatus (.Exited rb.x0)).trace = s.trace := rfl
  have hfs : (s.setStatus (.Exited rb.x0)).fs = s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs eff0 hent hpobs

/-! ## 4. Traced Adequacy (`adequacy_safeRunEff_raw_budget`, `adequacy_processRunsTo_eff_raw_budget`) -/

/-- `ElfImage.loadState` initializes `PSTATE.DIT = false` (`0`), matching Linux `start_thread`. -/
theorem loadState_dit {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) : s0.dit = false := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hload
  split at hload
  · cases hload
  · split at hload
    · cases hload
    · split at hload
      · cases hload
      · cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rw [hb] at hload
          injection hload with hs0
          subst hs0
          rfl

/-- Initial orthogonal effect-channel fragment for adequacy at optional memory-access cap `memCap`. -/
def initEffFrag (dit : Bool) (memCap : Option Nat) : EffFrag where
  eff      := .own []
  ct       := .own []
  sysc     := .own []
  dit      := some (.own 1, Iris.toAgree ⟨dit⟩)
  memCap   := some (Iris.toAgree ⟨memCap⟩)
  memCred  := match memCap with | none => .unbounded | some B => .finite B
  memSpent := ⟨0⟩

/-- Decompose `ownEffFrag (initEffFrag dit memCap)` into individual channel resources. -/
theorem ownEffFrag_initEffFrag (dit : Bool) (memCap : Option Nat) :
    ownEffFrag (initEffFrag dit memCap) =
      iprop(ownEffects [] ∗ ownCtTrace [] ∗ ownSyscallTrace [] ∗
        ownDit (.own 1) dit ∗ ownMemCap memCap ∗
        match memCap with | none => ownMemCreditsUnbounded | some B => ownMemCredits B) := by
  have heq : initEffFrag dit memCap =
      ({ eff := .own [] } : EffFrag) •
      (({ ct := .own [] } : EffFrag) •
      (({ sysc := .own [] } : EffFrag) •
      (({ dit := some (.own 1, Iris.toAgree ⟨dit⟩) } : EffFrag) •
      (({ memCap := some (Iris.toAgree ⟨memCap⟩) } : EffFrag) •
      ({ memCred := match memCap with | none => .unbounded | some B => .finite B } : EffFrag))))) := by
    cases memCap with
    | none => apply EffFrag.ext <;> rfl
    | some B =>
      apply EffFrag.ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · show MemCredit.finite B = MemCredit.finite (0 + (0 + (0 + (0 + (0 + B)))))
        exact congrArg MemCredit.finite (by omega)
      · rfl
  rw [heq, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op]
  cases memCap <;> rfl

/-- Core traced adequacy theorem for `ExecAtEffRaw` with optional memory-access cap `memCap`,
    seeding all orthogonal effect, CT, syscall, DIT, and memory-access channels. -/
theorem adequacy_safeRunEff_raw_budget {onExit : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢ ExecAtEffRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRunEff onExit [] s0 := by
  let onStopFalse : StopPred := fun _ _ => False
  have h1 : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢
      iprop(⌜s0.status = .Running ∧ s0.pc = entryPc ∧ ([s0] : List State).getLast? = some s0⌝ -∗
        (StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) -∗
        |==> ⌜SafeRunEff onExit [] s0⌝) := by
    unfold ExecAtEffRaw at hexec
    exact ((((hexec.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFalse))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim [])).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) ∗
        (ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap))) ⊢
        |==> (⌜SafeRunEff onExit [] s0⌝ : Iris.UPred WorldUR) := by
    have h1' : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) -∗
          |==> ⌜SafeRunEff onExit [] s0⌝) :=
      (pure_sep_intro_l ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) ∗
        (ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap))) ⊢
        (⌜SafeRunEff onExit [] s0⌝ : Iris.UPred WorldUR) :=
    h2.trans bupd_pure_elim
  let x0 : WorldUR :=
    (Iris.CMRA.op (authState s0) (◯V f0),
      (Iris.CMRA.op (authStopTraceEff onStopFalse [s0] true [] s0.dit memCap)
        (fragEff (initEffFrag s0.dit memCap)),
        (Iris.UCMRA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UCMRA.unit_valid.validN⟩⟩
    · exact (View.auth_one_op_frag_validN_iff (R := MachineViewRel) (n := 0)).mpr ⟨hva, hsig, hrel⟩
    · refine (View.auth_one_op_frag_validN_iff (R := StopTraceViewRel) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) ?_)))
      refine ⟨rfl, rfl, rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change memAccessBytes [] + B ≤ B
          simp [memAccessBytes]
  have hop_eq :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) ∗
        (ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap))) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] s0.dit memCap) =
          UPred.ownM (authState s0,
            (authStopTraceEff onStopFalse [s0] true [] s0.dit memCap, (Iris.UCMRA.unit : GhostUR))) := by
      unfold StateInterp StopTraceEffInterp stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by
            change Iris.CMRA.op (authState s0) Iris.UCMRA.unit = authState s0
            rw [Iris.CMRA.comm, Iris.UCMRA.unit_left_id])
          (Prod.ext Iris.UCMRA.unit_left_id Iris.UCMRA.unit_left_id))
    have hfr :
        iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) =
          UPred.ownM (◯V f0,
            (fragEff (initEffFrag s0.dit memCap), (Iris.UCMRA.unit : GhostUR))) := by
      unfold ownFrag ownEffFrag machineFragWorld stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by
            change Iris.CMRA.op (◯V f0) Iris.UCMRA.unit = ◯V f0
            rw [Iris.CMRA.comm, Iris.UCMRA.unit_left_id])
          (Prod.ext Iris.UCMRA.unit_left_id Iris.UCMRA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UCMRA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ :=
    ⟨Iris.UCMRA.unit, Iris.OFE.Dist.of_eq (by rw [Iris.CMRA.comm, Iris.UCMRA.unit_left_id])⟩
  exact h3 0 ⟨x0, hv0⟩ hown0

/-- Process-level traced adequacy corollary with optional memory-access cap `memCap`. -/
theorem adequacy_processRunsTo_eff_raw_budget {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢
      ExecAtEffRaw (fun out tr => onExit out ∧ tracePost out tr) entryPc)
    (hsig : SigStateInv s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost :=
  processRunsTo_mono_oom
    (SafeRunEff.to_processRunsTo (adequacy_safeRunEff_raw_budget memCap hrun hpc hva hrel hexec hsig))

end AtomSep

end
