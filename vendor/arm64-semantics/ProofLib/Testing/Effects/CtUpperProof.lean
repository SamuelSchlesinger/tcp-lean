/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Testing.Effects.Specs
import ProofLib.Testing.Effects.Soundness
import ProofLib.Testing.Effects.ProofKit
import ProofLib.BV.Flags

/-!
# Unified `ProofLib.Effects` Proof for `ct_upper.elf` (`ProofLib.Testing.Effects.CtUpperProof`)

Proves **functional correctness, constant-time noninterference (`CtUpperConstantTimeStmt`), and
exact linear memory-access byte bounds (`CtUpperLinearBoundsStmt`)** on the compiled AArch64
ELF64 binary `ct_upper.elf` from a **single** existential-CT + memory-credit `ProofLib.Effects`
derivation (with zero hand-rolled shadow effect traces).
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.Effects

/-! ## 1. Binary Constants & Kernel-Verified ELF Header Checks -/

private def ctTextVaddr : BitVec 64 := 0x1001120#64
private def ctTextFileOff : Nat := 0x120
private def ctTextLen : Nat := 0xbc
private def ctEPhnum : Nat := 4

private def ctHdrBytes : List (BitVec 8) := ctUpperBytes.take (64 + 56 * ctEPhnum)
private def ctTextBytes : List (BitVec 8) := (ctUpperBytes.drop ctTextFileOff).take ctTextLen

/-- Persistent `.text` + raw-trace-ignored + `PSTATE.DIT = true` context after `0x1001124: msr DIT, #1`. -/
private abbrev ctCode : SepProp :=
  codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗ ditOwn .discarded true

private theorem ctTextBytes_len : ctTextBytes.length = ctTextLen := by decide +kernel
private theorem ctTextBytes_len_le : ctTextBytes.length ≤ 2 ^ 64 := by rw [ctTextBytes_len]; decide

private theorem ctUpper_phdr_rx :
    phdrMapsFileSlice ctHdrBytes ctEPhnum ctTextFileOff ctTextVaddr ctTextLen 5 2 = true := by
  decide +kernel

private theorem ctUpper_parse_props :
    ∃ img,
      ElfImage.parse ctUpperBytes = .ok img ∧ img.WellFormed = true ∧
      img.entry = ctTextVaddr ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  have h :
      (match ElfImage.parse ctUpperBytes with
       | .ok img => decide (img.WellFormed = true ∧ img.entry = ctTextVaddr ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
       | .error _ => false) = true := by decide +kernel
  generalize hp : ElfImage.parse ctUpperBytes = res at h
  cases res with
  | error _ => cases h
  | ok img => have ⟨hwf, he, hb⟩ := of_decide_eq_true h; exact ⟨img, rfl, hwf, he, hb⟩

/-! ## 2. Local Stepping, Register-Existential, & Pure Bitvector Helpers -/

private theorem readGpr_0 (rb : MachineRegs) : rb.readGpr 0#5 = rb.x0 := rfl
private theorem readGpr_8 (rb : MachineRegs) : rb.readGpr 8#5 = rb.x8 := rfl
private theorem readGpr_9 (rb : MachineRegs) : rb.readGpr 9#5 = rb.x9 := rfl
private theorem readGpr_10 (rb : MachineRegs) : rb.readGpr 10#5 = rb.x10 := rfl
private theorem readGpr_11 (rb : MachineRegs) : rb.readGpr 11#5 = rb.x11 := rfl
private theorem readGpr_12 (rb : MachineRegs) : rb.readGpr 12#5 = rb.x12 := rfl
private theorem readGpr_13 (rb : MachineRegs) : rb.readGpr 13#5 = rb.x13 := rfl
private theorem writeGpr_0 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 0#5 v = { rb with x0 := v } := rfl
private theorem writeGpr_1 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 1#5 v = { rb with x1 := v } := rfl
private theorem writeGpr_2 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 2#5 v = { rb with x2 := v } := rfl
private theorem writeGpr_8 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 8#5 v = { rb with x8 := v } := rfl
private theorem writeGpr_9 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 9#5 v = { rb with x9 := v } := rfl
private theorem writeGpr_10 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 10#5 v = { rb with x10 := v } := rfl
private theorem writeGpr_11 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 11#5 v = { rb with x11 := v } := rfl
private theorem writeGpr_12 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 12#5 v = { rb with x12 := v } := rfl
private theorem writeGpr_13 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 13#5 v = { rb with x13 := v } := rfl

private theorem bv_zext12_zero : BitVec.zeroExtend 64 (0#12 : BitVec 12) = 0#64 := rfl
private theorem bv_trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp
private theorem bv_byte_zext_trunc_zext (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by revert b; decide
private theorem extendVal_uxtx_zero (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by
  simp [extendVal]
private theorem shift64_lsl_zero (x : BitVec 64) : shift64 x .LSL 0 = x :=
  BitVec.shiftLeft_zero x

local macro "ct_eval" : tactic =>
  `(tactic| (
    eff_eval
    try simp only [readGpr_0, readGpr_8, readGpr_9, readGpr_10, readGpr_11, readGpr_12, readGpr_13,
      writeGpr_0, writeGpr_1, writeGpr_2, writeGpr_8, writeGpr_9, writeGpr_10, writeGpr_11,
      writeGpr_12, writeGpr_13, shift64_lsl_zero]))

private theorem packRegs {P : MachineRegs → Prop} (rb : MachineRegs) (hp : P rb) :
    regsOwn rb ⊢ (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') :=
  Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
    (sepExists_intro (fun rb' => ⌜P rb'⌝ ∗ regsOwn rb') rb)

private theorem weakenRegs {P Q : MachineRegs → Prop} (h : ∀ rb, P rb → Q rb) :
    (∃ₛ rb, ⌜P rb⌝ ∗ regsOwn rb) ⊢ (∃ₛ rb, ⌜Q rb⌝ ∗ regsOwn rb) :=
  sepExists_elim fun rb => pure_sepConj_elim_left fun hp => packRegs rb (h rb hp)

private theorem reaches_unpack_regs {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {P : MachineRegs → Prop} {R Q : SepProp}
    (h : ∀ rb, P rb → ReachesEffAt onExit pc (regsOwn rb ∗ R) nextPc Q) :
    ReachesEffAt onExit pc ((∃ₛ rb, ⌜P rb⌝ ∗ regsOwn rb) ∗ R) nextPc Q :=
  ReachesEffAt.conseq (Entails.of_eq (sepExists_sepConj_left _ R))
    (ReachesEffAt.exists_left fun rb =>
      ReachesEffAt.conseq (Entails.of_eq (sepConj_assoc _ _ _)) (ReachesEffAt.pure_left (h rb)) Entails.rfl)
    Entails.rfl

private theorem exec_unpack_regs {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P : MachineRegs → Prop} {R : SepProp}
    (h : ∀ rb, P rb → (regsOwn rb ∗ R) ⊢ ExecAtEff onExit pc) :
    ((∃ₛ rb, ⌜P rb⌝ ∗ regsOwn rb) ∗ R) ⊢ ExecAtEff onExit pc :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left _ R))
    (ExecAtEff.exists_left fun rb =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (ExecAtEff.pure_left (h rb)))

/-- Pure instruction step inside `ctCode` delegating directly to `step_pure_ct_ctx`. -/
private theorem stepCtPure {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {off : Nat} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {ct0 : List Effect}
    (hoff : off + 4 ≤ ctTextLen := by decide) (hpc : pc = ctTextVaddr + BitVec.ofNat 64 off := by decide)
    (halign : pc.toNat % 4 = 0 := by decide) (hslice : (ctTextBytes.drop off).take 4 = leBytes32 w := by decide +kernel)
    (hdec : Arm64.decode w = some inst := by decide) (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc (ctCode ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      nextPc (ctCode ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ regsOwn rb') :=
  ReachesEffAt.conseq (by unfold ctCode; sep_perm)
    (step_pure_ct_ctx (dq := .discarded) (ct0 := ct0)
      ctTextBytes_len_le (ctTextBytes_len ▸ hoff) hpc halign hslice hdec heval hpure hdit_pres)
    (by unfold ctCode; sep_perm)

/-- Chain one `stepCtPure` onto an existing `ReachesEffAt` derivation. -/
private theorem chainPure {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc nextPc : BitVec 64} {P : SepProp} {off : Nat} {w : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {ct0 : List Effect}
    (hprev : ReachesEffAt onExit pc0 P pc (ctCode ∗ ctTraceOwn ct0 ∗ regsOwn rb))
    (hoff : off + 4 ≤ ctTextLen := by decide) (hpc : pc = ctTextVaddr + BitVec.ofNat 64 off := by decide)
    (halign : pc.toNat % 4 = 0 := by decide) (hslice : (ctTextBytes.drop off).take 4 = leBytes32 w := by decide +kernel)
    (hdec : Arm64.decode w = some inst := by decide) (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc0 P nextPc (ctCode ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ regsOwn rb') :=
  hprev.bind (stepCtPure hoff hpc halign hslice hdec heval hpure hdit_pres)

/-- Branchless ASCII uppercase bitvector identity for `ct_upper.elf`'s `SUB`/`CMP`/`CSEL` sequence. -/
private theorem ct_csel_asciiUpper (b : BitVec 8) :
    let x11 : BitVec 64 := b.zeroExtend 64
    let w12 : BitVec 32 := (x11.truncate 32) - 0x61#32
    let w13 : BitVec 32 := (x11.truncate 32) - 0x20#32
    let condLo : Bool := decide (w12.toNat < (0x1a#32 : BitVec 32).toNat)
    ((if condLo then w13 else x11.truncate 32).zeroExtend 64).truncate 8 = asciiUpperByte b := by
  revert b; decide

private theorem cmp64_zero_le_false (k : Nat) (hpos : 0 < k) (hle : k ≤ 64) :
    ConditionHolds .LE (subPState (BitVec.ofNat 64 k) 0#64) = false := by
  rw [conditionHolds_LE_subPState]
  have h : ∀ n : Fin 65, 0 < n.val → BitVec.sle (BitVec.ofNat 64 n.val) 0#64 = false := by decide
  exact h ⟨k, by omega⟩ hpos

private theorem cmp64_one_lt_iff (k : Nat) (hle : k ≤ 64) :
    ConditionHolds .LT (subPState (BitVec.ofNat 64 k) 1#64) = decide (k = 0) := by
  rw [conditionHolds_LT_subPState]
  have h : ∀ n : Fin 65, BitVec.slt (BitVec.ofNat 64 n.val) 1#64 = decide (n.val = 0) := by decide
  exact h ⟨k, by omega⟩

private theorem cmp64_one_ge_iff (k : Nat) (hle : k ≤ 64) :
    ConditionHolds .GE (subPState (BitVec.ofNat 64 k) 1#64) = !decide (k = 0) := by
  rw [conditionHolds_GE_subPState]
  have h : ∀ n : Fin 65, BitVec.sle 1#64 (BitVec.ofNat 64 n.val) = !decide (n.val = 0) := by decide
  exact h ⟨k, by omega⟩

private theorem cmp64_self_lt_false (x : BitVec 64) :
    ConditionHolds .LT (subPState x x) = false := by
  rw [conditionHolds_LT_subPState]; simp [BitVec.slt]

private theorem reuninit_buf64 (buf : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hlen : bs.length = k) (hle : k ≤ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 k) (64 - k)) ⊢
      |==> ptsToUninit buf 64 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [hlen]
  have hadd := ptsToUninit_add (addr := buf) (m := k) (n := 64 - k) (by omega)
  have h64 : k + (64 - k) = 64 := by omega
  rw [h64] at hadd; rw [← hadd]; exact Entails.rfl

/-- First instruction `0x1001120: sub sp, sp, #0x40` executed at `PSTATE.DIT = false` before
    `0x1001124: msr DIT, #1` (emits public `.nonDit [sp0]` and spends zero memory credits). -/
private theorem stepSubSpDit0 {onExit : ProcessOutcome → List Effect → Prop} (sp0 : BitVec 64) :
    ReachesEffAt onExit 0x1001120#64
      (codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
        regsOwn (initMachineRegs sp0))
      0x1001124#64
      (codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗ ctTraceOwn [.pc 0x1001120#64, .nonDit [sp0]] ∗
        ditOwn .full false ∗ regsOwn { initMachineRegs sp0 with sp := sp0 - 64#64 }) := by
  let rb0 := initMachineRegs sp0
  let rb1 : MachineRegs := { rb0 with sp := sp0 - 64#64 }
  have hstep : ReachesEffAt onExit 0x1001120#64
      (codeAt 0x1001120#64 (leBytes32 0xd10103ff#32) ∗
        (effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full false) ∗ regsOwn rb0) 0x1001124#64
      ((effectsIgnored ∗ ctTraceOwn [.pc 0x1001120#64, .nonDit [sp0]] ∗ ditOwn .full false) ∗ regsOwn rb1) := by
    refine ReachesEff.step_pure_instr_eff (onExit := onExit)
      (inst := .addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) (by decide) (by decide)
      (EffStep.ct_zero (dit := false) (dq := .full) (ct0 := []) (ctD := [.pc 0x1001120#64, .nonDit [sp0]])
        (Pdelta := fun d => d = [.pc 0x1001120#64, .nonDit [sp0]])
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
      ?_ (by intro h; cases h)
    intro s hrun hpc hrb hdit
    have heval : evalPureInstr? 0x1001120#64 (.addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) rb0 =
        some (0x1001124#64, rb1) := by ct_eval; dsimp only [rb0, rb1]; rfl
    have hdit_eq : (execInstPure (.addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) s).dit = s.dit :=
      execInstPure_dit_of_isPureAluBranch (inst := .addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) rfl s
    have hs := evalPureInstr?_sound (s := s) hpc (hrb ▸ heval)
    rw [hdit_eq] at hs
    have hsp : s.sp = sp0 := by
      simpa [MachineRegs.ofState, rb0, initMachineRegs] using congrArg MachineRegs.sp hrb
    have hie : instEffects s (execInstPure (.addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) s)
        (.addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) = [.nonDit [sp0]] := by
      simp [instEffects, instEffectsBase, nonDitDataVals, hdit, CpuState.readReg, CpuState.readReg64, hsp]
    dsimp only; rw [hie, hs]
    exact ⟨hrun, rfl, MachineRegs.ofState_applyToState _ _, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcode : codeAt ctTextVaddr ctTextBytes ⊢
      (codeAt ctTextVaddr ctTextBytes ∗ codeAt 0x1001120#64 (leBytes32 0xd10103ff#32)) := by
    have hsplit : ctTextBytes = leBytes32 0xd10103ff#32 ++ ctTextBytes.drop 4 := by decide +kernel
    have hlen : (leBytes32 0xd10103ff#32).length + (ctTextBytes.drop 4).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hsplit]; exact ctTextBytes_len_le
    refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
    rw (occs := [1]) [hsplit]; rw [codeAt_append hlen]; exact sepConj_elim_left _ _
  refine ReachesEffAt.conseq (Entails.trans (sepConj_mono_left _ hcode) (by sep_perm))
    (ReachesEffAt.frame (codeAt ctTextVaddr ctTextBytes) hstep) (by sep_perm)

/-! ## 3. Inner Loop (`0x1001150` → `0x1001174`): Existential CT + Exact `2 * m` Credits -/

/-- One branchless inner-loop iteration (`0x1001150..0x1001170`) at index `i < k`:
    spends `memCredits 2` (`ldrb` + `strb`), overwrites byte `b` with `asciiUpperByte b`, and
    emits a secret-independent CT delta `ctStep` quantified outside `onExit`, `b`, and `rb`. -/
private theorem ct_inner_iter_ok (buf : BitVec 64) (k i : Nat) (hk_le : k ≤ 64) (hi_lt : i < k) :
    ∃ ctStep : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop} (b : BitVec 8) (rb : MachineRegs) (ct0 : List Effect),
        rb.x8 = BitVec.ofNat 64 i → rb.x9 = BitVec.ofNat 64 k → rb.x10 = buf →
        ReachesEffAt onExit 0x1001150#64
          (ctCode ∗ ctTraceOwn ct0 ∗ memCredits 2 ∗ regsOwn rb ∗ ptsTo (buf + BitVec.ofNat 64 i) .full [b])
          (if i + 1 < k then 0x1001150#64 else 0x1001174#64)
          (ctCode ∗ ctTraceOwn (ct0 ++ ctStep) ∗ memSpent 2 ∗
            (∃ₛ rb', ⌜rb'.sp = rb.sp ∧ rb'.x8 = BitVec.ofNat 64 (i + 1) ∧
              rb'.x9 = BitVec.ofNat 64 k ∧ rb'.x10 = buf⌝ ∗ regsOwn rb') ∗
            ptsTo (buf + BitVec.ofNat 64 i) .full [asciiUpperByte b]) := by
  let ea := buf + BitVec.ofNat 64 i
  let d1 : List Effect := [.pc 0x1001150#64, .memRead ea 1]
  let d25 : List Effect := [.pc 0x1001154#64, .pc 0x1001158#64, .pc 0x100115c#64, .pc 0x1001160#64]
  let d6 : List Effect := [.pc 0x1001164#64, .memWrite ea 1]
  let d79 : List Effect := [.pc 0x1001168#64, .pc 0x100116c#64, .pc 0x1001170#64]
  refine ⟨d1 ++ d25 ++ d6 ++ d79, fun {onExit} b rb ct0 hx8 hx9 hx10 => ?_⟩
  let w11 : BitVec 32 := (b.zeroExtend 64).truncate 32
  let w12 : BitVec 32 := w11 - 0x61#32
  let w13 : BitVec 32 := w11 - 0x20#32
  let flags4 : PState := subPState w12 0x1a#32
  let sel5 : BitVec 32 := if decide (w12.toNat < (0x1a#32 : BitVec 32).toNat) then w13 else w11
  let flags8 : PState := subPState (BitVec.ofNat 64 k) (BitVec.ofNat 64 (i + 1))
  let rb1 : MachineRegs := { rb with x11 := b.zeroExtend 64 }
  let rb2 : MachineRegs := { rb1 with x12 := w12.zeroExtend 64 }
  let rb3 : MachineRegs := { rb2 with x13 := w13.zeroExtend 64 }
  let rb4 : MachineRegs := { rb3 with pstate := flags4 }
  let rb5 : MachineRegs := { rb4 with x11 := sel5.zeroExtend 64 }
  let rb7 : MachineRegs := { rb5 with x8 := BitVec.ofNat 64 (i + 1) }
  let rb8 : MachineRegs := { rb7 with pstate := flags8 }
  have hs1 : ReachesEffAt onExit 0x1001150#64
      (ctCode ∗ ctTraceOwn ct0 ∗ memCredits 1 ∗ regsOwn rb ∗ ptsTo ea .full [b]) 0x1001154#64
      (ctCode ∗ ctTraceOwn (ct0 ++ d1) ∗ memSpent 1 ∗ regsOwn rb1 ∗ ptsTo ea .full [b]) :=
    ReachesEffAt.conseq (by unfold ctCode; sep_perm)
      (step_mem_read_ct_spend_ctx (onExit := onExit) (base := ctTextVaddr) (pc := 0x1001150#64)
        (nextPc := 0x1001154#64) (ea := ea) (codeBs := ctTextBytes) (off := 0x30) (w := 0x3868694b#32)
        (inst := .ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0))
        (rb := rb) (rb' := rb1) (dq := .full) (dqDit := .discarded) (width := 1) (bs := [b])
        (ct0 := ct0) (effs := [.memRead ea 1])
        ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel) (by decide) rfl
        (by ct_eval; rw [extendVal_uxtx_zero, hx10, hx8]) rfl
        (by ct_eval; simp only [rb1, decodeMemSizedPure, List.getD, Bool.false_eq_true, ↓reduceIte,
              List.getElem?_cons_zero, Option.getD_some]; rw [bv_byte_zext_trunc_zext]; rfl)
        (by ct_eval; rw [extendVal_uxtx_zero, hx10, hx8]))
      (by unfold ctCode; sep_perm)
  have h25 : ReachesEffAt onExit 0x1001154#64 (ctCode ∗ ctTraceOwn (ct0 ++ d1) ∗ regsOwn rb1) 0x1001164#64
      (ctCode ∗ ctTraceOwn (ct0 ++ d1 ++ d25) ∗ regsOwn rb5) := by
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure (chainPure
        (stepCtPure (off := 0x34) (w := 0x5101856c#32)
          (inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 11#5) 0x61#12 false) (rb' := rb2)
          (heval := by
            have h61 : (BitVec.zeroExtend 64 (0x61#12 : BitVec 12)).truncate 32 = 0x61#32 := by decide
            ct_eval; dsimp only [rb1, rb2, w11, w12]; rw [bv_trunc32_zext64, h61, bv_trunc32_zext64]))
        (off := 0x38) (w := 0x5100816d#32)
        (inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 11#5) 0x20#12 false) (rb' := rb3)
        (heval := by
          have h20 : (BitVec.zeroExtend 64 (0x20#12 : BitVec 12)).truncate 32 = 0x20#32 := by decide
          ct_eval; dsimp only [rb2, rb3, rb1, w11, w13]; rw [bv_trunc32_zext64, h20, bv_trunc32_zext64]))
        (off := 0x3c) (w := 0x7100699f#32)
        (inst := .addSubImm .W32 .SUBS Reg.xzr (.gpr 12#5) 0x1a#12 false) (rb' := rb4)
        (heval := by
          have h1a : (BitVec.zeroExtend 64 (0x1a#12 : BitVec 12)).truncate 32 = 0x1a#32 := by decide
          ct_eval; dsimp only [rb3, rb4, rb2, flags4]; rw [bv_trunc32_zext64, bv_trunc32_zext64, h1a]))
        (off := 0x40) (w := 0x1a8b31ab#32)
        (inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .CC) (rb' := rb5)
        (heval := by
          have hcond4 : ConditionHolds .CC flags4 = decide (w12.toNat < (0x1a#32 : BitVec 32).toNat) := by
            simp only [flags4, conditionHolds_CC_subPState, BitVec.lt_def]
          ct_eval; dsimp only [rb4, rb5, rb3, rb2, rb1, sel5, w11]; rw [hcond4]
          split <;> (repeat rw [bv_trunc32_zext64]) <;> rfl)) ?_
    simp only [d25, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have hs6 : ReachesEffAt onExit 0x1001164#64
      (ctCode ∗ ctTraceOwn (ct0 ++ d1 ++ d25) ∗ memCredits 1 ∗ regsOwn rb5 ∗ ptsTo ea .full [b]) 0x1001168#64
      (ctCode ∗ ctTraceOwn (ct0 ++ d1 ++ d25 ++ d6) ∗ memSpent 1 ∗ regsOwn rb5 ∗ ptsTo ea .full [asciiUpperByte b]) :=
    ReachesEffAt.conseq (by unfold ctCode; sep_perm)
      (step_mem_write_ct_spend_ctx (onExit := onExit) (base := ctTextVaddr) (pc := 0x1001164#64)
        (nextPc := 0x1001168#64) (ea := ea) (codeBs := ctTextBytes) (off := 0x44) (w := 0x3828694b#32)
        (inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0))
        (rb := rb5) (rb' := rb5) (dqDit := .discarded) (oldBs := [b]) (newBs := [asciiUpperByte b])
        (ct0 := ct0 ++ d1 ++ d25) (effs := [.memWrite ea 1])
        ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel) (by decide) rfl
        (by
          have hup : rb5.x11.truncate 8 = asciiUpperByte b := ct_csel_asciiUpper b
          ct_eval; rw [extendVal_uxtx_zero, hup]; simp only [rb5, rb4, rb3, rb2, rb1, hx10, hx8, ea]; rfl) rfl
        (by ct_eval; rw [extendVal_uxtx_zero]; simp only [rb5, rb4, rb3, rb2, rb1, hx10, hx8, ea]))
      (by unfold ctCode; sep_perm)
  have h79 : ReachesEffAt onExit 0x1001168#64 (ctCode ∗ ctTraceOwn (ct0 ++ d1 ++ d25 ++ d6) ∗ regsOwn rb5)
      (if i + 1 < k then 0x1001150#64 else 0x1001174#64)
      (ctCode ∗ ctTraceOwn (ct0 ++ (d1 ++ d25 ++ d6 ++ d79)) ∗ regsOwn rb8) := by
    have hcond : ConditionHolds .NE flags8 = decide (i + 1 < k) := by
      have hbv : (BitVec.ofNat 64 k = BitVec.ofNat 64 (i + 1)) ↔ k = i + 1 :=
        ⟨fun h => by
          have ht := congrArg BitVec.toNat h
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht,
         fun h => by rw [h]⟩
      by_cases hlt : i + 1 < k
      · have hne : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 (i + 1) := fun h => by have := hbv.mp h; omega
        simp [flags8, hlt, bne, hne]
      · simp [flags8, hlt, bne, hbv.mpr (by omega)]
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure
        (stepCtPure (off := 0x48) (w := 0x91000508#32)
          (inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x1#12 false) (rb' := rb7)
          (heval := by
            have hadd8 : rb5.x8 + BitVec.zeroExtend 64 (0x1#12 : BitVec 12) = BitVec.ofNat 64 (i + 1) := by
              simp only [rb5, rb4, rb3, rb2, rb1, hx8]
              change BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1); rw [BitVec.ofNat_add]
            ct_eval; dsimp only [rb7]; rw [hadd8]))
        (off := 0x4c) (w := 0xeb08013f#32)
        (inst := .addSubShift .W64 .SUBS Reg.xzr (.gpr 9#5) (.gpr 8#5) .LSL 0) (rb' := rb8)
        (heval := by ct_eval; dsimp only [rb8, rb7, rb5, rb4, rb3, rb2, rb1, flags8]; rw [hx9]))
        (off := 0x50) (w := 0x54ffff01#32) (inst := .bCond .NE (-32#64)) (rb' := rb8)
        (heval := by dsimp only [evalPureInstr?, rb8]; rw [hcond]; by_cases hlt : i + 1 < k <;> simp [hlt] <;> rfl)) ?_
    simp only [d79, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have h19 :=
    (((ReachesEffAt.frame (memCredits 1) hs1).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent 1 ∗ memCredits 1 ∗ ptsTo ea .full [b]) h25) (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame (memSpent 1) hs6) (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent 1 ∗ memSpent 1 ∗ ptsTo ea .full [asciiUpperByte b]) h79) (by sep_perm))
  refine ReachesEffAt.conseq (by rw [show (2 : Nat) = 1 + 1 from rfl, memCredits_add]; sep_perm) h19 ?_
  rw [show (2 : Nat) = 1 + 1 from rfl, memSpent_add]
  refine Entails.trans (by sep_perm : _ ⊢
    (regsOwn rb8 ∗ (ctCode ∗ ctTraceOwn (ct0 ++ (d1 ++ d25 ++ d6 ++ d79)) ∗ (memSpent 1 ∗ memSpent 1) ∗
      ptsTo (buf + BitVec.ofNat 64 i) .full [asciiUpperByte b]))) ?_
  exact Entails.trans (sepConj_mono_left _ (packRegs
    (P := fun rb' => rb'.sp = rb.sp ∧ rb'.x8 = BitVec.ofNat 64 (i + 1) ∧
      rb'.x9 = BitVec.ofNat 64 k ∧ rb'.x10 = buf)
    rb8 ⟨rfl, rfl, hx9, hx10⟩)) (by sep_perm)

/-- Full inner loop (`0x1001150` → `0x1001174`) over `m > 0` remaining bytes starting at `i0`:
    spends `memCredits (2 * m)`, transforms `bs` to `bs.map asciiUpperByte`, and emits a single
    existential CT trace `ctDelta` independent of `onExit`, `bs`, and `rb`. -/
private theorem ct_inner_loop_ok (buf : BitVec 64) (k : Nat) (hk_le : k ≤ 64) (m i0 : Nat)
    (hsum : i0 + m = k) (hm_pos : 0 < m) :
    ∃ ctDelta : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop} (bs : List (BitVec 8)) (rb : MachineRegs) (ct0 : List Effect),
        bs.length = m → rb.x8 = BitVec.ofNat 64 i0 → rb.x9 = BitVec.ofNat 64 k → rb.x10 = buf →
        ReachesEffAt onExit 0x1001150#64
          (ctCode ∗ ctTraceOwn ct0 ∗ memCredits (2 * m) ∗ regsOwn rb ∗ ptsTo (buf + BitVec.ofNat 64 i0) .full bs)
          0x1001174#64
          (ctCode ∗ ctTraceOwn (ct0 ++ ctDelta) ∗ memSpent (2 * m) ∗
            (∃ₛ rb', ⌜rb'.sp = rb.sp ∧ rb'.x9 = BitVec.ofNat 64 k ∧ rb'.x10 = buf⌝ ∗ regsOwn rb') ∗
            ptsTo (buf + BitVec.ofNat 64 i0) .full (bs.map asciiUpperByte)) := by
  induction m generalizing i0 with
  | zero => omega
  | succ m' ih =>
    obtain ⟨ctOne, hone⟩ := ct_inner_iter_ok buf k i0 hk_le (by omega)
    cases m' with
    | zero =>
      refine ⟨ctOne, fun {onExit} bs rb ct0 hbs hx8 hx9 hx10 => ?_⟩
      rcases bs with _ | ⟨b, _ | _⟩ <;> simp at hbs
      have h1 := hone (onExit := onExit) b rb ct0 hx8 hx9 hx10
      simp only [show ¬ (i0 + 1 < k) by omega, ↓reduceIte] at h1
      refine ReachesEffAt.conseq Entails.rfl h1 ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((∃ₛ rb', ⌜rb'.sp = rb.sp ∧ rb'.x8 = BitVec.ofNat 64 (i0 + 1) ∧
          rb'.x9 = BitVec.ofNat 64 k ∧ rb'.x10 = buf⌝ ∗ regsOwn rb') ∗
         (ctCode ∗ ctTraceOwn (ct0 ++ ctOne) ∗ memSpent 2 ∗
          ptsTo (buf + BitVec.ofNat 64 i0) .full [asciiUpperByte b]))) ?_
      simp only [Nat.zero_add, Nat.mul_one, List.map_cons, List.map_nil]
      exact Entails.trans (sepConj_mono_left _ (weakenRegs
        (Q := fun rb' => rb'.sp = rb.sp ∧ rb'.x9 = BitVec.ofNat 64 k ∧ rb'.x10 = buf)
        fun _ ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩)) (by sep_perm)
    | succ m'' =>
      obtain ⟨ctRest, hrest⟩ := ih (i0 + 1) (by omega) (by omega)
      refine ⟨ctOne ++ ctRest, fun {onExit} bs rb ct0 hbs hx8 hx9 hx10 => ?_⟩
      rcases bs with _ | ⟨b, tl⟩; · simp at hbs
      have htl_len : tl.length = m'' + 1 := by simp at hbs; omega
      have h1 := hone (onExit := onExit) b rb ct0 hx8 hx9 hx10
      simp only [show i0 + 1 < k by omega, ↓reduceIte] at h1
      have hsplit_pts : ptsTo (buf + BitVec.ofNat 64 i0) .full (b :: tl) =
          (ptsTo (buf + BitVec.ofNat 64 i0) .full [b] ∗ ptsTo (buf + BitVec.ofNat 64 (i0 + 1)) .full tl) := by
        change ptsTo (buf + BitVec.ofNat 64 i0) .full ([b] ++ tl) = _
        rw [ptsTo_append (by simp; omega), List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hjoin_pts :
          (ptsTo (buf + BitVec.ofNat 64 i0) .full [asciiUpperByte b] ∗
           ptsTo (buf + BitVec.ofNat 64 (i0 + 1)) .full (tl.map asciiUpperByte)) =
          ptsTo (buf + BitVec.ofNat 64 i0) .full ((b :: tl).map asciiUpperByte) := by
        change _ = ptsTo (buf + BitVec.ofNat 64 i0) .full ([asciiUpperByte b] ++ tl.map asciiUpperByte)
        rw [ptsTo_append (by simp; omega), List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hcred : 2 * (m'' + 1 + 1) = 2 + 2 * (m'' + 1) := by omega
      refine ReachesEffAt.bind
        (ReachesEffAt.conseq (by rw [hcred, memCredits_add, hsplit_pts]; sep_perm)
          (ReachesEffAt.frame (memCredits (2 * (m'' + 1)) ∗ ptsTo (buf + BitVec.ofNat 64 (i0 + 1)) .full tl) h1)
          (by sep_perm : _ ⊢
            (∃ₛ rb1, ⌜rb1.sp = rb.sp ∧ rb1.x8 = BitVec.ofNat 64 (i0 + 1) ∧
              rb1.x9 = BitVec.ofNat 64 k ∧ rb1.x10 = buf⌝ ∗ regsOwn rb1) ∗
            (ctCode ∗ ctTraceOwn (ct0 ++ ctOne) ∗ memSpent 2 ∗
              ptsTo (buf + BitVec.ofNat 64 i0) .full [asciiUpperByte b] ∗
              memCredits (2 * (m'' + 1)) ∗ ptsTo (buf + BitVec.ofNat 64 (i0 + 1)) .full tl))) ?_
      refine reaches_unpack_regs fun rb1 ⟨hsp1, hx81, hx91, hx101⟩ => ?_
      refine ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent 2 ∗ ptsTo (buf + BitVec.ofNat 64 i0) .full [asciiUpperByte b])
          (hrest (onExit := onExit) tl rb1 (ct0 ++ ctOne) htl_len hx81 hx91 hx101)) ?_
      rw [hcred, memSpent_add, ← hjoin_pts, List.append_assoc, hsp1]; sep_perm

/-! ## 4. Exit Epilogue (`0x10011c0` → `SYS_exit_group`) -/

/-- Exit epilogue (`0x10011c0..0x10011cc`): given `rb.x9 = 0`, `memBoundCap memB`, and
    `memSpent memB`, exits cleanly with code `0` and observes both `ctTrace? tr = some (ct0 ++ ctEpi)`
    and `memAccessBytes tr = memB` via `EffExitObs.ct` and `EffExitObs.memExact`. -/
private theorem ct_exit_epilogue_ok :
    ∃ ctEpi : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop}
        (rb : MachineRegs) (ct0 : List Effect) (memB : Nat)
        (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
        rb.x9 = 0#64 →
        (∀ (fs : FsState) (tr : List Effect),
          fs.entries = entries → ctTrace? tr = some (ct0 ++ ctEpi) → memAccessBytes tr = memB →
          onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs } tr) →
        (ctCode ∗ ctTraceOwn ct0 ∗ memBoundCap memB ∗ memSpent memB ∗
          regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .full entries) ⊢
          ExecAtEff onExit 0x10011c0#64 := by
  refine ⟨[.pc 0x10011c0#64, .pc 0x10011c4#64, .pc 0x10011c8#64, .pc 0x10011cc#64,
           .svcObs SYS_EXIT_GROUP [0#64], .syscall (.exit 0#64)],
    fun {onExit} rb ct0 memB outBytes errBytes entries hx9 hexit => ?_⟩
  let flags1 : PState := subPState 0#64 0#64
  let rb1 : MachineRegs := { rb with pstate := flags1 }
  let rb2 : MachineRegs := { rb1 with x8 := SYS_EXIT_GROUP }
  let rb3 : MachineRegs := { rb2 with x0 := 0#64 }
  let ctPre := ((ct0 ++ [.pc 0x10011c0#64]) ++ [.pc 0x10011c4#64]) ++ [.pc 0x10011c8#64]
  have h13 : ReachesEffAt onExit 0x10011c0#64 (ctCode ∗ ctTraceOwn ct0 ∗ regsOwn rb) 0x10011cc#64
      (ctCode ∗ ctTraceOwn ctPre ∗ regsOwn rb3) :=
    chainPure (chainPure
      (stepCtPure (off := 0xa0) (w := 0xf100013f#32)
        (inst := .addSubImm .W64 .SUBS Reg.xzr (.gpr 9#5) 0#12 false) (rb' := rb1)
        (heval := by ct_eval; rw [bv_zext12_zero]; dsimp only [rb1, flags1]; rw [hx9]; rfl))
      (off := 0xa4) (w := 0x52800bc8#32) (inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5e#16 0) (rb' := rb2)
      (heval := by ct_eval; dsimp only [rb2, SYS_EXIT_GROUP]; rfl))
      (off := 0xa8) (w := 0x1a9f07e0#32) (inst := .condSelect .W32 .CSINC (.gpr 0#5) Reg.xzr Reg.xzr .EQ) (rb' := rb3)
      (heval := by
        have hcond : ConditionHolds .EQ flags1 = true := by decide
        ct_eval; dsimp only [rb3, rb2, rb1]; rw [hcond]; rfl)
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm)
      (ReachesEffAt.frame
        (memBoundCap memB ∗ memSpent memB ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
          fsEntries .full entries) h13) (by sep_perm)) ?_
  have hex := step_sys_exit_obs_ctx (onExit := onExit)
    (base := ctTextVaddr) (pc := 0x10011cc#64) (codeBs := ctTextBytes) (off := 0xac) (rb := rb3)
    (Robs := ctTraceOwn ctPre ∗ (memBoundCap memB ∗ memSpent memB))
    (outBytes := outBytes) (errBytes := errBytes) (dq := .full) (entries := entries)
    ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel)
    (Or.inr rfl) ((EffExitObs.ct ctPre).sep (EffExitObs.memExact memB))
    (fun eff fs ⟨hct_eff, hmem_eff⟩ hfs => hexit fs _ hfs
      (by rw [ctTrace?_append_some hct_eff rfl]; simp only [ctPre, List.append_assoc, List.cons_append, List.nil_append]; rfl)
      (by rw [memAccessBytes_append, hmem_eff]; rfl))
  exact Entails.trans (by unfold ctCode; sep_perm) (ExecAtEff.frame_drop (effectsIgnored ∗ ditOwn .discarded true) hex)

/-! ## 5. Outer Chunk Loop (`0x100114c` → `0x10011c0`): Existential CT + Exact `3k + 4r` Credits -/

/-- One outer-loop iteration (`0x100114c` → `0x100114c` or `0x10011c0`): uppercases `chunk`,
    writes it to `stdout`, reads the next chunk of `nextRem`, and spends
    `3 * chunkLen + min 64 nextRemLen` memory credits with a secret-independent CT delta. -/
private theorem ct_chunk_iter_ok (buf : BitVec 64) (chunkLen nextRemLen : Nat)
    (hk_pos : 0 < chunkLen) (hk_le : chunkLen ≤ 64) :
    let nextChunkLen := min 64 nextRemLen
    ∃ ctBody : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop}
        (chunk nextRem outBytes : List (BitVec 8)) (rb : MachineRegs) (ct0 : List Effect),
        chunk.length = chunkLen → nextRem.length = nextRemLen →
        rb.sp = buf → rb.x9 = BitVec.ofNat 64 chunkLen → rb.x10 = buf →
        ReachesEffAt onExit 0x100114c#64
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ct0 ∗
            memCredits (3 * chunkLen + nextChunkLen) ∗ regsOwn rb ∗
            ptsTo buf .full chunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
            stdinStream nextRem ∗ stdoutStream outBytes)
          (if nextRemLen = 0 then 0x10011c0#64 else 0x100114c#64)
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ ctBody) ∗
            memSpent (3 * chunkLen + nextChunkLen) ∗
            (∃ₛ rb', ⌜rb'.sp = buf ∧ rb'.x9 = BitVec.ofNat 64 nextChunkLen ∧ rb'.x10 = buf⌝ ∗ regsOwn rb') ∗
            ptsTo buf .full (nextRem.take 64) ∗
            ptsToUninit (buf + BitVec.ofNat 64 nextChunkLen) (64 - nextChunkLen) ∗
            stdinStream (nextRem.drop 64) ∗ stdoutStream (outBytes ++ chunk.map asciiUpperByte)) := by
  intro nextChunkLen
  obtain ⟨ctInner, hinner⟩ := ct_inner_loop_ok buf chunkLen hk_le chunkLen 0 (Nat.zero_add chunkLen) hk_pos
  let rbWritePub : MachineRegs :=
    { (default : MachineRegs) with x0 := 1#64, x1 := buf, x2 := BitVec.ofNat 64 chunkLen, x8 := SYS_WRITE }
  let rbReadPub : MachineRegs :=
    { (default : MachineRegs) with x0 := 0#64, x1 := buf, x2 := 64#64, x8 := SYS_READ }
  let dW : List Effect := [.pc 0x1001174#64, .pc 0x1001178#64, .pc 0x100117c#64, .pc 0x1001180#64, .pc 0x1001184#64]
  let dWsys := ctWriteStdoutDelta 0x1001188#64 rbWritePub chunkLen
  let dR : List Effect :=
    [.pc 0x100118c#64, .pc 0x1001190#64, .pc 0x1001194#64, .pc 0x1001198#64, .pc 0x100119c#64,
     .pc 0x10011a0#64, .pc 0x10011a4#64, .pc 0x10011a8#64, .pc 0x10011ac#64]
  let dRsys := ctReadStdinDelta 0x10011b0#64 rbReadPub nextChunkLen
  let dB : List Effect := [.pc 0x10011b4#64, .pc 0x10011b8#64, .pc 0x10011bc#64]
  let ctDelta : List Effect := [.pc 0x100114c#64] ++ ctInner ++ dW ++ dWsys ++ dR ++ dRsys ++ dB
  refine ⟨ctDelta, fun {onExit} chunk nextRem outBytes rb ct0 hchunk hrem hsp hx9 hx10 => ?_⟩
  let upChunk := chunk.map asciiUpperByte
  have hup_len : upChunk.length = chunkLen := by simp [upChunk, hchunk]
  let nextChunk := nextRem.take 64
  have hnext_len : nextChunk.length = nextChunkLen := by simp [nextChunk, nextChunkLen, hrem]
  have hnext_le : nextChunkLen ≤ 64 := Nat.min_le_left ..
  have hcred_split : 3 * chunkLen + nextChunkLen = 2 * chunkLen + (chunkLen + nextChunkLen) := by omega
  let rb0 : MachineRegs := { rb with x8 := 0#64 }
  let ct1 := (ct0 ++ [.pc 0x100114c#64]) ++ ctInner
  have h0_in : ReachesEffAt onExit 0x100114c#64
      (ctCode ∗ ctTraceOwn ct0 ∗ memCredits (2 * chunkLen) ∗ regsOwn rb ∗ ptsTo buf .full chunk) 0x1001174#64
      ((∃ₛ rbL, ⌜rbL.sp = buf ∧ rbL.x9 = BitVec.ofNat 64 chunkLen ∧ rbL.x10 = buf⌝ ∗ regsOwn rbL) ∗
        (ctCode ∗ ctTraceOwn ct1 ∗ memSpent (2 * chunkLen) ∗ ptsTo buf .full upChunk)) := by
    have hs0 : ReachesEffAt onExit 0x100114c#64 (ctCode ∗ ctTraceOwn ct0 ∗ regsOwn rb)
        0x1001150#64 (ctCode ∗ ctTraceOwn (ct0 ++ [.pc 0x100114c#64]) ∗ regsOwn rb0) :=
      stepCtPure (off := 0x2c) (w := 0xaa1f03e8#32)
        (inst := .logicalShift .W64 .ORR (.gpr 8#5) Reg.xzr Reg.xzr .LSL 0) (rb' := rb0)
        (heval := by ct_eval; dsimp only [rb0]; rfl)
    have hin := hinner (onExit := onExit) chunk rb0 (ct0 ++ [.pc 0x100114c#64]) hchunk rfl hx9 hx10
    rw [BitVec.add_zero] at hin
    refine (ReachesEffAt.conseq (by sep_perm)
      (ReachesEffAt.frame (memCredits (2 * chunkLen) ∗ ptsTo buf .full chunk) hs0) (by sep_perm)).bind ?_
    refine ReachesEffAt.conseq (by sep_perm) hin ?_
    rw [show rb0.sp = buf from hsp]; sep_perm
  refine ReachesEffAt.bind
    (ReachesEffAt.conseq (by rw [hcred_split, memCredits_add, memCredits_add]; sep_perm)
      (ReachesEffAt.frame
        (syscallTraceIgnored ∗ memCredits chunkLen ∗ memCredits nextChunkLen ∗
          ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
          stdinStream nextRem ∗ stdoutStream outBytes) h0_in)
      (by sep_perm : _ ⊢
        (∃ₛ rbL, ⌜rbL.sp = buf ∧ rbL.x9 = BitVec.ofNat 64 chunkLen ∧ rbL.x10 = buf⌝ ∗ regsOwn rbL) ∗
        (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ct1 ∗ memSpent (2 * chunkLen) ∗
          memCredits chunkLen ∗ memCredits nextChunkLen ∗ ptsTo buf .full upChunk ∗
          ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
          stdinStream nextRem ∗ stdoutStream outBytes))) ?_
  refine reaches_unpack_regs fun rbL ⟨hspL, hx9L, hx10L⟩ => ?_
  let rbW1 : MachineRegs := { rbL with x11 := 0#64 }
  let rbW2 : MachineRegs := { rbW1 with x0 := 1#64 }
  let rbW3 : MachineRegs := { rbW2 with x2 := BitVec.ofNat 64 chunkLen }
  let rbW4 : MachineRegs := { rbW3 with x1 := buf }
  let rbW5 : MachineRegs := { rbW4 with x8 := SYS_WRITE }
  let rbW6 : MachineRegs := { rbW5 with x0 := BitVec.ofNat 64 chunkLen }
  let flagsW7 := subPState (BitVec.ofNat 64 chunkLen) 0#64
  let rbW7 : MachineRegs := { rbW6 with pstate := flagsW7 }
  let rbW8 : MachineRegs := { rbW7 with x11 := BitVec.ofNat 64 chunkLen }
  let flagsW9 := subPState (BitVec.ofNat 64 chunkLen) (BitVec.ofNat 64 chunkLen)
  let rbW9 : MachineRegs := { rbW8 with pstate := flagsW9 }
  let rbR1 : MachineRegs := { rbW9 with x0 := 0#64 }
  let rbR2 : MachineRegs := { rbR1 with x1 := buf }
  let rbR3 : MachineRegs := { rbR2 with x2 := 64#64 }
  let rbR4 : MachineRegs := { rbR3 with x8 := SYS_READ }
  let rbR5 : MachineRegs := { rbR4 with x0 := BitVec.ofNat 64 nextChunkLen }
  let rbR6 : MachineRegs := { rbR5 with x9 := BitVec.ofNat 64 nextChunkLen }
  let flagsR7 := subPState (BitVec.ofNat 64 nextChunkLen) 1#64
  let rbR7 : MachineRegs := { rbR6 with pstate := flagsR7 }
  have hw15 : ReachesEffAt onExit 0x1001174#64 (ctCode ∗ ctTraceOwn ct1 ∗ regsOwn rbL) 0x1001188#64
      (ctCode ∗ ctTraceOwn (ct1 ++ dW) ∗ regsOwn rbW5) := by
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure (chainPure (chainPure
        (stepCtPure (off := 0x54) (w := 0xaa1f03eb#32)
          (inst := .logicalShift .W64 .ORR (.gpr 11#5) Reg.xzr Reg.xzr .LSL 0) (rb' := rbW1)
          (heval := by ct_eval; dsimp only [rbW1]; rfl))
        (off := 0x58) (w := 0x52800020#32) (inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0) (rb' := rbW2)
        (heval := by ct_eval; dsimp only [rbW2]; rfl))
        (off := 0x5c) (w := 0xcb0b0122#32)
        (inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 9#5) (.gpr 11#5) .LSL 0) (rb' := rbW3)
        (heval := by ct_eval; dsimp only [rbW3, rbW2, rbW1]; rw [hx9L, BitVec.sub_zero]))
        (off := 0x60) (w := 0x8b0b0141#32)
        (inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 10#5) (.gpr 11#5) .LSL 0) (rb' := rbW4)
        (heval := by ct_eval; dsimp only [rbW4, rbW3, rbW2, rbW1]; rw [hx10L, BitVec.add_zero]))
        (off := 0x64) (w := 0x52800808#32) (inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0) (rb' := rbW5)
        (heval := by ct_eval; dsimp only [rbW5, SYS_WRITE]; rfl)) ?_
    simp only [dW, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have hwrite : ReachesEffAt onExit 0x1001188#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct1 ++ dW) ∗ memCredits chunkLen ∗
        regsOwn rbW5 ∗ ptsTo buf .full upChunk ∗ stdoutStream outBytes) 0x100118c#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct1 ++ dW ++ dWsys) ∗ memSpent chunkLen ∗
        regsOwn rbW6 ∗ ptsTo buf .full upChunk ∗ stdoutStream (outBytes ++ upChunk)) := by
    have hmax_up : upChunk.length ≤ MAX_RW_COUNT := by
      have : 64 ≤ MAX_RW_COUNT := by decide
      omega
    have hlen_w5 : rbW5.x2.toNat = upChunk.length := by
      simp only [rbW5, rbW4, rbW3, hup_len]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h := ReachesEffAt.frame (ditOwn .discarded true)
      (step_sys_write_stdout_ct_spend_ctx (onExit := onExit)
        (base := ctTextVaddr) (pc := 0x1001188#64) (codeBs := ctTextBytes) (off := 0x68)
        (rb := rbW5) (dq := .full) (bs := upChunk) (outBytes := outBytes) (ct0 := ct1 ++ dW)
        ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel)
        rfl rfl hlen_w5 hmax_up (fun h => by rw [h] at hup_len; simp at hup_len; omega))
    have hwd : ctWriteStdoutDelta 0x1001188#64 rbW5 upChunk.length = dWsys := by rw [hup_len]; rfl
    rw [show rbW5.x1 = buf from rfl, hwd, hup_len, show (0x1001188#64 : BitVec 64) + 4#64 = 0x100118c#64 from rfl] at h
    exact ReachesEffAt.conseq (by unfold ctCode; sep_perm) h (by unfold ctCode; sep_perm)
  have hw7_r4 : ReachesEffAt onExit 0x100118c#64 (ctCode ∗ ctTraceOwn (ct1 ++ dW ++ dWsys) ∗ regsOwn rbW6) 0x10011b0#64
      (ctCode ∗ ctTraceOwn (ct1 ++ dW ++ dWsys ++ dR) ∗ regsOwn rbR4) := by
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure (chainPure (chainPure (chainPure (chainPure (chainPure (chainPure
        (stepCtPure (off := 0x6c) (w := 0xf100001f#32)
          (inst := .addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0#12 false) (rb' := rbW7)
          (heval := by ct_eval; rw [bv_zext12_zero]))
        (off := 0x70) (w := 0x5400020d#32) (inst := .bCond .LE 64#64) (nextPc := 0x1001194#64) (rb' := rbW7)
        (heval := by dsimp only [evalPureInstr?, rbW7]; rw [cmp64_zero_le_false chunkLen hk_pos hk_le]; rfl))
        (off := 0x74) (w := 0x8b0b000b#32)
        (inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 11#5) .LSL 0) (rb' := rbW8)
        (heval := by ct_eval; dsimp only [rbW8, rbW7, rbW6, rbW5, rbW4, rbW3, rbW2, rbW1]; rw [BitVec.add_zero]))
        (off := 0x78) (w := 0xeb09017f#32)
        (inst := .addSubShift .W64 .SUBS Reg.xzr (.gpr 11#5) (.gpr 9#5) .LSL 0) (rb' := rbW9)
        (heval := by ct_eval; dsimp only [rbW9, rbW8, rbW7, rbW6, rbW5, rbW4, rbW3, rbW2, rbW1, flagsW9]; rw [hx9L]))
        (off := 0x7c) (w := 0x54fffeeb#32) (inst := .bCond .LT (-36#64)) (nextPc := 0x10011a0#64) (rb' := rbW9)
        (heval := by dsimp only [evalPureInstr?, rbW9]; rw [cmp64_self_lt_false (BitVec.ofNat 64 chunkLen)]; rfl))
        (off := 0x80) (w := 0xaa1f03e0#32)
        (inst := .logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) (rb' := rbR1)
        (heval := by ct_eval; dsimp only [rbR1]; rfl))
        (off := 0x84) (w := 0x910003e1#32)
        (inst := .addSubImm .W64 .ADD (.gpr 1#5) Reg.sp 0#12 false) (rb' := rbR2)
        (heval := by ct_eval; dsimp only [rbR2, rbR1, rbW9, rbW8, rbW7, rbW6, rbW5, rbW4, rbW3, rbW2, rbW1]; rw [hspL, bv_zext12_zero, BitVec.add_zero]))
        (off := 0x88) (w := 0x52800802#32) (inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) (rb' := rbR3)
        (heval := by ct_eval; dsimp only [rbR3]; rfl))
        (off := 0x8c) (w := 0x528007e8#32) (inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) (rb' := rbR4)
        (heval := by ct_eval; dsimp only [rbR4, SYS_READ]; rfl)) ?_
    simp only [dR, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have hread : ReachesEffAt onExit 0x10011b0#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct1 ++ dW ++ dWsys ++ dR) ∗ memCredits nextChunkLen ∗
        regsOwn rbR4 ∗ ptsTo buf .full upChunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗ stdinStream nextRem) 0x10011b4#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct1 ++ dW ++ dWsys ++ dR ++ dRsys) ∗
        memSpent nextChunkLen ∗ regsOwn rbR5 ∗ ptsTo buf .full nextChunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 nextChunkLen) (64 - nextChunkLen) ∗ stdinStream (nextRem.drop 64)) := by
    refine ReachesEffAt.bupd_left
      (Entails.trans (by sep_perm : _ ⊢
        (ptsTo buf .full upChunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen)) ∗
        (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct1 ++ dW ++ dWsys ++ dR) ∗ memCredits nextChunkLen ∗
          regsOwn rbR4 ∗ stdinStream nextRem))
        (Entails.trans (sepConj_mono_left _ (reuninit_buf64 buf upChunk chunkLen hup_len hk_le))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono Entails.rfl)))) ?_
    have h := ReachesEffAt.frame (ditOwn .discarded true)
      (step_sys_read_stdin_ct_spend_ctx (onExit := onExit)
        (base := ctTextVaddr) (pc := 0x10011b0#64) (codeBs := ctTextBytes) (off := 0x90)
        (rb := rbR4) (rem := nextRem) (ct0 := ct1 ++ dW ++ dWsys ++ dR)
        ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel)
        rfl rfl (by change (64#64 : BitVec 64).toNat ≤ MAX_RW_COUNT; decide) (fun h => by cases h))
    rw [show rbR4.x1 = buf from rfl, show rbR4.x2.toNat = 64 from rfl,
      show nextRem.take 64 = nextChunk from rfl, hnext_len,
      show ctReadStdinDelta 0x10011b0#64 rbR4 nextChunkLen = dRsys from rfl,
      show (0x10011b0#64 : BitVec 64) + 4#64 = 0x10011b4#64 from rfl] at h
    exact ReachesEffAt.conseq (by unfold ctCode; sep_perm) h (by unfold ctCode; sep_perm)
  have hr68 : ReachesEffAt onExit 0x10011b4#64 (ctCode ∗ ctTraceOwn (ct1 ++ dW ++ dWsys ++ dR ++ dRsys) ∗ regsOwn rbR5)
      (if nextRemLen = 0 then 0x10011c0#64 else 0x100114c#64)
      (ctCode ∗ ctTraceOwn (ct0 ++ ctDelta) ∗ regsOwn rbR7) := by
    have hge : ConditionHolds .GE flagsR7 = !decide (nextRemLen = 0) := by
      rw [cmp64_one_ge_iff nextChunkLen hnext_le]; by_cases hz : nextRemLen = 0 <;> simp [nextChunkLen, hz]
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure
        (stepCtPure (off := 0x94) (w := 0xaa0003e9#32)
          (inst := .logicalShift .W64 .ORR (.gpr 9#5) Reg.xzr (.gpr 0#5) .LSL 0) (rb' := rbR6)
          (heval := by ct_eval; dsimp only [rbR6, rbR5]; rw [BitVec.zero_or]))
        (off := 0x98) (w := 0xf100041f#32)
        (inst := .addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0x1#12 false) (rb' := rbR7)
        (heval := by ct_eval; dsimp only [rbR7, rbR6, rbR5, flagsR7]; rfl))
        (off := 0x9c) (w := 0x54fffc8a#32) (inst := .bCond .GE (-112#64)) (rb' := rbR7)
        (heval := by dsimp only [evalPureInstr?, rbR7]; rw [hge]; by_cases hz : nextRemLen = 0 <;> simp [hz] <;> rfl)) ?_
    simp only [ct1, ctDelta, dB, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have htail :=
    ((((ReachesEffAt.frame
      (syscallTraceIgnored ∗ memSpent (2 * chunkLen) ∗ memCredits chunkLen ∗ memCredits nextChunkLen ∗
        ptsTo buf .full upChunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
        stdinStream nextRem ∗ stdoutStream outBytes) hw15).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent (2 * chunkLen) ∗ memCredits nextChunkLen ∗
          ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗ stdinStream nextRem) hwrite)
        (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (syscallTraceIgnored ∗ memSpent (2 * chunkLen) ∗ memSpent chunkLen ∗ memCredits nextChunkLen ∗
          ptsTo buf .full upChunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
          stdinStream nextRem ∗ stdoutStream (outBytes ++ upChunk)) hw7_r4)
        (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent (2 * chunkLen) ∗ memSpent chunkLen ∗ stdoutStream (outBytes ++ upChunk)) hread)
        (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (syscallTraceIgnored ∗ memSpent (2 * chunkLen) ∗ memSpent chunkLen ∗ memSpent nextChunkLen ∗
          ptsTo buf .full nextChunk ∗ ptsToUninit (buf + BitVec.ofNat 64 nextChunkLen) (64 - nextChunkLen) ∗
          stdinStream (nextRem.drop 64) ∗ stdoutStream (outBytes ++ upChunk)) hr68)
        (by sep_perm))
  refine ReachesEffAt.conseq (by sep_perm) htail ?_
  rw [hcred_split, memSpent_add, memSpent_add]
  refine Entails.trans (by sep_perm : _ ⊢
    (regsOwn rbR7 ∗ (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ ctDelta) ∗
      (memSpent (2 * chunkLen) ∗ (memSpent chunkLen ∗ memSpent nextChunkLen)) ∗
      ptsTo buf .full nextChunk ∗ ptsToUninit (buf + BitVec.ofNat 64 nextChunkLen) (64 - nextChunkLen) ∗
      stdinStream (nextRem.drop 64) ∗ stdoutStream (outBytes ++ upChunk)))) ?_
  exact Entails.trans (sepConj_mono_left _ (packRegs
    (P := fun rb' => rb'.sp = buf ∧ rb'.x9 = BitVec.ofNat 64 nextChunkLen ∧ rb'.x10 = buf)
    rbR7 ⟨hspL, rfl, hx10L⟩)) (by sep_perm)

/-- Full outer chunk loop (`0x100114c` → `0x10011c0`) by strong induction on `nextRemLen`:
    processes `chunk` and all remaining `nextRem` bytes, spending `3 * chunkLen + 4 * nextRemLen`
    memory credits and emitting a secret-independent existential CT trace `ctLoop`. -/
private theorem ct_chunk_loop_ok (buf : BitVec 64) (nextRemLen chunkLen : Nat)
    (hk_pos : 0 < chunkLen) (hk_le : chunkLen ≤ 64) :
    ∃ ctLoop : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop}
        (chunk nextRem outBytes : List (BitVec 8)) (rb : MachineRegs) (ct0 : List Effect),
        chunk.length = chunkLen → nextRem.length = nextRemLen →
        rb.sp = buf → rb.x9 = BitVec.ofNat 64 chunkLen → rb.x10 = buf →
        ReachesEffAt onExit 0x100114c#64
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ct0 ∗
            memCredits (3 * chunkLen + 4 * nextRemLen) ∗ regsOwn rb ∗
            ptsTo buf .full chunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunkLen) (64 - chunkLen) ∗
            stdinStream nextRem ∗ stdoutStream outBytes)
          0x10011c0#64
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ ctLoop) ∗
            memSpent (3 * chunkLen + 4 * nextRemLen) ∗
            (∃ₛ rb', ⌜rb'.x9 = 0#64⌝ ∗ regsOwn rb') ∗
            stdoutStream (outBytes ++ (chunk ++ nextRem).map asciiUpperByte)) := by
  induction nextRemLen using Nat.strongRecOn generalizing chunkLen with
  | ind nextRemLen ih =>
    obtain ⟨ctBody, hbody⟩ := ct_chunk_iter_ok buf chunkLen nextRemLen hk_pos hk_le
    by_cases hz : nextRemLen = 0
    · subst hz
      refine ⟨ctBody, fun {onExit} chunk nextRem outBytes rb ct0 hchunk hrem hsp hx9 hx10 => ?_⟩
      have hnil : nextRem = [] := List.eq_nil_of_length_eq_zero hrem
      have h1 := hbody (onExit := onExit) chunk nextRem outBytes rb ct0 hchunk hrem hsp hx9 hx10
      simp only [↓reduceIte, Nat.min_zero, Nat.mul_zero, Nat.add_zero] at h1 ⊢
      refine ReachesEffAt.conseq Entails.rfl h1 ?_
      rw [hnil, List.append_nil]
      refine Entails.trans (by sep_perm : _ ⊢
        ((∃ₛ rb', ⌜rb'.sp = buf ∧ rb'.x9 = BitVec.ofNat 64 0 ∧ rb'.x10 = buf⌝ ∗ regsOwn rb') ∗
         (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ ctBody) ∗
          memSpent (3 * chunkLen) ∗ stdoutStream (outBytes ++ chunk.map asciiUpperByte))) ∗
        (ptsTo buf .full ([].take 64) ∗ ptsToUninit (buf + BitVec.ofNat 64 0) (64 - 0) ∗
          stdinStream ([].drop 64))) ?_
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (sepConj_mono_left _ (weakenRegs (Q := fun rb' => rb'.x9 = 0#64) fun _ ⟨_, hx9', _⟩ => hx9')) (by sep_perm))
    · let nextChunkLen := min 64 nextRemLen
      let restRemLen := nextRemLen - 64
      have hmem_split : 3 * chunkLen + 4 * nextRemLen =
          (3 * chunkLen + nextChunkLen) + (3 * nextChunkLen + 4 * restRemLen) := by omega
      obtain ⟨ctRest, hrest⟩ := ih restRemLen (by omega) nextChunkLen (by omega) (Nat.min_le_left ..)
      refine ⟨ctBody ++ ctRest, fun {onExit} chunk nextRem outBytes rb ct0 hchunk hrem hsp hx9 hx10 => ?_⟩
      have h1 := hbody (onExit := onExit) chunk nextRem outBytes rb ct0 hchunk hrem hsp hx9 hx10
      simp only [hz, ↓reduceIte] at h1
      refine ReachesEffAt.bind
        (ReachesEffAt.conseq (by rw [hmem_split, memCredits_add]; sep_perm)
          (ReachesEffAt.frame (memCredits (3 * nextChunkLen + 4 * restRemLen)) h1)
          (by sep_perm : _ ⊢
            (∃ₛ rb1, ⌜rb1.sp = buf ∧ rb1.x9 = BitVec.ofNat 64 nextChunkLen ∧ rb1.x10 = buf⌝ ∗ regsOwn rb1) ∗
            (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ ctBody) ∗
              memSpent (3 * chunkLen + nextChunkLen) ∗ memCredits (3 * nextChunkLen + 4 * restRemLen) ∗
              ptsTo buf .full (nextRem.take 64) ∗
              ptsToUninit (buf + BitVec.ofNat 64 nextChunkLen) (64 - nextChunkLen) ∗
              stdinStream (nextRem.drop 64) ∗ stdoutStream (outBytes ++ chunk.map asciiUpperByte)))) ?_
      refine reaches_unpack_regs fun rb1 ⟨hsp1, hx91, hx101⟩ => ?_
      refine ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memSpent (3 * chunkLen + nextChunkLen))
          (hrest (onExit := onExit) (nextRem.take 64) (nextRem.drop 64) (outBytes ++ chunk.map asciiUpperByte)
            rb1 (ct0 ++ ctBody) (by simp [nextChunkLen, hrem]) (by simp [restRemLen, hrem]) hsp1 hx91 hx101)) ?_
      have hout : (outBytes ++ chunk.map asciiUpperByte) ++
          (nextRem.take 64 ++ nextRem.drop 64).map asciiUpperByte =
          outBytes ++ (chunk ++ nextRem).map asciiUpperByte := by
        rw [List.take_append_drop, List.map_append, List.append_assoc]
      rw [hout, hmem_split, memSpent_add (3 * chunkLen + nextChunkLen), List.append_assoc]; sep_perm

/-! ## 6. Prologue (`0x1001120` → `0x10011c0` / `0x100114c`) & Unified Whole-Binary Theorem -/

/-- Prologue (`0x1001120..0x1001148`): allocates the 64-byte stack buffer, enables `PSTATE.DIT = 1`
    permanently (`ditOwn_persist`), performs the first `SYS_read`, and branches to exit (`n = 0`)
    or the outer chunk loop (`n > 0`), spending `min 64 n` memory credits. -/
private theorem ct_prologue_ok (sp0 : BitVec 64) (n : Nat) :
    let buf := sp0 - 64#64
    let fcLen := min 64 n
    ∃ ctPro : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop} (stdin : List (BitVec 8)),
        stdin.length = n →
        ReachesEffAt onExit 0x1001120#64
          (codeAt ctTextVaddr ctTextBytes ∗ ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
            memCredits fcLen ∗ regsOwn (initMachineRegs sp0) ∗ ptsToUninit buf 64 ∗ stdinStream stdin)
          (if n = 0 then 0x10011c0#64 else 0x100114c#64)
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ctPro ∗ memSpent fcLen ∗
            (∃ₛ rb, ⌜rb.sp = buf ∧ rb.x9 = BitVec.ofNat 64 fcLen ∧ rb.x10 = buf⌝ ∗ regsOwn rb) ∗
            ptsTo buf .full (stdin.take 64) ∗
            ptsToUninit (buf + BitVec.ofNat 64 fcLen) (64 - fcLen) ∗ stdinStream (stdin.drop 64)) := by
  intro buf fcLen
  let rb0 := initMachineRegs sp0
  let rb1 : MachineRegs := { rb0 with sp := buf }
  let rb2 : MachineRegs := { rb1 with x0 := 0#64 }
  let rb3 : MachineRegs := { rb2 with x1 := buf }
  let rb4 : MachineRegs := { rb3 with x2 := 64#64 }
  let rb5 : MachineRegs := { rb4 with x8 := SYS_READ }
  let rb6 : MachineRegs := { rb5 with x0 := BitVec.ofNat 64 fcLen }
  let rb7 : MachineRegs := { rb6 with x9 := BitVec.ofNat 64 fcLen }
  let flags8 := subPState (BitVec.ofNat 64 fcLen) 1#64
  let rb8 : MachineRegs := { rb7 with pstate := flags8 }
  let rb9 : MachineRegs := { rb8 with x10 := buf }
  let dP1 : List Effect :=
    [.pc 0x1001120#64, .nonDit [sp0], .pc 0x1001124#64,
     .pc 0x1001128#64, .pc 0x100112c#64, .pc 0x1001130#64, .pc 0x1001134#64]
  let dR1 := ctReadStdinDelta 0x1001138#64 rb5 fcLen
  let dP2 : List Effect := [.pc 0x100113c#64, .pc 0x1001140#64, .pc 0x1001144#64, .pc 0x1001148#64]
  refine ⟨dP1 ++ dR1 ++ dP2, fun {onExit} stdin hstdin => ?_⟩
  have hfc_len : (stdin.take 64).length = fcLen := by simp [fcLen, hstdin]
  have hp_dit : ReachesEffAt onExit 0x1001124#64
      (codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗
        ctTraceOwn [.pc 0x1001120#64, .nonDit [sp0]] ∗ ditOwn .full false ∗ regsOwn rb1) 0x1001128#64
      (ctCode ∗ ctTraceOwn ([.pc 0x1001120#64, .nonDit [sp0]] ++ [.pc 0x1001124#64]) ∗ regsOwn rb1) := by
    have hp_raw := step_msr_dit_ct_ctx (onExit := onExit)
      (base := ctTextVaddr) (pc := 0x1001124#64) (bs := ctTextBytes) (off := 0x4)
      (w := 0xd503415f#32) (imm4 := 1#4) (oldDit := false) (ct0 := [.pc 0x1001120#64, .nonDit [sp0]])
      ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    have hpers :
        ((codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗
          ctTraceOwn ([.pc 0x1001120#64, .nonDit [sp0]] ++ [.pc 0x1001124#64]) ∗ ditOwn .full true) ∗ regsOwn rb1) ⊢
        |==> (ctCode ∗ ctTraceOwn ([.pc 0x1001120#64, .nonDit [sp0]] ++ [.pc 0x1001124#64]) ∗ regsOwn rb1) :=
      Entails.trans (by sep_perm : _ ⊢
        (ditOwn .full true ∗ (codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗
          ctTraceOwn ([.pc 0x1001120#64, .nonDit [sp0]] ++ [.pc 0x1001124#64]) ∗ regsOwn rb1)))
        (Entails.trans (sepConj_mono_left _ (ditOwn_persist .full true))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by unfold ctCode; sep_perm))))
    exact (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame (regsOwn rb1) hp_raw) Entails.rfl).bind
      (ReachesEffAt.bupd_left hpers ReachesEffAt.refl)
  have hpro1 : ReachesEffAt onExit 0x1001120#64
      (codeAt ctTextVaddr ctTextBytes ∗ effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ regsOwn rb0) 0x1001138#64
      (ctCode ∗ ctTraceOwn dP1 ∗ regsOwn rb5) := by
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure (chainPure (chainPure
        ((stepSubSpDit0 (onExit := onExit) sp0).bind hp_dit)
        (off := 0x8) (w := 0xaa1f03e0#32)
        (inst := .logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) (rb' := rb2)
        (heval := by ct_eval; dsimp only [rb2]; rfl))
        (off := 0xc) (w := 0x910003e1#32)
        (inst := .addSubImm .W64 .ADD (.gpr 1#5) Reg.sp 0#12 false) (rb' := rb3)
        (heval := by ct_eval; dsimp only [rb3, rb2, rb1]; rw [bv_zext12_zero, BitVec.add_zero]))
        (off := 0x10) (w := 0x52800802#32) (inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) (rb' := rb4)
        (heval := by ct_eval; dsimp only [rb4]; rfl))
        (off := 0x14) (w := 0x528007e8#32) (inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) (rb' := rb5)
        (heval := by ct_eval; dsimp only [rb5, SYS_READ]; rfl)) ?_
    simp only [dP1, List.cons_append, List.nil_append]; exact Entails.rfl
  have hread1 : ReachesEffAt onExit 0x1001138#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn dP1 ∗ memCredits fcLen ∗
        regsOwn rb5 ∗ ptsToUninit buf 64 ∗ stdinStream stdin) 0x100113c#64
      (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (dP1 ++ dR1) ∗ memSpent fcLen ∗ regsOwn rb6 ∗
        ptsTo buf .full (stdin.take 64) ∗ ptsToUninit (buf + BitVec.ofNat 64 fcLen) (64 - fcLen) ∗
        stdinStream (stdin.drop 64)) := by
    have h := ReachesEffAt.frame (ditOwn .discarded true)
      (step_sys_read_stdin_ct_spend_ctx (onExit := onExit)
        (base := ctTextVaddr) (pc := 0x1001138#64) (codeBs := ctTextBytes) (off := 0x18)
        (rb := rb5) (rem := stdin) (ct0 := dP1)
        ctTextBytes_len_le (ctTextBytes_len ▸ by decide) (by decide) (by decide) (by decide +kernel)
        rfl rfl (by change (64#64 : BitVec 64).toNat ≤ MAX_RW_COUNT; decide) (fun h => by cases h))
    rw [show rb5.x1 = buf from rfl, show rb5.x2.toNat = 64 from rfl, hfc_len,
      show (0x1001138#64 : BitVec 64) + 4#64 = 0x100113c#64 from rfl] at h
    exact ReachesEffAt.conseq (by unfold ctCode; sep_perm) h (by unfold ctCode; sep_perm)
  have hpro2 : ReachesEffAt onExit 0x100113c#64 (ctCode ∗ ctTraceOwn (dP1 ++ dR1) ∗ regsOwn rb6)
      (if n = 0 then 0x10011c0#64 else 0x100114c#64) (ctCode ∗ ctTraceOwn (dP1 ++ dR1 ++ dP2) ∗ regsOwn rb9) := by
    have hlt : ConditionHolds .LT flags8 = decide (n = 0) := by
      rw [cmp64_one_lt_iff fcLen (Nat.min_le_left ..)]; by_cases hz : n = 0 <;> simp [fcLen, hz]
    refine ReachesEffAt.conseq Entails.rfl
      (chainPure (chainPure (chainPure
        (stepCtPure (off := 0x1c) (w := 0xaa0003e9#32)
          (inst := .logicalShift .W64 .ORR (.gpr 9#5) Reg.xzr (.gpr 0#5) .LSL 0) (rb' := rb7)
          (heval := by ct_eval; dsimp only [rb7, rb6]; rw [BitVec.zero_or]))
        (off := 0x20) (w := 0xf100041f#32)
        (inst := .addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0x1#12 false) (rb' := rb8)
        (heval := by ct_eval; dsimp only [rb8, rb7, rb6, flags8]; rfl))
        (off := 0x24) (w := 0x910003ea#32)
        (inst := .addSubImm .W64 .ADD (.gpr 10#5) Reg.sp 0#12 false) (rb' := rb9)
        (heval := by ct_eval; dsimp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]; rw [bv_zext12_zero, BitVec.add_zero]))
        (off := 0x28) (w := 0x540003cb#32) (inst := .bCond .LT 120#64) (rb' := rb9)
        (heval := by dsimp only [evalPureInstr?, rb9, rb8]; rw [hlt]; by_cases hz : n = 0 <;> simp [hz] <;> rfl)) ?_
    simp only [dP2, List.append_assoc, List.cons_append, List.nil_append]; exact Entails.rfl
  have hall :=
    ((ReachesEffAt.frame (syscallTraceIgnored ∗ memCredits fcLen ∗ ptsToUninit buf 64 ∗ stdinStream stdin) hpro1).bind
      (ReachesEffAt.conseq (by sep_perm) hread1 (by sep_perm))).bind
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (syscallTraceIgnored ∗ memSpent fcLen ∗ ptsTo buf .full (stdin.take 64) ∗
          ptsToUninit (buf + BitVec.ofNat 64 fcLen) (64 - fcLen) ∗ stdinStream (stdin.drop 64)) hpro2)
        (by sep_perm))
  refine ReachesEffAt.conseq (by unfold ctModeCtx; sep_perm) hall ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (regsOwn rb9 ∗ (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (dP1 ++ dR1 ++ dP2) ∗ memSpent fcLen ∗
      ptsTo buf .full (stdin.take 64) ∗ ptsToUninit (buf + BitVec.ofNat 64 fcLen) (64 - fcLen) ∗
      stdinStream (stdin.drop 64)))) ?_
  exact Entails.trans (sepConj_mono_left _ (packRegs
    (P := fun rb => rb.sp = buf ∧ rb.x9 = BitVec.ofNat 64 fcLen ∧ rb.x10 = buf)
    rb9 ⟨rfl, rfl, rfl⟩)) (by sep_perm)

/-- Whole-program `ExecAtEff` derivation parameterized only by public `(sp0, n)`. -/
private theorem ctUpper_exec_ct_mem (sp0 : BitVec 64) (n : Nat) :
    ∃ ct : List Effect,
      ∀ {onExit : ProcessOutcome → List Effect → Prop}
        (stdin : List (BitVec 8)) (entries : FsPath → Option FsEntry),
        stdin.length = n →
        (∀ (fs : FsState) (tr : List Effect),
          fs.entries = entries → ctTrace? tr = some ct → memAccessBytes tr = 4 * n →
          onExit { exitCode := 0#64, signal := none, stdout := stdin.map asciiUpperByte, stderr := [], fs := fs } tr) →
        (codeAt ctTextVaddr ctTextBytes ∗ ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
          memBoundCap (4 * n) ∗ memCredits (4 * n) ∗ regsOwn (initMachineRegs sp0) ∗
          ptsToUninit (sp0 - 64#64) 64 ∗ stdinStream stdin ∗ stdoutStream [] ∗ stderrStream [] ∗
          fsEntries .full entries) ⊢
          ExecAtEff onExit 0x1001120#64 := by
  let buf := sp0 - 64#64
  let fcLen := min 64 n
  obtain ⟨ctPro, hpro⟩ := ct_prologue_ok sp0 n
  obtain ⟨ctEpi, hepi⟩ := ct_exit_epilogue_ok
  by_cases hn : n = 0
  · subst hn
    refine ⟨ctPro ++ ctEpi, fun {onExit} stdin entries hlen hexit => ?_⟩
    have hnil : stdin = [] := List.eq_nil_of_length_eq_zero hlen
    have h1 := hpro (onExit := onExit) stdin hlen
    simp only [↓reduceIte, Nat.min_zero] at h1
    refine ReachesEffAt.to_exec
      (ReachesEffAt.conseq (by sep_perm)
        (ReachesEffAt.frame (memBoundCap 0 ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries) h1)
        (by sep_perm : _ ⊢
          (∃ₛ rb, ⌜rb.sp = buf ∧ rb.x9 = BitVec.ofNat 64 0 ∧ rb.x10 = buf⌝ ∗ regsOwn rb) ∗
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ctPro ∗ memBoundCap 0 ∗ memSpent 0 ∗
            ptsTo buf .full (stdin.take 64) ∗ ptsToUninit (buf + BitVec.ofNat 64 0) (64 - 0) ∗
            stdinStream (stdin.drop 64) ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries))) ?_
    refine exec_unpack_regs fun rb ⟨_, hx9, _⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ctCode ∗ ctTraceOwn ctPro ∗ memBoundCap 0 ∗ memSpent 0 ∗ regsOwn rb ∗
        stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries) ∗
      (syscallTraceIgnored ∗ ptsTo buf .full (stdin.take 64) ∗
        ptsToUninit (buf + BitVec.ofNat 64 0) (64 - 0) ∗ stdinStream (stdin.drop 64))) ?_
    exact ExecAtEff.frame_drop _
      (hepi (onExit := onExit) rb ctPro 0 [] [] entries hx9 fun fs tr hfs hct hmem => by
        simpa [hnil] using hexit fs tr hfs hct hmem)
  · let remLen := n - 64
    have hmem_eq : 4 * n = fcLen + (3 * fcLen + 4 * remLen) := by omega
    obtain ⟨ctLoop, hloop⟩ := ct_chunk_loop_ok buf remLen fcLen (by omega) (Nat.min_le_left ..)
    refine ⟨(ctPro ++ ctLoop) ++ ctEpi, fun {onExit} stdin entries hlen hexit => ?_⟩
    have h1 := hpro (onExit := onExit) stdin hlen
    simp only [hn, ↓reduceIte] at h1
    refine ReachesEffAt.to_exec
      (ReachesEffAt.conseq (by rw [hmem_eq, memCredits_add]; sep_perm)
        (ReachesEffAt.frame (memBoundCap (4 * n) ∗ memCredits (3 * fcLen + 4 * remLen) ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries) h1)
        (by sep_perm : _ ⊢
          (∃ₛ rb1, ⌜rb1.sp = buf ∧ rb1.x9 = BitVec.ofNat 64 fcLen ∧ rb1.x10 = buf⌝ ∗ regsOwn rb1) ∗
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn ctPro ∗ memBoundCap (4 * n) ∗
            memSpent fcLen ∗ memCredits (3 * fcLen + 4 * remLen) ∗
            ptsTo buf .full (stdin.take 64) ∗ ptsToUninit (buf + BitVec.ofNat 64 fcLen) (64 - fcLen) ∗
            stdinStream (stdin.drop 64) ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries))) ?_
    refine exec_unpack_regs fun rb1 ⟨hsp1, hx91, hx101⟩ => ?_
    have h2 := ReachesEffAt.frame
      (memBoundCap (4 * n) ∗ memSpent fcLen ∗ stderrStream [] ∗ fsEntries .full entries)
      (hloop (onExit := onExit) (stdin.take 64) (stdin.drop 64) [] rb1 ctPro
        (by simp [fcLen, hlen]) (by simp [remLen, hlen]) hsp1 hx91 hx101)
    refine ReachesEffAt.to_exec
      (ReachesEffAt.conseq (by sep_perm) h2
        (by sep_perm : _ ⊢
          (∃ₛ rb2, ⌜rb2.x9 = 0#64⌝ ∗ regsOwn rb2) ∗
          (ctCode ∗ syscallTraceIgnored ∗ ctTraceOwn (ctPro ++ ctLoop) ∗ memBoundCap (4 * n) ∗
            memSpent fcLen ∗ memSpent (3 * fcLen + 4 * remLen) ∗
            stdoutStream ([] ++ (stdin.take 64 ++ stdin.drop 64).map asciiUpperByte) ∗
            stderrStream [] ∗ fsEntries .full entries))) ?_
    refine exec_unpack_regs fun rb2 hx92 => ?_
    rw [show ([] ++ (stdin.take 64 ++ stdin.drop 64).map asciiUpperByte) = stdin.map asciiUpperByte by
      rw [List.nil_append, List.take_append_drop]]
    refine Entails.trans (by rw [hmem_eq, memSpent_add fcLen]; sep_perm : _ ⊢
      (ctCode ∗ ctTraceOwn (ctPro ++ ctLoop) ∗ memBoundCap (4 * n) ∗ memSpent (4 * n) ∗
        regsOwn rb2 ∗ stdoutStream (stdin.map asciiUpperByte) ∗ stderrStream [] ∗
        fsEntries .full entries) ∗ syscallTraceIgnored) ?_
    exact ExecAtEff.frame_drop _
      (hepi (onExit := onExit) rb2 (ctPro ++ ctLoop) (4 * n) (stdin.map asciiUpperByte) [] entries hx92 hexit)

/-- **Unified whole-binary `ProcessRunsTo` theorem for `ct_upper.elf`**: for any public initial
    stack pointer `sp0` and `stdin` length `n`, there exists a single projected constant-time trace
    `ct` (independent of secret `stdin` bytes!) such that every valid run with `s0.sp = sp0` and
    `inputs.stdin.length = n` terminates cleanly with `stdout = stdin.map asciiUpperByte`,
    `ctTrace? tr = some ct`, and `memAccessBytes tr = 4 * n`. -/
private theorem ctUpper_processRunsTo_ct_mem {img : ElfImage}
    (hparse : ElfImage.parse ctUpperBytes = .ok img) (hentry : img.entry = ctTextVaddr)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN) (sp0 : BitVec 64) (n : Nat) :
    ∃ ct : List Effect,
      ∀ (inputs : ProcessInputs) (s0 : State),
        inputs.Valid → img.loadState inputs = .ok s0 → s0.sp = sp0 → inputs.stdin.length = n →
        ProcessRunsTo Program.pureMem s0
          (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧
            out.stdout = inputs.stdin.map asciiUpperByte ∧ out.stderr = [] ∧
            out.fs.entries = (initFsState inputs).entries)
          (fun _ => False)
          (fun _ tr => ctTrace? tr = some ct ∧ memAccessBytes tr = 4 * n) := by
  obtain ⟨ct, hexec⟩ := ctUpper_exec_ct_mem sp0 n
  refine ⟨ct, fun inputs s0 hvalid hload hsp hlen => ?_⟩
  have htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
    have hb := execve_nat_bounds hvalid
    have : TASK_SIZE ≤ USER_VA_LIMIT := by decide
    omega
  refine elf_adequacy_ct_memBound (4 * n) htop hload ?_
  rw [hentry]
  refine ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_left _ (elf_world_init_stack64 hparse hvalid hbrk hload rfl rfl ctUpper_phdr_rx (by decide)))
      (bupd_frame_r _ _)) ?_
  rw [hsp]
  exact Entails.trans (by sep_perm)
    (hexec inputs.stdin (initFsState inputs).entries hlen fun fs tr hfs hct hmem =>
      ⟨⟨rfl, rfl, rfl, rfl, hfs⟩, hct, hmem⟩)

/-! ## 7. Demo 1 (`CtUpperConstantTimeStmt`) & Demo 3 (`CtUpperLinearBoundsStmt`) -/

/-- **Demo 1 (Constant-Time)**: `ct_upper.elf` satisfies whole-binary `ElfConstantTime` across
    all valid inputs of arbitrary `stdin` length, proved as a direct corollary of
    `ctUpper_processRunsTo_ct_mem` via `elfConstantTime_of_exists_ctTrace` and `loadState_public_eq`. -/
theorem ctUpper_constantTime : CtUpperConstantTimeStmt := by
  obtain ⟨img, hparse, hwf, hentry, hbrk⟩ := ctUpper_parse_props
  refine elfConstantTime_of_exists_ctTrace hparse (fun i hv => loadState_ok_of_valid hwf hbrk hv) ?_
  intro p
  by_cases hex : ∃ i0 s00, i0.Valid ∧ publicStdinLenView i0 = p ∧ img.loadState i0 = .ok s00
  · obtain ⟨i0, s00, _, hp0, hload0⟩ := hex
    obtain ⟨ct, hct⟩ := ctUpper_processRunsTo_ct_mem hparse hentry hbrk s00.sp p.2.2.2.2.2.2
    refine ⟨ct, fun inputs s0 hv hp hload => ?_⟩
    have hpub : publicStdinLenView inputs = publicStdinLenView i0 := hp.trans hp0.symm
    have hsp := (loadState_public_eq
      (congrArg (fun t => t.1) hpub) (congrArg (fun t => t.2.1) hpub)
      (congrArg (fun t => t.2.2.1) hpub) (congrArg (fun t => t.2.2.2.2.2.1) hpub)
      hload hload0).1
    have hlen : inputs.stdin.length = p.2.2.2.2.2.2 := congrArg (fun t => t.2.2.2.2.2.2) hp
    exact processRunsTo_mono (hct inputs s0 hv hload hsp hlen)
      (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ h => h.1)
  · exact ⟨[], fun inputs s0 hv hp hload => False.elim (hex ⟨inputs, s0, hv, hp, hload⟩)⟩

/-- **Demo 3 (Exact Linear Memory-Access Volume Bound)**: `ct_upper.elf` satisfies core
    `ElfRunsTo` with functional correctness and exact linear `memAccessBytes` bound (`4 * n`),
    derived as a direct corollary of `ctUpper_processRunsTo_ct_mem`. -/
theorem ctUpper_linearBounds : CtUpperLinearBoundsStmt := by
  obtain ⟨img, hparse, hwf, hentry, hbrk⟩ := ctUpper_parse_props
  refine ⟨img, hparse, fun inputs hv => ?_⟩
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid hwf hbrk hv
  obtain ⟨_, hrun⟩ := ctUpper_processRunsTo_ct_mem hparse hentry hbrk s0.sp inputs.stdin.length
  exact ⟨s0, hload, processRunsTo_mono (hrun inputs s0 hv hload rfl rfl)
    (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h.2)⟩

end ProofLib.Testing.Effects

end
