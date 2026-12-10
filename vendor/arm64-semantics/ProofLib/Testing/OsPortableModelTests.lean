/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Logic.Generic
import ProofLib.Core.World

/-!
# OS-Portable `AtomSep` Model & Reactive Safety Tests (`ProofLib.Testing.OsPortableModelTests`)

- **Layer / Role**: Untrusted unit & integration test suite (`ProofLib:Testing`).
- **Purpose**: Exercises:
  1. Definitional compatibility of `MachineFrag = MachineFragFor LinuxUR` (`CpuFrag` + `LinuxUR`).
  2. A concrete non-Linux bare-metal `WorldModel` + relational non-deterministic `MachineSemantics`
     (`mmioWorld` / `mmioMachine`, `OsUR := DiscreteUCMRA.excl Nat`, `Event := Nat`) with zero
     Linux state and pure architectural `Mem Unit`.
  3. Direct composition of a terminating AArch64 callee (`add x0, x0, #1; ret`, proved via
     `AbiCallOkFor`) inside a non-terminating reactive MMIO server loop (`bl +0x100; svc #0;
     b -0x8`, proved via `SafeForever.coind_loop` + `AbiCallOkFor.step_bl_horizon` +
     `SafeForHorizon.step_code_os_event_succ` + `SafeForHorizon.step_pure_succ`).
  4. End-to-end reachability adequacy (`SafeForever.adequate_reachable_cpu_os`) and Linux bridge
     typechecks (`linuxMachineModel_safeRunUntil_to_processRunsTo`,
     `linuxMachineModel_safeForever_to_processPartialRunsTo`).
-/

set_option autoImplicit false

namespace AtomSep.Testing.OsPortable

open Arm64 Arm64.Process AtomSep

/-! ## 1. `CpuFrag` + `LinuxUR` = `MachineFrag` Compatibility Checks -/

example : MachineFrag = MachineFragFor LinuxUR := rfl

example : (MachineFragFor.ofCpuOs {} (Iris.UCMRA.unit : LinuxUR) : MachineFrag) = {} := rfl

example (a b : CpuFrag) : (a • b).regs = a.regs • b.regs := rfl

example (a b : LinuxUR) : (a • b).physBudget = a.physBudget • b.physBudget := rfl

/-! ## 2. Concrete Non-Linux Bare-Metal Reactive MMIO Server -/

/-- Bare-metal AArch64 machine state with pure architectural `CpuView Unit` and an MMIO transmit
    counter (`txCount`), carrying zero Linux resources (no brk, no fds, no VMA slots, no signals). -/
structure MmioState where
  cpu     : CpuView
  txCount : Nat

/-- Exclusive ownership of `txCount` via `DiscreteUCMRA.excl Nat`. -/
def mmioWorld : WorldModel where
  State := MmioState
  OsUR := DiscreteUCMRA.excl Nat
  cpuOf s := s.cpu
  stateInv _ := True
  osRel s o :=
    match o with
    | none => True
    | some (some n) => s.txCount = n
    | some none => False
  osRel_mono s x y h := by
    cases x with
    | none => trivial
    | some vx =>
      cases y with
      | none => exact h
      | some _ => exact False.elim h
  osRel_valid s x h := by
    cases x with
    | none => intro heq; cases heq
    | some vx =>
      cases vx with
      | some _ => intro heq; cases heq
      | none => exact False.elim h
  osRel_unit _ := trivial
  stateInv_inhabited := ⟨⟨⟨0#64, default, 0#64, Mem.empty, []⟩, 0⟩, trivial⟩

/-- Instruction encodings for the 5-instruction bare-metal server:
    - `0x1000`: `bl +0x100` (`0x94000040`)
    - `0x1004`: `svc #0`    (`0xd4000001`, MMIO doorbell emitting a positive `Nat` event)
    - `0x1008`: `b -0x8`    (`0x17fffffe`, jump back to `0x1000`)
    - `0x1100`: `add x0, x0, #1` (`0x91000400`)
    - `0x1104`: `ret`       (`0xd65f03c0`) -/
def wBlHelper : BitVec 32 := 0x94000040#32
def wMmioDoorbell : BitVec 32 := 0xd4000001#32
def wLoopBack : BitVec 32 := 0x17fffffe#32
def wAddX0One : BitVec 32 := 0x91000400#32
def wRet : BitVec 32 := 0xd65f03c0#32

private theorem dec_wBlHelper : Arm64.decode wBlHelper = some (.bl 0x100#64) := by decide
private theorem dec_wMmioDoorbell : Arm64.decode wMmioDoorbell = some (.system false 0#16) := by decide
private theorem dec_wLoopBack :
    Arm64.decode wLoopBack = some (.b (0xfffffffffffffff8#64)) := by decide
private theorem dec_wAddX0One :
    Arm64.decode wAddX0One = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by decide
private theorem dec_wRet : Arm64.decode wRet = some (.ret (.gpr 30#5)) := by decide

/-- Relational non-deterministic bare-metal transition system:
    - Pure architectural AArch64 instructions execute silently via `evalPureInstr?`.
    - `MRS/MSR TPIDR_EL0` execute silently.
    - `SVC #0` acts as a non-deterministic MMIO doorbell emitting ANY `ev = x0.toNat + 1 + delta`
      (`ev > 0`), incrementing `txCount`, and advancing `pc` by 4 while preserving `mem` and
      `tpidrEl0`. -/
inductive MmioStep : MmioState → Option Nat → MmioState → Prop where
  | pure {s : MmioState} {word : BitVec 32} {inst : Instr} {nextPc : BitVec 64} {rb' : MachineRegs}
      (halign : s.cpu.pc.toNat % 4 = 0)
      (hcan : s.cpu.mem.canExec s.cpu.pc 4 = true)
      (hread : s.cpu.mem.read32 s.cpu.pc = word)
      (hdec : Arm64.decode word = some inst)
      (heval : evalPureInstr? s.cpu.pc inst s.cpu.regs = some (nextPc, rb')) :
      MmioStep s none { s with cpu := { s.cpu with pc := nextPc, regs := rb' } }
  | mrsTpidr {s : MmioState} {word : BitVec 32} {rt : Reg}
      (halign : s.cpu.pc.toNat % 4 = 0)
      (hcan : s.cpu.mem.canExec s.cpu.pc 4 = true)
      (hread : s.cpu.mem.read32 s.cpu.pc = word)
      (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
      MmioStep s none
        { s with cpu := { s.cpu with
            pc := s.cpu.pc + 4#64
            regs := s.cpu.regs.writeReg64 rt s.cpu.tpidrEl0 } }
  | msrTpidr {s : MmioState} {word : BitVec 32} {rt : Reg}
      (halign : s.cpu.pc.toNat % 4 = 0)
      (hcan : s.cpu.mem.canExec s.cpu.pc 4 = true)
      (hread : s.cpu.mem.read32 s.cpu.pc = word)
      (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
      MmioStep s none
        { s with cpu := { s.cpu with
            pc := s.cpu.pc + 4#64
            tpidrEl0 := s.cpu.regs.readReg64 rt } }
  | mmioDoorbell {s : MmioState} {word : BitVec 32} (delta : Nat)
      (halign : s.cpu.pc.toNat % 4 = 0)
      (hcan : s.cpu.mem.canExec s.cpu.pc 4 = true)
      (hread : s.cpu.mem.read32 s.cpu.pc = word)
      (hdec : Arm64.decode word = some (.system false 0#16)) :
      MmioStep s (some (s.cpu.regs.x0.toNat + 1 + delta))
        { cpu := { s.cpu with pc := s.cpu.pc + 4#64 }
          txCount := s.txCount + 1 }

instance mmioMachineSem : MachineSemantics mmioWorld Nat Unit where
  step := MmioStep
  isRunning _ := True
  isTerminated _ _ := False
  step_running _ _ _ _ := trivial
  running_not_terminated _ _ _ h := h
  step_pure s word inst nextPc rb' _ _ halign hcan hread hdec heval := by
    dsimp only [mmioWorld] at halign hcan hread heval ⊢
    refine ⟨⟨_, .pure halign hcan hread hdec heval⟩, fun ev s' hst => ?_⟩
    cases hst with
    | pure _ _ hread' hdec' heval' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      rw [heval] at heval'; injection heval' with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨rfl, trivial, trivial, rfl, fun _ h => h⟩
    | mrsTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      unfold evalPureInstr? at heval; cases heval
    | msrTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      unfold evalPureInstr? at heval; cases heval
    | mmioDoorbell _ _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      unfold evalPureInstr? at heval; cases heval
  step_mrs_tpidr s word rt _ _ halign hcan hread hdec := by
    dsimp only [mmioWorld] at halign hcan hread ⊢
    refine ⟨⟨_, .mrsTpidr halign hcan hread hdec⟩, fun ev s' hst => ?_⟩
    cases hst with
    | pure _ _ hread' hdec' heval' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      unfold evalPureInstr? at heval'; cases heval'
    | mrsTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; injection hi with _ _ hrt; subst hrt
      exact ⟨rfl, trivial, trivial, rfl, fun _ h => h⟩
    | msrTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; cases hdec'
    | mmioDoorbell _ _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; cases hdec'
  step_msr_tpidr s word rt _ _ halign hcan hread hdec := by
    dsimp only [mmioWorld] at halign hcan hread ⊢
    refine ⟨⟨_, .msrTpidr halign hcan hread hdec⟩, fun ev s' hst => ?_⟩
    cases hst with
    | pure _ _ hread' hdec' heval' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; subst hi
      unfold evalPureInstr? at heval'; cases heval'
    | mrsTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; cases hdec'
    | msrTpidr _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; injection hdec' with hi; injection hi with _ _ hrt; subst hrt
      exact ⟨rfl, trivial, trivial, rfl, fun _ h => h⟩
    | mmioDoorbell _ _ _ hread' hdec' =>
      rw [hread] at hread'; subst hread'
      rw [hdec] at hdec'; cases hdec'

abbrev mmioMachine : MachineModel where
  world := mmioWorld
  Event := Nat
  Outcome := Unit
  sem := mmioMachineSem

/-- Trace-prefix safety property: every emitted MMIO event is strictly positive. -/
def mmioPrefixOk (tr : List Nat) : Prop :=
  ∀ v ∈ tr, v > 0

/-! ## 3. Terminating Callee (`AbiCallOkFor`) Composed Inside Reactive Server (`SafeForever`) -/

def helperCode : SepPropFor mmioWorld :=
  sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
             (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))

instance : SepPersistentFor helperCode := by
  unfold helperCode; infer_instance

def helperSpec : AbiSpecFor mmioWorld where
  stackNeed := 0
  pre := fun _ => empFor mmioWorld
  post := fun rb rb' => pureFor mmioWorld (rb'.x0 = rb.x0 + 1#64)

private local instance : Std.Associative (α := SepPropFor mmioWorld) sepConjFor :=
  ⟨fun a b c => sepConjFor_assoc a b c⟩

private local instance : Std.Commutative (α := SepPropFor mmioWorld) sepConjFor :=
  ⟨fun a b => sepConjFor_comm a b⟩

/-- Proof that the terminating AArch64 helper (`add x0, x0, #1; ret` at `0x1100`) satisfies
    `AbiCallOkFor` over `mmioMachine`. -/
theorem helper_abiCallOk :
    AbiCallOkFor mmioMachine mmioPrefixOk (fun _ => False) 0x1100#64 helperCode helperSpec := by
  unfold AbiCallOkFor
  intro rb stackAvail _ _
  let rb1 : MachineRegs := { rb with x0 := rb.x0 + 1#64 }
  have heval1 : evalPureInstr? 0x1100#64 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) rb =
      some (0x1104#64, rb1) := by
    unfold evalPureInstr?
    dsimp only [MachineRegs.writeReg64, MachineRegs.readReg64, rb1]
    rfl
  have heval2 : evalPureInstr? 0x1104#64 (.ret (.gpr 30#5)) rb1 = some (rb.x30, rb1) := by
    unfold evalPureInstr?
    dsimp only [MachineRegs.readReg64, rb1]
    rfl
  have h1 :
      EntailsFor
        (sepConjFor helperCode
          (sepConjFor (regsOwnFor mmioWorld rb)
            (sepConjFor (StackBelowFor mmioWorld rb.sp stackAvail) (helperSpec.pre rb))))
        (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
          (sepConjFor (regsOwnFor mmioWorld rb)
            (sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
              (StackBelowFor mmioWorld rb.sp stackAvail)))) := by
    apply EntailsFor.of_eq
    unfold helperCode helperSpec
    rw [sepConj_empFor]; ac_rfl
  refine ReachesFor.conseq h1 (fun _ => EntailsFor.rfl) ?_
  refine ReachesFor.step_pure (by decide) dec_wAddX0One heval1 ?_
  have h2 :
      EntailsFor
        (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
          (sepConjFor (regsOwnFor mmioWorld rb1)
            (sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
              (StackBelowFor mmioWorld rb.sp stackAvail))))
        (sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
          (sepConjFor (regsOwnFor mmioWorld rb1)
            (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
              (StackBelowFor mmioWorld rb.sp stackAvail)))) :=
    EntailsFor.of_eq (by ac_rfl)
  refine ReachesFor.conseq h2 (fun _ => EntailsFor.rfl) ?_
  refine ReachesFor.step_pure (by decide) dec_wRet heval2 ?_
  refine ReachesFor.refl ?_
  have hcs : CalleeSavedPreserved rb rb1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdrop :
      EntailsFor
        (sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
          (sepConjFor (regsOwnFor mmioWorld rb1)
            (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
              (StackBelowFor mmioWorld rb.sp stackAvail))))
        (sepConjFor (regsOwnFor mmioWorld rb1)
          (StackBelowFor mmioWorld rb.sp stackAvail)) := by
    have hrearr :
        sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
          (sepConjFor (regsOwnFor mmioWorld rb1)
            (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
              (StackBelowFor mmioWorld rb.sp stackAvail))) =
        sepConjFor
          (sepConjFor (regsOwnFor mmioWorld rb1) (StackBelowFor mmioWorld rb.sp stackAvail))
          (sepConjFor (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet))
            (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))) := by ac_rfl
    rw [hrearr]
    exact sepConjFor_elim_left _ _
  have hpack_post :
      EntailsFor
        (sepConjFor (regsOwnFor mmioWorld rb1) (StackBelowFor mmioWorld rb.sp stackAvail))
        (sepConjFor (pureFor mmioWorld (rb.x30 = rb.x30))
          (sepExistsFor fun rb' =>
            sepConjFor (pureFor mmioWorld (CalleeSavedPreserved rb rb'))
              (sepConjFor (regsOwnFor mmioWorld rb')
                (sepConjFor (StackBelowFor mmioWorld rb.sp stackAvail) (helperSpec.post rb rb'))))) := by
    refine pureFor_sepConj_intro_left rfl ?_
    refine EntailsFor.trans ?_
      (sepExistsFor_intro (fun rb' =>
        sepConjFor (pureFor mmioWorld (CalleeSavedPreserved rb rb'))
          (sepConjFor (regsOwnFor mmioWorld rb')
            (sepConjFor (StackBelowFor mmioWorld rb.sp stackAvail) (helperSpec.post rb rb')))) rb1)
    refine pureFor_sepConj_intro_left hcs ?_
    refine sepConjFor_mono EntailsFor.rfl ?_
    have hswap :
        sepConjFor (StackBelowFor mmioWorld rb.sp stackAvail) (helperSpec.post rb rb1) =
        sepConjFor (pureFor mmioWorld (rb1.x0 = rb.x0 + 1#64))
          (StackBelowFor mmioWorld rb.sp stackAvail) := by
      unfold helperSpec; dsimp only; exact sepConjFor_comm _ _
    rw [hswap]
    exact pureFor_sepConj_intro_left rfl EntailsFor.rfl
  exact hdrop.trans hpack_post

/-- Code of the non-terminating reactive MMIO server (`0x1000..0x100c`) plus helper (`0x1100..0x1108`). -/
def serverCode : SepPropFor mmioWorld :=
  sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
    (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
      (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack)) helperCode))

/-- Reactive server loop invariant at entry `0x1000` with transmit counter `n`. -/
def serverInv (n : Nat) (pc : BitVec 64) : SepPropFor mmioWorld :=
  sepConjFor (pureFor mmioWorld (pc = 0x1000#64))
    (sepExistsFor fun rb : MachineRegs =>
      sepConjFor (pureFor mmioWorld (rb.sp.toNat % 16 = 0))
        (sepConjFor serverCode
          (sepConjFor (regsOwnFor mmioWorld rb)
            (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
              (osOwnFor mmioWorld (some (some n)))))))

/-- **End-to-end reactive safety (`SafeForever`)** of the non-terminating bare-metal MMIO server
    composing the terminating `AbiCallOkFor` callee (`helper_abiCallOk`) with the non-deterministic
    MMIO doorbell (`svc #0`) and back-edge (`b -0x8`). -/
theorem server_safeForever :
    ∀ (n : Nat) (pc : BitVec 64),
      SafeForever mmioMachine mmioPrefixOk (fun _ => False) pc (serverInv n pc) := by
  refine SafeForever.coind_loop (M := mmioMachine) serverInv fun k n pc ih => ?_
  unfold serverInv
  refine SafeForHorizon.pure_pre fun hpc => ?_
  subst hpc
  refine SafeForHorizon.exists_pre fun rb => ?_
  refine SafeForHorizon.pure_pre fun hsp => ?_
  -- Step 1 (`0x1000`: `bl +0x100` calling `helper_abiCallOk`): consumes 1 horizon (`k + 1 → k`).
  let R1 : SepPropFor mmioWorld :=
    sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
      (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
        (osOwnFor mmioWorld (some (some n))))
  have hpre1 :
      EntailsFor
        (sepConjFor serverCode
          (sepConjFor (regsOwnFor mmioWorld rb)
            (sepConjFor (StackBelowFor mmioWorld rb.sp 0) (osOwnFor mmioWorld (some (some n))))))
        (sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
          (sepConjFor helperCode
            (sepConjFor (regsOwnFor mmioWorld rb)
              (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
                (sepConjFor (helperSpec.pre { rb with x30 := 0x1000#64 + 4#64 }) R1))))) := by
    apply EntailsFor.of_eq
    unfold serverCode helperSpec R1
    rw [empFor_sepConj]; ac_rfl
  refine SafeForHorizon.conseq hpre1 ?_
  refine AbiCallOkFor.step_bl_horizon (by decide) dec_wBlHelper (by decide)
    (Nat.le_refl 0) hsp helper_abiCallOk fun rb1 hcs1 => ?_
  -- Step 2 (`0x1004`: `svc #0` non-deterministic MMIO doorbell emitting `ev > 0`, `txCount := n + 1`):
  cases k with
  | zero => exact SafeForHorizon.zero
  | succ k1 =>
    let R2 : SepPropFor mmioWorld :=
      sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
        (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
          (sepConjFor helperCode (StackBelowFor mmioWorld rb.sp 0)))
    have hpre2 :
        EntailsFor
          (sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
            (sepConjFor helperCode
              (sepConjFor (regsOwnFor mmioWorld rb1)
                (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
                  (sepConjFor (helperSpec.post { rb with x30 := 0x1000#64 + 4#64 } rb1) R1)))))
          (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
            (sepConjFor (regsOwnFor mmioWorld rb1)
              (sepConjFor (osOwnFor mmioWorld (some (some n))) R2))) := by
      have hrearr :
          sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
            (sepConjFor helperCode
              (sepConjFor (regsOwnFor mmioWorld rb1)
                (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
                  (sepConjFor (helperSpec.post { rb with x30 := 0x1000#64 + 4#64 } rb1) R1)))) =
          sepConjFor
            (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
              (sepConjFor (regsOwnFor mmioWorld rb1)
                (sepConjFor (osOwnFor mmioWorld (some (some n))) R2)))
            (helperSpec.post { rb with x30 := 0x1000#64 + 4#64 } rb1) := by
        unfold R1 R2; ac_rfl
      rw [hrearr]
      exact sepConjFor_elim_left _ _
    refine SafeForHorizon.conseq hpre2 ?_
    refine SafeForHorizon.step_code_os_event_succ
      (Q := fun pc' rb' os' => pc' = 0x1008#64 ∧ rb' = rb1 ∧ os' = some (some (n + 1))) ?_ ?_
    · intro tr s _ _ hpc hcan hread hrb hos hpref
      dsimp only [mmioMachine, mmioWorld] at hpc hcan hread hrb hos ⊢
      have halign4 : s.cpu.pc.toNat % 4 = 0 := by rw [hpc]; decide
      have hcan4 : s.cpu.mem.canExec s.cpu.pc 4 = true := by rw [hpc]; exact hcan
      have hread4 : s.cpu.mem.read32 s.cpu.pc = wMmioDoorbell := by rw [hpc]; exact hread
      refine ⟨⟨_, _, .mmioDoorbell 0 halign4 hcan4 hread4 dec_wMmioDoorbell⟩, fun ev s' hst => ?_⟩
      cases hst with
      | pure _ _ hread' hdec' heval' =>
        rw [hread4] at hread'; subst hread'
        rw [dec_wMmioDoorbell] at hdec'; injection hdec' with hi; subst hi
        unfold evalPureInstr? at heval'; cases heval'
      | mrsTpidr _ _ hread' hdec' =>
        rw [hread4] at hread'; subst hread'
        rw [dec_wMmioDoorbell] at hdec'; cases hdec'
      | msrTpidr _ _ hread' hdec' =>
        rw [hread4] at hread'; subst hread'
        rw [dec_wMmioDoorbell] at hdec'; cases hdec'
      | mmioDoorbell delta _ _ hread' hdec' =>
        have hpref' : mmioPrefixOk (tr ++ [s.cpu.regs.x0.toNat + 1 + delta]) := by
          intro v hv
          rcases List.mem_append.mp hv with hv_tr | hv_new
          · exact hpref v hv_tr
          · simp only [List.mem_singleton] at hv_new
            omega
        refine ⟨hpref', Or.inr ⟨trivial, trivial, rfl, rfl, rfl, some (some (n + 1)), ?_, ?_⟩⟩
        · refine ⟨?_, hrb, rfl⟩
          change s.cpu.pc + 4#64 = 0x1008#64
          rw [hpc]; decide
        · intro bos hbos
          cases bos with
          | none =>
            show s.txCount + 1 = n + 1
            have htx : s.txCount = n := hos
            omega
          | some _ => exact False.elim hbos
    · rintro pc' rb' os' ⟨rfl, hrb', rfl⟩
      rw [hrb']
      -- Step 3 (`0x1008`: `b -0x8` back to `0x1000`):
      cases k1 with
      | zero => exact SafeForHorizon.zero
      | succ k2 =>
        have heval_b : evalPureInstr? 0x1008#64 (.b 0xfffffffffffffff8#64) rb1 =
            some (0x1000#64, rb1) := by
          unfold evalPureInstr?
          rfl
        have hpre3 :
            EntailsFor
              (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
                (sepConjFor (regsOwnFor mmioWorld rb1)
                  (sepConjFor (osOwnFor mmioWorld (some (some (n + 1)))) R2)))
              (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
                (sepConjFor (regsOwnFor mmioWorld rb1)
                  (sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
                    (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
                      (sepConjFor helperCode
                        (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
                          (osOwnFor mmioWorld (some (some (n + 1)))))))))) := by
          apply EntailsFor.of_eq
          unfold R2; ac_rfl
        refine SafeForHorizon.conseq hpre3 ?_
        refine SafeForHorizon.step_pure_succ (by decide) dec_wLoopBack heval_b ?_
        have hsp1 : rb1.sp = rb.sp := hcs1.sp_eq
        have hsp1_mod : rb1.sp.toNat % 16 = 0 := by rw [hsp1]; exact hsp
        have hback :
            EntailsFor
              (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
                (sepConjFor (regsOwnFor mmioWorld rb1)
                  (sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
                    (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
                      (sepConjFor helperCode
                        (sepConjFor (StackBelowFor mmioWorld rb.sp 0)
                          (osOwnFor mmioWorld (some (some (n + 1))))))))))
              (serverInv (n + 1) 0x1000#64) := by
          unfold serverInv
          refine pureFor_sepConj_intro_left rfl ?_
          refine EntailsFor.trans ?_
            (sepExistsFor_intro (fun rb' : MachineRegs =>
              sepConjFor (pureFor mmioWorld (rb'.sp.toNat % 16 = 0))
                (sepConjFor serverCode
                  (sepConjFor (regsOwnFor mmioWorld rb')
                    (sepConjFor (StackBelowFor mmioWorld rb'.sp 0)
                      (osOwnFor mmioWorld (some (some (n + 1)))))))) rb1)
          refine pureFor_sepConj_intro_left hsp1_mod ?_
          apply EntailsFor.of_eq
          rw [hsp1]
          unfold serverCode; ac_rfl
        exact SafeForHorizon.conseq hback
          (SafeForHorizon.anti_mono (by omega : k2 ≤ k2 + 2) (ih (n + 1) 0x1000#64))

/-- Contiguous 264-byte image covering `[0x1000, 0x1108)` for end-to-end reachability adequacy. -/
def serverImage : List (BitVec 8) :=
  leBytes32 wBlHelper ++ leBytes32 wMmioDoorbell ++ leBytes32 wLoopBack ++
  List.replicate 0xf4 0#8 ++ leBytes32 wAddX0One ++ leBytes32 wRet

/-- End-to-end reachability adequacy: starting from any bare-metal `MmioState` with `serverImage`
    loaded at `0x1000`, `pc = 0x1000`, and 16-byte-aligned `sp`, EVERY reachable trace-state pair
    emits strictly positive MMIO events and never faults or gets stuck. -/
theorem server_adequate_reachable {s0 s' : MmioState} {tr' : List Nat}
    (hpc : s0.cpu.pc = 0x1000#64)
    (hsp : s0.cpu.regs.sp.toNat % 16 = 0)
    (hcode : ∀ (i : Nat) (hi : i < serverImage.length),
      s0.cpu.mem.perm (0x1000#64 + BitVec.ofNat 64 i) = some .rx ∧
      s0.cpu.mem.read8 (0x1000#64 + BitVec.ofNat 64 i) = serverImage[i]'hi)
    (hreach : Reachable mmioMachine [] s0 tr' s') :
    mmioPrefixOk tr' ∧ ∃ ev s'', MmioStep s' ev s'' := by
  have hcode_meta : ∀ (i : Nat) (hi : i < serverImage.length),
      (mmioMachine.world.cpuOf s0).mem.perm (0x1000#64 + BitVec.ofNat 64 i) = some .rx ∧
      (mmioMachine.world.cpuOf s0).mem.metaReadable (0x1000#64 + BitVec.ofNat 64 i) = true ∧
      (mmioMachine.world.cpuOf s0).mem.read8 (0x1000#64 + BitVec.ofNat 64 i) = serverImage[i]'hi := by
    intro i hi
    obtain ⟨hp, hr⟩ := hcode i hi
    refine ⟨hp, ?_, hr⟩
    dsimp only [mmioMachine, mmioWorld, Mem.metaReadable]
    cases s0.cpu.mem.cells (0x1000#64 + BitVec.ofNat 64 i) with
    | none => rfl
    | some p =>
      rcases p with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv' => rfl
  have hsplit_code :
      EntailsFor (codeAtFor mmioWorld 0x1000#64 serverImage) serverCode := by
    have h1 : codeAtFor mmioWorld 0x1000#64 serverImage =
        sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
          (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
            (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
              (sepConjFor (codeAtFor mmioWorld 0x100c#64 (List.replicate 0xf4 0#8))
                (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
                  (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet)))))) := by
      unfold serverImage
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [codeAtFor_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, leBytes32, List.length_cons, List.length_nil]; omega)]
      rw [show (0x1000#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 wBlHelper).length = 0x1004#64 by decide]
      rw [codeAtFor_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, leBytes32, List.length_cons, List.length_nil]; omega)]
      rw [show (0x1004#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 wMmioDoorbell).length = 0x1008#64 by decide]
      rw [codeAtFor_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, leBytes32, List.length_cons, List.length_nil]; omega)]
      rw [show (0x1008#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 wLoopBack).length = 0x100c#64 by decide]
      rw [codeAtFor_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, leBytes32, List.length_cons, List.length_nil]; omega)]
      rw [show (0x100c#64 : BitVec 64) + BitVec.ofNat 64 (List.replicate 0xf4 (0#8)).length = 0x1100#64 by simp only [List.length_replicate]; decide]
      rw [codeAtFor_append _ _ _ _ (by simp only [leBytes32, List.length_cons, List.length_nil]; omega)]
      rw [show (0x1100#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 wAddX0One).length = 0x1104#64 by decide]
    rw [h1]
    have hrearr :
        sepConjFor (codeAtFor mmioWorld 0x1000#64 (leBytes32 wBlHelper))
          (sepConjFor (codeAtFor mmioWorld 0x1004#64 (leBytes32 wMmioDoorbell))
            (sepConjFor (codeAtFor mmioWorld 0x1008#64 (leBytes32 wLoopBack))
              (sepConjFor (codeAtFor mmioWorld 0x100c#64 (List.replicate 0xf4 0#8))
                (sepConjFor (codeAtFor mmioWorld 0x1100#64 (leBytes32 wAddX0One))
                  (codeAtFor mmioWorld 0x1104#64 (leBytes32 wRet)))))) =
        sepConjFor serverCode (codeAtFor mmioWorld 0x100c#64 (List.replicate 0xf4 0#8)) := by
      unfold serverCode helperCode; ac_rfl
    rw [hrearr]
    exact sepConjFor_elim_left _ _
  have hpre :
      EntailsFor
        (sepConjFor (codeAtFor mmioWorld 0x1000#64 serverImage)
          (sepConjFor (regsOwnFor mmioWorld s0.cpu.regs)
            (osOwnFor mmioWorld (some (some s0.txCount)))))
        (serverInv s0.txCount 0x1000#64) := by
    unfold serverInv
    refine pureFor_sepConj_intro_left rfl ?_
    refine EntailsFor.trans ?_
      (sepExistsFor_intro (fun rb' : MachineRegs =>
        sepConjFor (pureFor mmioWorld (rb'.sp.toNat % 16 = 0))
          (sepConjFor serverCode
            (sepConjFor (regsOwnFor mmioWorld rb')
              (sepConjFor (StackBelowFor mmioWorld rb'.sp 0)
                (osOwnFor mmioWorld (some (some s0.txCount))))))) s0.cpu.regs)
    refine pureFor_sepConj_intro_left hsp ?_
    rw [stackBelowFor_zero, empFor_sepConj]
    exact sepConjFor_mono hsplit_code EntailsFor.rfl
  have had := SafeForever.adequate_reachable_cpu_os
    (M := mmioMachine) (prefixOk := mmioPrefixOk) (onExit := fun _ => False)
    (tr0 := []) (s0 := s0) (pc0 := 0x1000#64) (rb0 := s0.cpu.regs)
    (codeAddr := 0x1000#64) (codeBytes := serverImage)
    (os0 := some (some s0.txCount)) (P := serverInv s0.txCount 0x1000#64)
    trivial hpc (fun _ h => nomatch h) trivial rfl
    (by simp only [serverImage, List.length_append, List.length_replicate, leBytes32, List.length_cons, List.length_nil]; omega)
    hcode_meta rfl hpre
    (server_safeForever s0.txCount 0x1000#64) hreach
  rcases had with ⟨hpref', ⟨_, _, hfalse⟩ | ⟨_, hex⟩⟩
  · exact False.elim hfalse
  · exact ⟨hpref', hex⟩

/-! ## 4. Linux Bridge Typechecks -/

example {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRunUntil linuxMachineModel (fun _ => True) onExit (fun _ _ => False) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit :=
  linuxMachineModel_safeRunUntil_to_processRunsTo h

example {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeForeverState linuxMachineModel (fun _ => True) onExit [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit :=
  linuxMachineModel_safeForever_to_processPartialRunsTo h

end AtomSep.Testing.OsPortable
