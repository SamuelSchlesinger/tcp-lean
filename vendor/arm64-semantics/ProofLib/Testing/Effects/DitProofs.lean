/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
import ProofLib.Effects.Theory
public import ProofLib.Testing.Effects.Soundness

/-!
# Arm ARM `FEAT_DIT` Audit Regressions & `CRC32*` Constant-Time Proofs (`ProofLib.Testing.Effects.DitProofs`)

Untrusted verification tests and proofs for `Arm64.Trusted.Linux.Effects` grounded in the official
ARM A-Profile A64 XML specification (`ISA_A64_xml_A_profile-2026-06`, `<operationalnotes>` citing
`ARMARM_BEICCDDAB3` "About PSTATE.DIT"):

1. **Universal `CRC32*` / `CRC32C*` constant-time characterization** (`crc32.xml` `id="CRC32"`,
   `crc32c.xml` `id="CRC32C"` — both officially on Arm's `FEAT_DIT` list):
   - With `PSTATE.DIT = 1`: constant-time (`ctTraceEquiv`) for arbitrary secret operands across
     all 8 encodings (`CRC32{B,H,W,X}`, `CRC32C{B,H,W,X}`).
   - Without assuming `PSTATE.DIT = 1` (`∀ dit : Bool`): constant-time on public operands;
     secret operands fail `ctTraceEquiv` whenever `PSTATE.DIT = 0`.
2. **Encoded multi-step `StepsTrace` machine-code proofs** directly over `Arm64.Step Program.pureMem`:
   - Self-enabling program (`MSR DIT, #1; CRC32X W0, W0, X1; CRC32CX W0, W0, X2`) proved
     constant-time over arbitrary secret inputs **without assuming initial `PSTATE.DIT = 1`**
     (`∀ initDit : Bool`, covering Linux's default `initDit = false`).
   - Bare program (`CRC32X W0, W0, X1; CRC32CX W0, W0, X2`) contrasting execution with
     `PSTATE.DIT = 1` (secret inputs pass `ctTraceEquiv`) versus without `PSTATE.DIT = 1`
     (`dit = false`: differing secrets fail `ctTraceEquiv`, while public inputs pass for all
     `dit : Bool`).
3. **Arm ARM `FEAT_DIT` instruction-list & RMW `nonDit` regressions**:
   - `FMOV (general)` (`fmov_float_gen.xml`), vector `FMOV #imm8` (`fmov_advsimd.xml`), and vector
     `FABS`/`FNEG` (`fabs_advsimd.xml`, `fneg_advsimd.xml`) are NOT on Arm's `FEAT_DIT` list and
     fail closed as `.varTime` even under `PSTATE.DIT = 1`.
   - Non-DIT integer/SIMD/atomic/literal ops (`CAS`, `SWP`, `LDR (literal)`, `SQADD`, `SRHADD`,
     `SQRDMLSH`, scalar `SQDMLAL`, `URECPE`) still emit `.nonDit` and reject differing secrets even
     when `PSTATE.DIT = 1`, while accepting equal public operands; their DIT-covered peers
     (`LDADD`, `SHADD`, `XTN`, `SQDMULH`, `SQRDMLAH`, `UMOV`, `AESE`) accept differing secrets
     under `PSTATE.DIT = 1`.
   - Read-modify-write destination operands (`BFI`, `XTN2`, single-lane `LD1`) are recorded in
     `nonDitDataVals` when `PSTATE.DIT = 0`, while overwriting `UBFM`/`XTN` and pure-immediate
     `MOVI` do not spuriously leak dead destination registers.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process AtomSep.Effects

/-! ## 1. Universal `CRC32*` / `CRC32C*` Constant-Time Theorems (`crc32.xml`, `crc32c.xml`) -/

/-- Source register width of the data operand `rm` in `CRC32{C}{B,H,W,X}` (`W64` for `X`, `W32`
    for `B`/`H`/`W`). -/
@[expose] def crc32RmWidth : MemWidth → RegWidth
  | .X64 => .W64
  | _ => .W32

/-- All 8 `CRC32{B,H,W,X}` and `CRC32C{B,H,W,X}` encodings are officially on Arm's `FEAT_DIT` list
    (`crc32.xml` `id="CRC32"`, `crc32c.xml` `id="CRC32C"`, `ARMARM_BEICCDDAB3`). -/
theorem crc32_isDitCovered (crc32c : Bool) (sz : MemWidth) (rd rn rm : Reg) :
    isDitCovered (.crc32 crc32c sz rd rn rm) = true := rfl

/-- **With `PSTATE.DIT = 1`**: every `CRC32*` / `CRC32C*` instruction has data-independent timing
    (`instEffects = []`, hence `ctTraceEquiv`) across completely arbitrary secret states `s₁, s₂`. -/
theorem crc32_dit1_secret_ctTraceEquiv (crc32c : Bool) (sz : MemWidth) (rd rn rm : Reg)
    (s₁ s₂ s₁' s₂' : State) (hd₁ : s₁.dit = true) (hd₂ : s₂.dit = true) :
    let inst := Instr.crc32 crc32c sz rd rn rm
    ctTraceEquiv (instEffects s₁ s₁' inst) (instEffects s₂ s₂' inst) := by
  intro inst
  exact ⟨[],
    by simp [inst, instEffects, instEffectsBase, isDitCovered, hd₁, ctTrace?],
    by simp [inst, instEffects, instEffectsBase, isDitCovered, hd₂, ctTrace?]⟩

/-- **Without assuming `PSTATE.DIT = 1` (`∀ dit : Bool`) — public operands**: when both runs have
    the same `PSTATE.DIT` value and equal `(rn, rm)` operands at the instruction's operand widths,
    `CRC32*` / `CRC32C*` satisfies `ctTraceEquiv` without requiring `dit = true`. -/
theorem crc32_any_dit_public_ctTraceEquiv (crc32c : Bool) (sz : MemWidth) (rd rn rm : Reg)
    (dit : Bool) (s₁ s₂ s₁' s₂' : State) (hd₁ : s₁.dit = dit) (hd₂ : s₂.dit = dit)
    (hrn : s₁.readReg .W32 rn = s₂.readReg .W32 rn)
    (hrm : s₁.readReg (crc32RmWidth sz) rm = s₂.readReg (crc32RmWidth sz) rm) :
    let inst := Instr.crc32 crc32c sz rd rn rm
    ctTraceEquiv (instEffects s₁ s₁' inst) (instEffects s₂ s₂' inst) := by
  intro inst
  cases dit with
  | true => exact crc32_dit1_secret_ctTraceEquiv crc32c sz rd rn rm s₁ s₂ s₁' s₂' hd₁ hd₂
  | false =>
    refine ⟨[.nonDit [s₁.readReg .W32 rn, s₁.readReg (crc32RmWidth sz) rm]], ?_, ?_⟩
    · cases sz <;>
        simp [inst, crc32RmWidth, instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
          hd₁, ctTrace?_cons, ctTrace?_nil, ctEffect?]
    · cases sz <;>
        (simp only [crc32RmWidth] at hrm
         simp [inst, crc32RmWidth, instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
           hd₂, hrn, hrm, ctTrace?_cons, ctTrace?_nil, ctEffect?])

/-- **Without `PSTATE.DIT = 1` (`dit = false`) — differing secrets fail `ctTraceEquiv`**:
    under Linux's default `PSTATE.DIT = 0`, any two states whose `CRC32*` accumulator (`rn`) or
    data input (`rm`) differ at operand width fail `ctTraceEquiv` because `.nonDit` reveals them. -/
theorem crc32_dit0_secret_not_ctTraceEquiv (crc32c : Bool) (sz : MemWidth) (rd rn rm : Reg)
    (s₁ s₂ s₁' s₂' : State) (hd₁ : s₁.dit = false) (hd₂ : s₂.dit = false)
    (hdiff : s₁.readReg .W32 rn ≠ s₂.readReg .W32 rn ∨
             s₁.readReg (crc32RmWidth sz) rm ≠ s₂.readReg (crc32RmWidth sz) rm) :
    let inst := Instr.crc32 crc32c sz rd rn rm
    ¬ ctTraceEquiv (instEffects s₁ s₁' inst) (instEffects s₂ s₂' inst) := by
  intro inst
  rintro ⟨t, h1, h2⟩
  cases sz <;> (
    simp only [inst, crc32RmWidth, instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
      hd₁, hd₂, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      ctTrace?_cons, ctTrace?_nil, ctEffect?, Option.some.injEq] at h1 h2 hdiff
    have ht := h1.trans h2.symm
    have hcons := (List.cons.inj ht).1
    injection hcons with hxs
    cases hdiff with
    | inl h => exact h (List.cons.inj hxs).1
    | inr h => exact h (List.cons.inj (List.cons.inj hxs).2).1)

/-- Exact `PSTATE.DIT` characterization for `CRC32*` / `CRC32C*` when both runs share `dit : Bool`:
    `ctTraceEquiv` holds iff either `dit = true` (Arm `FEAT_DIT` suppresses data leakage) or both
    operands are equal (public). -/
theorem crc32_ctTraceEquiv_iff (crc32c : Bool) (sz : MemWidth) (rd rn rm : Reg)
    (dit : Bool) (s₁ s₂ s₁' s₂' : State) (hd₁ : s₁.dit = dit) (hd₂ : s₂.dit = dit) :
    let inst := Instr.crc32 crc32c sz rd rn rm
    ctTraceEquiv (instEffects s₁ s₁' inst) (instEffects s₂ s₂' inst) ↔
      (dit = true ∨
       (s₁.readReg .W32 rn = s₂.readReg .W32 rn ∧
        s₁.readReg (crc32RmWidth sz) rm = s₂.readReg (crc32RmWidth sz) rm)) := by
  intro inst
  constructor
  · intro hct
    cases dit with
    | true => exact Or.inl rfl
    | false =>
      right
      by_cases hrn : s₁.readReg .W32 rn = s₂.readReg .W32 rn
      · by_cases hrm : s₁.readReg (crc32RmWidth sz) rm = s₂.readReg (crc32RmWidth sz) rm
        · exact ⟨hrn, hrm⟩
        · exact absurd hct (crc32_dit0_secret_not_ctTraceEquiv crc32c sz rd rn rm
            s₁ s₂ s₁' s₂' hd₁ hd₂ (Or.inr hrm))
      · exact absurd hct (crc32_dit0_secret_not_ctTraceEquiv crc32c sz rd rn rm
          s₁ s₂ s₁' s₂' hd₁ hd₂ (Or.inl hrn))
  · rintro (rfl | ⟨hrn, hrm⟩)
    · exact crc32_dit1_secret_ctTraceEquiv crc32c sz rd rn rm s₁ s₂ s₁' s₂' hd₁ hd₂
    · exact crc32_any_dit_public_ctTraceEquiv crc32c sz rd rn rm dit s₁ s₂ s₁' s₂' hd₁ hd₂ hrn hrm

/-! ## 2. Encoded Multi-Step `StepsTrace` Programs: With `DIT = 1` vs Without Assuming It -/

@[expose] def demoCodeBase : BitVec 64 := 0x400000#64
@[expose] def wordMsrDit1 : BitVec 32 := 0xd503415f#32   -- MSR DIT, #1
@[expose] def wordCrc32x  : BitVec 32 := 0x9ac14c00#32   -- CRC32X W0, W0, X1
@[expose] def wordCrc32cx : BitVec 32 := 0x9ac25c00#32   -- CRC32CX W0, W0, X2

/-- Executable code memory mapping `words` consecutively starting at `demoCodeBase`. -/
@[expose] def mkCodeMem (words : List (BitVec 32)) : Memory :=
  let bs := words.flatMap leBytes32
  (Mem.empty.mapFresh demoCodeBase 4096 .rx).writeBytes demoCodeBase bs

/-- Initial state for the encoded `CRC32X`/`CRC32CX` trace demos. -/
@[expose] def mkDemoState (words : List (BitVec 32)) (initDit : Bool)
    (acc d1 d2 : BitVec 64) : State :=
  ({ mem := mkCodeMem words, pc := demoCodeBase, os := {} } : State)
    |>.setDit initDit
    |>.writeReg64 .x0 acc
    |>.writeReg64 .x1 d1
    |>.writeReg64 .x2 d2

/-- Self-enabling sequence: `MSR DIT, #1; CRC32X W0, W0, X1; CRC32CX W0, W0, X2`. -/
@[expose] def crc32xProgWithDit : List (BitVec 32) :=
  [wordMsrDit1, wordCrc32x, wordCrc32cx]

/-- Bare sequence without `MSR DIT, #1`: `CRC32X W0, W0, X1; CRC32CX W0, W0, X2`. -/
@[expose] def crc32xProgBare : List (BitVec 32) :=
  [wordCrc32x, wordCrc32cx]

private theorem fetch_withDit_0 :
    Program.pureMem.fetchMem (mkCodeMem crc32xProgWithDit) 0x400000#64 =
      some (.msrDitImm 1#4) := by decide +kernel

private theorem fetch_withDit_1 :
    Program.pureMem.fetchMem (mkCodeMem crc32xProgWithDit) 0x400004#64 =
      some (.crc32 false .X64 .x0 .x0 .x1) := by decide +kernel

private theorem fetch_withDit_2 :
    Program.pureMem.fetchMem (mkCodeMem crc32xProgWithDit) 0x400008#64 =
      some (.crc32 true .X64 .x0 .x0 .x2) := by decide +kernel

private theorem fetch_bare_0 :
    Program.pureMem.fetchMem (mkCodeMem crc32xProgBare) 0x400000#64 =
      some (.crc32 false .X64 .x0 .x0 .x1) := by decide +kernel

private theorem fetch_bare_1 :
    Program.pureMem.fetchMem (mkCodeMem crc32xProgBare) 0x400004#64 =
      some (.crc32 true .X64 .x0 .x0 .x2) := by decide +kernel

/-- Concrete 3-step trace for `MSR DIT, #1; CRC32X W0, W0, X1; CRC32CX W0, W0, X2` from arbitrary
    initial `initDit : Bool` (NOT assuming `initDit = true`) and arbitrary secrets `(acc, d1, d2)`:
    emits strictly `[.pc 0x400000, .pc 0x400004, .pc 0x400008]` and ends with `PSTATE.DIT = true`. -/
theorem crc32_prog_with_msr_dit_stepsTrace (initDit : Bool) (acc d1 d2 : BitVec 64) :
    ∃ sf,
      StepsTrace Program.pureMem (mkDemoState crc32xProgWithDit initDit acc d1 d2) sf
        [.pc 0x400000#64, .pc 0x400004#64, .pc 0x400008#64] ∧
      sf.pc = 0x40000c#64 ∧
      sf.dit = true ∧
      sf.readReg64 .x0 =
        (evalCrc32 true .X64 (evalCrc32 false .X64 (acc.truncate 32) d1) d2).zeroExtend 64 := by
  let s0 := mkDemoState crc32xProgWithDit initDit acc d1 d2
  let s1 := execInstPure (.msrDitImm 1#4) s0
  let s2 := execInstPure (.crc32 false .X64 .x0 .x0 .x1) s1
  let s3 := execInstPure (.crc32 true .X64 .x0 .x0 .x2) s2
  have hmem0 : s0.mem = mkCodeMem crc32xProgWithDit := rfl
  have hpc0 : s0.pc = 0x400000#64 := rfl
  have hrun0 : s0.status = .Running := rfl
  have hstep1 : Step Program.pureMem s0 s1 := by
    refine Step.exec hrun0 (by rw [hmem0, hpc0]; exact fetch_withDit_0) ?_
    intro h; cases h
  have hmem1 : s1.mem = mkCodeMem crc32xProgWithDit := rfl
  have hpc1 : s1.pc = 0x400004#64 := by
    simp [s1, execInstPure, CpuState.advancePC, CpuState.setDit, hpc0]
  have hdit1 : s1.dit = true := by
    simp [s1, execInstPure, CpuState.advancePC, CpuState.setDit]
  have hrun1 : s1.status = .Running := rfl
  have hstep2 : Step Program.pureMem s1 s2 := by
    refine Step.exec hrun1 (by rw [hmem1, hpc1]; exact fetch_withDit_1) ?_
    intro h; cases h
  have hmem2 : s2.mem = mkCodeMem crc32xProgWithDit := rfl
  have hpc2 : s2.pc = 0x400008#64 := by
    simp [s2, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hpc1]
  have hdit2 : s2.dit = true := by
    simp [s2, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hdit1]
  have hrun2 : s2.status = .Running := rfl
  have hstep3 : Step Program.pureMem s2 s3 := by
    refine Step.exec hrun2 (by rw [hmem2, hpc2]; exact fetch_withDit_2) ?_
    intro h; cases h
  have heff1 : stepEffects Program.pureMem s0 s1 = [.pc 0x400000#64] := by
    simp [stepEffects, hmem0, hpc0, fetch_withDit_0, instEffects, instEffectsBase,
      isDitCovered, nonDitDataVals]
  have heff2 : stepEffects Program.pureMem s1 s2 = [.pc 0x400004#64] := by
    simp [stepEffects, hmem1, hpc1, fetch_withDit_1, instEffects, instEffectsBase,
      isDitCovered, hdit1]
  have heff3 : stepEffects Program.pureMem s2 s3 = [.pc 0x400008#64] := by
    simp [stepEffects, hmem2, hpc2, fetch_withDit_2, instEffects, instEffectsBase,
      isDitCovered, hdit2]
  have htrace : StepsTrace Program.pureMem s0 s3
      [.pc 0x400000#64, .pc 0x400004#64, .pc 0x400008#64] := by
    have h := StepsTrace.step hstep1 (StepsTrace.step hstep2 (StepsTrace.step hstep3 (.refl s3)))
    simpa [heff1, heff2, heff3] using h
  have h0_x0 : s1.readReg32 .x0 = acc.truncate 32 := by
    simp [s1, s0, mkDemoState, execInstPure, CpuState.advancePC, CpuState.setDit,
      CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have h0_x1 : s1.readReg64 .x1 = d1 := by
    simp [s1, s0, mkDemoState, execInstPure, CpuState.advancePC, CpuState.setDit,
      CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have h1_x0 : s2.readReg32 .x0 = evalCrc32 false .X64 (acc.truncate 32) d1 := by
    have htrunc32 : ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32 = v := by
      intro v; apply BitVec.eq_of_toNat_eq; simp
    change ((s1.writeReg32 .x0 (evalCrc32 false .X64 (s1.readReg32 .x0) (s1.readReg64 .x1))).advancePC).readReg32 .x0 = _
    rw [h0_x0, h0_x1]
    simp [CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, htrunc32]
  have h1_x2 : s2.readReg64 .x2 = d2 := by
    simp [s2, s1, s0, mkDemoState, execInstPure, CpuState.advancePC, CpuState.setDit,
      CpuState.writeReg32, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  refine ⟨s3, htrace, ?_, ?_, ?_⟩
  · simp [s3, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hpc2]
  · simp [s3, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hdit2]
  · change ((s2.writeReg32 .x0 (evalCrc32 true .X64 (s2.readReg32 .x0) (s2.readReg64 .x2))).advancePC).readReg64 .x0 = _
    rw [h1_x0, h1_x2]
    simp [CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.readReg64, RegFile.read, RegFile.write]

/-- **Self-enabling constant-time proof WITHOUT assuming initial `PSTATE.DIT = 1`**:
    starting from **arbitrary** initial `initDit₁, initDit₂ : Bool` (including Linux's `false`
    default), `MSR DIT, #1; CRC32X W0, W0, X1; CRC32CX W0, W0, X2` produces constant-time-equivalent
    `StepsTrace` traces across arbitrary secret inputs `(acc₁, d1₁, d2₁)` and `(acc₂, d1₂, d2₂)`. -/
theorem crc32_prog_with_msr_dit_ct_any_init_dit
    (initDit₁ initDit₂ : Bool) (acc₁ d1₁ d2₁ acc₂ d1₂ d2₂ : BitVec 64) :
    ∃ sf₁ sf₂ tr₁ tr₂,
      StepsTrace Program.pureMem (mkDemoState crc32xProgWithDit initDit₁ acc₁ d1₁ d2₁) sf₁ tr₁ ∧
      StepsTrace Program.pureMem (mkDemoState crc32xProgWithDit initDit₂ acc₂ d1₂ d2₂) sf₂ tr₂ ∧
      sf₁.dit = true ∧ sf₂.dit = true ∧
      ctTraceEquiv tr₁ tr₂ := by
  obtain ⟨sf₁, htr₁, _, hdit₁, _⟩ := crc32_prog_with_msr_dit_stepsTrace initDit₁ acc₁ d1₁ d2₁
  obtain ⟨sf₂, htr₂, _, hdit₂, _⟩ := crc32_prog_with_msr_dit_stepsTrace initDit₂ acc₂ d1₂ d2₂
  exact ⟨sf₁, sf₂, _, _, htr₁, htr₂, hdit₁, hdit₂,
    ⟨[.pc 0x400000#64, .pc 0x400004#64, .pc 0x400008#64], by decide, by decide⟩⟩

/-- Exact 2-step `StepsTrace` for bare `CRC32X W0, W0, X1; CRC32CX W0, W0, X2` (no `MSR DIT, #1`)
    parameterized by `dit : Bool`: emits pure `[.pc 0x400000, .pc 0x400004]` when `dit = true`,
    and leaks both step operand pairs via `.nonDit` when `dit = false`. -/
theorem crc32_prog_bare_stepsTrace (dit : Bool) (acc d1 d2 : BitVec 64) :
    let mid : BitVec 32 := evalCrc32 false .X64 (acc.truncate 32) d1
    let tr : List Effect :=
      if dit then [.pc 0x400000#64, .pc 0x400004#64]
      else [.pc 0x400000#64, .nonDit [(acc.truncate 32).zeroExtend 64, d1],
            .pc 0x400004#64, .nonDit [mid.zeroExtend 64, d2]]
    ∃ sf,
      StepsTrace Program.pureMem (mkDemoState crc32xProgBare dit acc d1 d2) sf tr ∧
      sf.pc = 0x400008#64 ∧
      sf.dit = dit := by
  intro mid tr
  let s0 := mkDemoState crc32xProgBare dit acc d1 d2
  let s1 := execInstPure (.crc32 false .X64 .x0 .x0 .x1) s0
  let s2 := execInstPure (.crc32 true .X64 .x0 .x0 .x2) s1
  have hmem0 : s0.mem = mkCodeMem crc32xProgBare := rfl
  have hpc0 : s0.pc = 0x400000#64 := rfl
  have hdit0 : s0.dit = dit := rfl
  have hrun0 : s0.status = .Running := rfl
  have hstep1 : Step Program.pureMem s0 s1 := by
    refine Step.exec hrun0 (by rw [hmem0, hpc0]; exact fetch_bare_0) ?_
    intro h; cases h
  have hmem1 : s1.mem = mkCodeMem crc32xProgBare := rfl
  have hpc1 : s1.pc = 0x400004#64 := by
    simp [s1, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hpc0]
  have hdit1 : s1.dit = dit := by
    simp [s1, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hdit0]
  have hrun1 : s1.status = .Running := rfl
  have hstep2 : Step Program.pureMem s1 s2 := by
    refine Step.exec hrun1 (by rw [hmem1, hpc1]; exact fetch_bare_1) ?_
    intro h; cases h
  have hregs0_x0 : s0.readReg .W32 .x0 = (acc.truncate 32).zeroExtend 64 := by
    simp [s0, mkDemoState, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg64, RegFile.read, RegFile.write]
  have hregs0_x1 : s0.readReg .W64 .x1 = d1 := by
    simp [s0, mkDemoState, CpuState.readReg, CpuState.readReg64, CpuState.writeReg64,
      RegFile.read, RegFile.write]
  have hregs0_x0_32 : s0.readReg32 .x0 = acc.truncate 32 := by
    simp [s0, mkDemoState, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
      RegFile.read, RegFile.write]
  have hregs0_x1_64 : s0.readReg64 .x1 = d1 := by
    simp [s0, mkDemoState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hregs1_x0 : s1.readReg .W32 .x0 = mid.zeroExtend 64 := by
    have htrunc32 : ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32 = v := by
      intro v; apply BitVec.eq_of_toNat_eq; simp
    change ((s0.writeReg32 .x0 (evalCrc32 false .X64 (s0.readReg32 .x0) (s0.readReg64 .x1))).advancePC).readReg .W32 .x0 = _
    rw [hregs0_x0_32, hregs0_x1_64]
    simp [mid, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.readReg, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write,
      htrunc32]
  have hregs1_x2 : s1.readReg .W64 .x2 = d2 := by
    simp [s1, s0, mkDemoState, execInstPure, CpuState.advancePC, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.readReg, CpuState.readReg64, RegFile.read, RegFile.write]
  have heff : stepEffects Program.pureMem s0 s1 ++ stepEffects Program.pureMem s1 s2 = tr := by
    cases dit with
    | true =>
      simp [tr, stepEffects, hmem0, hpc0, fetch_bare_0, hmem1, hpc1, fetch_bare_1,
        instEffects, instEffectsBase, isDitCovered, hdit0, hdit1]
    | false =>
      simp [tr, stepEffects, hmem0, hpc0, fetch_bare_0, hmem1, hpc1, fetch_bare_1,
        instEffects, instEffectsBase, isDitCovered, nonDitDataVals, hdit0, hdit1,
        hregs0_x0, hregs0_x1, hregs1_x0, hregs1_x2]
  have htrace : StepsTrace Program.pureMem s0 s2 tr := by
    have h := StepsTrace.step hstep1 (StepsTrace.step hstep2 (.refl s2))
    simpa [List.append_nil, heff] using h
  exact ⟨s2, htrace,
    by simp [s2, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hpc1],
    by simp [s2, execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, hdit1]⟩

/-- **Contrast for bare `CRC32X; CRC32CX` (no `MSR DIT, #1`)**:
    1. **With `PSTATE.DIT = 1`**: constant-time (`ctTraceEquiv`) for arbitrary secret inputs.
    2. **Without `PSTATE.DIT = 1` (`dit = false`) on differing secrets**: fails `ctTraceEquiv`.
    3. **Without assuming `PSTATE.DIT = 1` (`∀ dit : Bool`) on equal public inputs**: passes
       `ctTraceEquiv` for both `dit = false` and `dit = true`. -/
theorem crc32_prog_bare_dit1_vs_dit0 :
    (∀ acc₁ d1₁ d2₁ acc₂ d1₂ d2₂ : BitVec 64,
      ∃ sf₁ sf₂ tr₁ tr₂,
        StepsTrace Program.pureMem (mkDemoState crc32xProgBare true acc₁ d1₁ d2₁) sf₁ tr₁ ∧
        StepsTrace Program.pureMem (mkDemoState crc32xProgBare true acc₂ d1₂ d2₂) sf₂ tr₂ ∧
        ctTraceEquiv tr₁ tr₂) ∧
    (∀ acc₁ d1₁ d2₁ acc₂ d1₂ d2₂ : BitVec 64,
      (acc₁.truncate 32 ≠ acc₂.truncate 32 ∨ d1₁ ≠ d1₂ ∨ d2₁ ≠ d2₂) →
      ∃ sf₁ sf₂ tr₁ tr₂,
        StepsTrace Program.pureMem (mkDemoState crc32xProgBare false acc₁ d1₁ d2₁) sf₁ tr₁ ∧
        StepsTrace Program.pureMem (mkDemoState crc32xProgBare false acc₂ d1₂ d2₂) sf₂ tr₂ ∧
        ¬ ctTraceEquiv tr₁ tr₂) ∧
    (∀ dit : Bool, ∀ acc d1 d2 : BitVec 64,
      ∃ sf tr,
        StepsTrace Program.pureMem (mkDemoState crc32xProgBare dit acc d1 d2) sf tr ∧
        ctTraceEquiv tr tr) := by
  refine ⟨?_, ?_, ?_⟩
  · intro acc₁ d1₁ d2₁ acc₂ d1₂ d2₂
    obtain ⟨sf₁, htr₁, _, _⟩ := crc32_prog_bare_stepsTrace true acc₁ d1₁ d2₁
    obtain ⟨sf₂, htr₂, _, _⟩ := crc32_prog_bare_stepsTrace true acc₂ d1₂ d2₂
    exact ⟨sf₁, sf₂, _, _, htr₁, htr₂,
      ⟨[.pc 0x400000#64, .pc 0x400004#64],
        by simp [ctTrace?_cons, ctTrace?_nil, ctEffect?],
        by simp [ctTrace?_cons, ctTrace?_nil, ctEffect?]⟩⟩
  · intro acc₁ d1₁ d2₁ acc₂ d1₂ d2₂ hdiff
    obtain ⟨sf₁, htr₁, _, _⟩ := crc32_prog_bare_stepsTrace false acc₁ d1₁ d2₁
    obtain ⟨sf₂, htr₂, _, _⟩ := crc32_prog_bare_stepsTrace false acc₂ d1₂ d2₂
    refine ⟨sf₁, sf₂, _, _, htr₁, htr₂, ?_⟩
    rintro ⟨t, h1, h2⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ctTrace?_cons, ctTrace?_nil, ctEffect?,
      Option.some.injEq] at h1 h2
    have htrEq := h1.trans h2.symm
    have he1 : ((acc₁.truncate 32).zeroExtend 64) = (acc₂.truncate 32).zeroExtend 64 := by
      have h := (List.cons.inj (List.cons.inj htrEq).2).1
      injection h with hxs
      exact (List.cons.inj hxs).1
    have hd1 : d1₁ = d1₂ := by
      have h := (List.cons.inj (List.cons.inj htrEq).2).1
      injection h with hxs
      exact (List.cons.inj (List.cons.inj hxs).2).1
    have hd2 : d2₁ = d2₂ := by
      have h := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj htrEq).2).2).2).1
      injection h with hxs
      exact (List.cons.inj (List.cons.inj hxs).2).1
    have hacc : acc₁.truncate 32 = acc₂.truncate 32 := by
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat he1
      simp only [BitVec.toNat_setWidth] at this ⊢
      omega
    rcases hdiff with h | h | h
    · exact h hacc
    · exact h hd1
    · exact h hd2
  · intro dit acc d1 d2
    obtain ⟨sf, htr, _, _⟩ := crc32_prog_bare_stepsTrace dit acc d1 d2
    refine ⟨sf, _, htr, ?_⟩
    rw [ctTraceEquiv_self_iff]
    cases dit <;> simp

/-! ## 3. Arm ARM `ISA_A64_xml_A_profile-2026-06` `FEAT_DIT` & RMW `nonDit` Regressions -/

/-- `FMOV (general)` (`fmov_float_gen.xml`), vector `FMOV #imm8` (`fmov_advsimd.xml`), and vector
    `FABS`/`FNEG` (`fabs_advsimd.xml`, `fneg_advsimd.xml`) are NOT on Arm's official `FEAT_DIT`
    list and emit `.varTime`, failing `ctTraceEquiv` even against themselves with `PSTATE.DIT = 1`. -/
theorem non_dit_fp_and_fmov_general_varTime_even_at_dit1 (s s' : State) (hd : s.dit = true) :
    let fmovGen := Instr.fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 0#5
    let vecFmov := Instr.simdImmShift true false 0#4 0#3 0b11110#5 0#5 0#5
    let vecFabs := Instr.simdTwoRegMisc true false 0b10#2 0b01111#5 0#5 0#5
    let vecFneg := Instr.simdTwoRegMisc true true 0b10#2 0b01111#5 0#5 0#5
    ¬ ctTraceEquiv (instEffects s s' fmovGen) (instEffects s s' fmovGen) ∧
    ¬ ctTraceEquiv (instEffects s s' vecFmov) (instEffects s s' vecFmov) ∧
    ¬ ctTraceEquiv (instEffects s s' vecFabs) (instEffects s s' vecFabs) ∧
    ¬ ctTraceEquiv (instEffects s s' vecFneg) (instEffects s s' vecFneg) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨t, h, _⟩
      simp [instEffects, instEffectsBase, isDitCovered, simdImmShiftIsFp, simdTwoRegMiscIsFp,
        nonDitDataVals, hd, ctTrace?, ctEffect?] at h

/-- Non-DIT integer/SIMD/atomic/literal instructions per `ISA_A64_xml_A_profile-2026-06` still
    record `.nonDit` and fail `ctTraceEquiv` on differing secret operands even when
    `PSTATE.DIT = 1`: `SQADD`, `SRHADD`, `SQRDMLSH`, scalar `SQDMLAL`, `URECPE`, `SWP`, `CAS`,
    and `LDR (literal)`. -/
theorem non_dit_instructions_reject_secrets_even_at_dit1 :
    let mkV (v : BitVec 128) : State :=
      ({ os := {} } : State).writeVReg128 1#5 v |>.setDit true
    let sqadd := Instr.simdThreeSame true false 0b10#2 2#5 0b00001#5 1#5 0#5
    let srhadd := Instr.simdThreeSame true false 0b10#2 2#5 0b00010#5 1#5 0#5
    let sqrdmlsh := Instr.simdElem (.int false true .sqrdmlsh true 0#3 2#5 1#5 0#5)
    let sqdmlalS := Instr.simdScalar (.threeDiff 0b10#2 2#5 9#4 1#5 0#5)
    let urecpe := Instr.simdTwoRegMisc true false 0b10#2 0b11100#5 1#5 0#5
    let sa := mkV 1#128
    let sb := mkV 2#128
    let swp := Instr.atomicRmw .SWP .X64 false false .x1 .x2 .x0
    let cas := Instr.cas .X64 false false .x1 .x2 .x0
    let ea : BitVec 64 := 0x1000#64
    let mkMem (x1val : BitVec 64) (memVal : BitVec 64) : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea (leBytes64 memVal), os := {} } : State)
        |>.writeReg64 .x1 x1val |>.writeReg64 .x2 ea |>.setDit true
    let smA := mkMem 10#64 99#64
    let smB := mkMem 20#64 99#64
    let ldrLit := Instr.ldrLit .W64 false .x0 0#64
    let slA : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea (leBytes64 0x11#64),
         pc := ea, os := {} } : State).setDit true
    let slB : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea (leBytes64 0x22#64),
         pc := ea, os := {} } : State).setDit true
    ¬ ctTraceEquiv (instEffects sa sa sqadd) (instEffects sb sb sqadd) ∧
    ¬ ctTraceEquiv (instEffects sa sa srhadd) (instEffects sb sb srhadd) ∧
    ¬ ctTraceEquiv (instEffects sa sa sqrdmlsh) (instEffects sb sb sqrdmlsh) ∧
    ¬ ctTraceEquiv (instEffects sa sa sqdmlalS) (instEffects sb sb sqdmlalS) ∧
    ¬ ctTraceEquiv (instEffects sa sa urecpe) (instEffects sb sb urecpe) ∧
    ¬ ctTraceEquiv (instEffects smA smA swp) (instEffects smB smB swp) ∧
    ¬ ctTraceEquiv (instEffects smA smA cas) (instEffects smB smB cas) ∧
    ¬ ctTraceEquiv (instEffects slA slA ldrLit) (instEffects slB slB ldrLit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨t, h1, h2⟩
      exact absurd (h1.trans h2.symm) (by decide +kernel)

/-- DIT-covered peers per `ISA_A64_xml_A_profile-2026-06` (`LDADD`, `SHADD`, `XTN`, `SQDMULH`,
    `SQRDMLAH`, `UMOV`, `AESE`) suppress `.nonDit` when `PSTATE.DIT = 1` and accept differing
    secret operands. -/
theorem dit_covered_peers_accept_secrets_at_dit1 :
    let mkV (v : BitVec 128) : State :=
      ({ os := {} } : State).writeVReg128 1#5 v |>.setDit true
    let sa := mkV 1#128
    let sb := mkV 2#128
    let shadd := Instr.simdThreeSame true false 0b10#2 2#5 0b00000#5 1#5 0#5
    let xtn := Instr.simdTwoRegMisc false false 0b10#2 0b10010#5 1#5 0#5
    let sqdmulh := Instr.simdElem (.int false true .sqdmulh true 0#3 2#5 1#5 0#5)
    let sqrdmlah := Instr.simdElem (.int false true .sqrdmlah true 0#3 2#5 1#5 0#5)
    let umov := Instr.simdInsDup true false 0b01000#5 0#4 1#5 0#5
    let aese := Instr.aes .AESE 0#5 1#5
    let ea : BitVec 64 := 0x1000#64
    let ldadd := Instr.atomicRmw .ADD .X64 false false .x1 .x2 .x0
    let mkMem (x1val : BitVec 64) : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea (leBytes64 99#64), os := {} } : State)
        |>.writeReg64 .x1 x1val |>.writeReg64 .x2 ea |>.setDit true
    let smA := mkMem 10#64
    let smB := mkMem 20#64
    ctTraceEquiv (instEffects sa sa shadd) (instEffects sb sb shadd) ∧
    ctTraceEquiv (instEffects sa sa xtn) (instEffects sb sb xtn) ∧
    ctTraceEquiv (instEffects sa sa sqdmulh) (instEffects sb sb sqdmulh) ∧
    ctTraceEquiv (instEffects sa sa sqrdmlah) (instEffects sb sb sqrdmlah) ∧
    ctTraceEquiv (instEffects sa sa umov) (instEffects sb sb umov) ∧
    ctTraceEquiv (instEffects sa sa aese) (instEffects sb sb aese) ∧
    ctTraceEquiv (instEffects smA smA ldadd) (instEffects smB smB ldadd) := by
  refine ⟨⟨[], by decide, by decide⟩, ⟨[], by decide, by decide⟩,
    ⟨[], by decide, by decide⟩, ⟨[], by decide, by decide⟩,
    ⟨[], by decide, by decide⟩, ⟨[], by decide, by decide⟩,
    ⟨[.memRead 0x1000#64 8, .memWrite 0x1000#64 8], by decide +kernel, by decide +kernel⟩⟩

/-- Read-modify-write destination operands (`BFI`/`BFM`, `XTN2`, single-lane `LD1`) are captured in
    `.nonDit` when `PSTATE.DIT = 0` (catching secrets preserved in `rd`/`vd` across a `DIT 1 → 0`
    transition), while overwriting `UBFM` and pure-immediate `MOVI` do not spuriously leak dead
    destination registers. -/
theorem rmw_nonDit_destination_regressions :
    let bfi := Instr.bitfield .W64 .BFM .x0 .x1 0 7
    let ubfm := Instr.bitfield .W64 .UBFM .x0 .x1 0 7
    let sgA := (({ os := {} } : State).writeReg64 .x0 1#64 |>.writeReg64 .x1 5#64).setDit false
    let sgB := (({ os := {} } : State).writeReg64 .x0 2#64 |>.writeReg64 .x1 5#64).setDit false
    let xtn2 := Instr.simdTwoRegMisc true false 0b10#2 0b10010#5 1#5 0#5
    let movi := Instr.simdImmShift true false 0#4 0#3 0b00000#5 1#5 0#5
    let svA := (({ os := {} } : State).writeVReg128 0#5 1#128 |>.writeVReg128 1#5 5#128).setDit false
    let svB := (({ os := {} } : State).writeVReg128 0#5 2#128 |>.writeVReg128 1#5 5#128).setDit false
    let ea : BitVec 64 := 0x1000#64
    let ld1 := Instr.simdLdSt1Single true true false 0#5 0b000#3 false 0b00#2 .x2 0#5
    let slA : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea [0x42#8], os := {} } : State)
        |>.writeReg64 .x2 ea |>.writeVReg128 0#5 1#128 |>.setDit false
    let slB : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea [0x42#8], os := {} } : State)
        |>.writeReg64 .x2 ea |>.writeVReg128 0#5 2#128 |>.setDit false
    ¬ ctTraceEquiv (instEffects sgA sgA bfi) (instEffects sgB sgB bfi) ∧
    ctTraceEquiv (instEffects sgA sgA ubfm) (instEffects sgB sgB ubfm) ∧
    ¬ ctTraceEquiv (instEffects svA svA xtn2) (instEffects svB svB xtn2) ∧
    ¬ ctTraceEquiv (instEffects slA slA ld1) (instEffects slB slB ld1) ∧
    instEffects svA svA movi = [] := by
  refine ⟨?_, ⟨[.nonDit [5#64]], by decide, by decide⟩, ?_, ?_, by decide⟩
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide +kernel)

end ProofLib.Testing.Effects

end
