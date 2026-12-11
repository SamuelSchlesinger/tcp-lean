/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps

/-!
# Reusable 8-Lane AArch64 NEON Steppers for SwissTable Control Groups (`Collections.SwissTableSimd`)

Provides closed-form evaluation functions, pure-evaluator bridges, single-step ISA soundness
theorems, and `CodeAtomLoaded` `Reaches` continuation steppers for the three 8-lane AArch64 AdvSIMD
instructions used by 8-byte SwissTable control-group probing (`GROUP_WIDTH = 8`):
1. `CMLT Vd.8B, Vn.8B, #0` (`.simdTwoRegMisc false false 0b00#2 0b01010#5 rn rd`) — `match_empty_or_deleted`,
2. `CMGE Vd.8B, Vn.8B, #0` (`.simdTwoRegMisc false true  0b00#2 0b01000#5 rn rd`) — `match_full`,
3. `UMAXV Bd, Vn.8B`       (`.simdAcrossLanes false true 0b00#2 0b01010#5 rn rd`) — `BitMask::any_bit_set`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure 8-Byte NEON Evaluators & Bridges -/

/-- Pure 128-bit result of `CMLT Vd.8B, Vn.8B, #0` (`q = false`, upper 64 bits zeroed):
    each byte lane `i < 8` becomes `0xff` iff sign bit `7` of lane `i` is set (`b.slt 0`),
    else `0x00`. -/
@[expose] def evalCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit result of `CMGE Vd.8B, Vn.8B, #0` (`q = false`, upper 64 bits zeroed):
    each byte lane `i < 8` becomes `0xff` iff sign bit `7` of lane `i` is clear (`0 ≤ₛ b`),
    else `0x00`. -/
@[expose] def evalCmgeZero8b (vn : BitVec 128) : BitVec 128 :=
  mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit result of `UMAXV Bd, Vn.8B` (`q = false`, upper 120 bits zeroed):
    unsigned maximum across byte lanes `0..7` of `vn`. -/
@[expose] def evalUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:8] do
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        cur := lane
    return cur

@[simp] theorem evalCmltZero8b_eq_pure (vn : BitVec 128) :
    evalCmltZero8b vn = Pure.SwissTable.pureCmltZero8b vn := rfl

@[simp] theorem evalCmgeZero8b_eq_pure (vn : BitVec 128) :
    evalCmgeZero8b vn = Pure.SwissTable.pureCmgeZero8b vn := rfl

@[simp] theorem evalUmaxv8b_eq_pure (vn : BitVec 128) :
    evalUmaxv8b vn = Pure.SwissTable.pureUmaxv8b vn := rfl

/-! ## 2. Single-Instruction ISA Evaluation Soundness -/

theorem evalInst_cmltZero8b {pc : BitVec 64} {s : State}
    (hpc : s.pc = pc) (rn rd : VReg) :
    execInstPure (.simdTwoRegMisc false false 0b00#2 0b01010#5 rn rd) s =
      (((MachineRegs.ofState s).writeVReg128 rd
        (evalCmltZero8b ((MachineRegs.ofState s).readVReg128 rn))).applyToState s).setPC
          (pc + 4#64) := by
  rw [MachineRegs.readVReg128_ofState]
  dsimp (config := { proj := false }) only [execInstPure, evalCmltZero8b]
  simp [CpuState.advancePC, CpuState.setPC, CpuState.writeVReg128, hpc]

theorem evalInst_cmgeZero8b {pc : BitVec 64} {s : State}
    (hpc : s.pc = pc) (rn rd : VReg) :
    execInstPure (.simdTwoRegMisc false true 0b00#2 0b01000#5 rn rd) s =
      (((MachineRegs.ofState s).writeVReg128 rd
        (evalCmgeZero8b ((MachineRegs.ofState s).readVReg128 rn))).applyToState s).setPC
          (pc + 4#64) := by
  rw [MachineRegs.readVReg128_ofState]
  dsimp (config := { proj := false }) only [execInstPure, evalCmgeZero8b]
  simp [CpuState.advancePC, CpuState.setPC, CpuState.writeVReg128, hpc]

theorem evalInst_umaxv8b {pc : BitVec 64} {s : State}
    (hpc : s.pc = pc) (rn rd : VReg) :
    execInstPure (.simdAcrossLanes false true 0b00#2 0b01010#5 rn rd) s =
      (((MachineRegs.ofState s).writeVReg128 rd
        (evalUmaxv8b ((MachineRegs.ofState s).readVReg128 rn))).applyToState s).setPC
          (pc + 4#64) := by
  rw [MachineRegs.readVReg128_ofState]
  dsimp (config := { proj := false }) only [execInstPure, evalUmaxv8b]
  simp [CpuState.advancePC, CpuState.setPC, CpuState.writeVReg128, hpc]

/-! ## 3. `Reaches` & `CodeAtomLoaded` Continuation Steppers -/

theorem step_cmlt8b_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.simdTwoRegMisc false false 0b00#2 0b01010#5 rn rd))
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalCmltZero8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hstep : ReachesAt onExit pc (pc + 4#64)
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (regsOwn (rb.writeVReg128 rd (evalCmltZero8b (rb.readVReg128 rn)))) := by
    generalize hrb' : rb.writeVReg128 rd (evalCmltZero8b (rb.readVReg128 rn)) = rb'
    refine Reaches.step_pure_instr halign hdec (fun s hrun hpc hrb => ?_)
    have heq : execInstPure (.simdTwoRegMisc false false 0b00#2 0b01010#5 rn rd) s =
        (rb'.applyToState s).setPC (pc + 4#64) := by
      rw [← hrb', ← hrb]
      exact evalInst_cmltZero8b hpc rn rd
    dsimp only
    rw [heq]
    simp [hrun, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending]
  have hpre :
      (ctx ∗ regsOwn rb ∗ R) =
        ((codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    simp only [sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb)]
  rw [hpre]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) hstep) ?_
  rw [sepConj_left_comm (regsOwn _) ctx R]
  exact hcont

theorem step_cmge8b_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.simdTwoRegMisc false true 0b00#2 0b01000#5 rn rd))
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalCmgeZero8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hstep : ReachesAt onExit pc (pc + 4#64)
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (regsOwn (rb.writeVReg128 rd (evalCmgeZero8b (rb.readVReg128 rn)))) := by
    generalize hrb' : rb.writeVReg128 rd (evalCmgeZero8b (rb.readVReg128 rn)) = rb'
    refine Reaches.step_pure_instr halign hdec (fun s hrun hpc hrb => ?_)
    have heq : execInstPure (.simdTwoRegMisc false true 0b00#2 0b01000#5 rn rd) s =
        (rb'.applyToState s).setPC (pc + 4#64) := by
      rw [← hrb', ← hrb]
      exact evalInst_cmgeZero8b hpc rn rd
    dsimp only
    rw [heq]
    simp [hrun, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending]
  have hpre :
      (ctx ∗ regsOwn rb ∗ R) =
        ((codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    simp only [sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb)]
  rw [hpre]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) hstep) ?_
  rw [sepConj_left_comm (regsOwn _) ctx R]
  exact hcont

theorem step_umaxv8b_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.simdAcrossLanes false true 0b00#2 0b01010#5 rn rd))
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalUmaxv8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hstep : ReachesAt onExit pc (pc + 4#64)
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (regsOwn (rb.writeVReg128 rd (evalUmaxv8b (rb.readVReg128 rn)))) := by
    generalize hrb' : rb.writeVReg128 rd (evalUmaxv8b (rb.readVReg128 rn)) = rb'
    refine Reaches.step_pure_instr halign hdec (fun s hrun hpc hrb => ?_)
    have heq : execInstPure (.simdAcrossLanes false true 0b00#2 0b01010#5 rn rd) s =
        (rb'.applyToState s).setPC (pc + 4#64) := by
      rw [← hrb', ← hrb]
      exact evalInst_umaxv8b hpc rn rd
    dsimp only
    rw [heq]
    simp [hrun, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending]
  have hpre :
      (ctx ∗ regsOwn rb ∗ R) =
        ((codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    simp only [sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb)]
  rw [hpre]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) hstep) ?_
  rw [sepConj_left_comm (regsOwn _) ctx R]
  exact hcont

private theorem drop_slice_ctx_local {addr : BitVec 64} {slice : List (BitVec 8)}
    {ctx regs R : SepProp} :
    ((codeAt addr slice ∗ ctx) ∗ regs ∗ R) ⊢ (ctx ∗ regs ∗ R) :=
  sepConj_mono_left _ (sepConj_elim_right _ ctx)

private theorem step_atom_word_helper {onExit : ProcessOutcome → Prop}
    {ctx P : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (h : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ P) post := by
  have hw := Entails.trans hctx
    (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hdup : (ctx ∗ P) ⊢
      (⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (leBytes32 (word32OfBytesLE atom.bytes off)) ∗ ctx) ∗ P)) := by
    refine Entails.trans (extract_pers (Entails.trans (sepConj_elim_left ctx P) hw)) ?_
    rw [sepConj_assoc, ← sepConj_assoc (codeAt _ _) ctx P]
    exact Entails.rfl
  exact Reaches.mono_pre hdup (Reaches.pure_left h)

private theorem pc_add_four_eq (base : BitVec 64) {off : Nat} (hoff_u64 : off + 4 < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  have _ := hoff_u64
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Step `CMLT Vd.8B, Vn.8B, #0` at byte offset `off` inside `CodeAtomLoaded atom pl`, advancing
    the PC directly to `pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)`. -/
theorem step_atom_cmlt8b {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (rn_val : VReg := BitVec.ofNat 5 (((word32OfBytesLE atom.bytes off).toNat >>> 5) % 32))
    (rd_val : VReg := BitVec.ofNat 5 ((word32OfBytesLE atom.bytes off).toNat % 32))
    (hrn : rn = rn_val := by rfl)
    (hrd : rd = rd_val := by rfl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false false 0b00#2 0b01010#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalCmltZero8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have _ := (rn_val, rd_val); have _ := hrn; have _ := hrd
  refine step_atom_word_helper hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  refine step_cmlt8b_in_ctx (sepConj_elim_left _ ctx) halign_pc hdec ?_
  rw [pc_add_four_eq _ hoff_u64]
  exact Reaches.mono_pre drop_slice_ctx_local hcont

/-- Step `CMGE Vd.8B, Vn.8B, #0` at byte offset `off` inside `CodeAtomLoaded atom pl`, advancing
    the PC directly to `pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)`. -/
theorem step_atom_cmge8b {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (rn_val : VReg := BitVec.ofNat 5 (((word32OfBytesLE atom.bytes off).toNat >>> 5) % 32))
    (rd_val : VReg := BitVec.ofNat 5 ((word32OfBytesLE atom.bytes off).toNat % 32))
    (hrn : rn = rn_val := by rfl)
    (hrd : rd = rd_val := by rfl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false true 0b00#2 0b01000#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalCmgeZero8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have _ := (rn_val, rd_val); have _ := hrn; have _ := hrd
  refine step_atom_word_helper hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  refine step_cmge8b_in_ctx (sepConj_elim_left _ ctx) halign_pc hdec ?_
  rw [pc_add_four_eq _ hoff_u64]
  exact Reaches.mono_pre drop_slice_ctx_local hcont

/-- Step `UMAXV Bd, Vn.8B` at byte offset `off` inside `CodeAtomLoaded atom pl`, advancing
    the PC directly to `pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)`. -/
theorem step_atom_umaxv8b {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn rd : VReg} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (rn_val : VReg := BitVec.ofNat 5 (((word32OfBytesLE atom.bytes off).toNat >>> 5) % 32))
    (rd_val : VReg := BitVec.ofNat 5 ((word32OfBytesLE atom.bytes off).toNat % 32))
    (hrn : rn = rn_val := by rfl)
    (hrd : rd = rd_val := by rfl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdAcrossLanes false true 0b00#2 0b01010#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd (evalUmaxv8b (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have _ := (rn_val, rd_val); have _ := hrn; have _ := hrd
  refine step_atom_word_helper hctx hoff_align hoff_bound hnone halign_atom fun halign_pc => ?_
  refine step_umaxv8b_in_ctx (sepConj_elim_left _ ctx) halign_pc hdec ?_
  rw [pc_add_four_eq _ hoff_u64]
  exact Reaches.mono_pre drop_slice_ctx_local hcont

end VerifiedLibraries.RustStd.Collections

end
