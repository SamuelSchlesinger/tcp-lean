/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Utf8Pure
import ProofLib.VDec.Extract.Bridge
import VerifiedLibraries.FrcCli.Generated.FrcUtf8StepDecomp

/-!
# RFC 3629 UTF-8 Validator Machine-Code Proofs (`VerifiedLibraries.FrcCli.Proofs.Utf8`)

Verifies all three exported functions from `Implementation/frc_utf8.c` against the pure 9-state
RFC 3629 UTF-8 DFA model in `VerifiedLibraries.FrcCli.Proofs.Utf8Pure`:
- `frc_utf8_stepAtom` (`94` insns, `stackNeed = 0`): lifted via `VDec.Extract` from
  `FrcUtf8StepDecomp.frcUtf8StepPure` unconditionally over arbitrary 64-bit `x0`, `x1`.
- `frc_utf8_validAtom` (`23` insns, `stackNeed = 32`): calls `frc_utf8_step` in a byte loop,
  returning `1#64` iff `Utf8Pure.utf8Valid bs`.
- `frc_utf8_valid_cstrAtom` (`25` insns, `stackNeed = 32`): rejects NUL bytes before calling
  `frc_utf8_step`, returning `1#64` iff `Utf8Pure.utf8ValidCstr bs`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. `frc_utf8_step` (`stackNeed = 0`, lifted via VDec) -/

/-- AAPCS64 contract for `frc_utf8_step(uint8_t state, uint8_t b)` (`stackNeed = 0`).
    The machine code masks both inputs with `0xff`, so the contract holds unconditionally
    on `(rb.x0.truncate 8, rb.x1.truncate 8)`. -/
@[expose] public def frcUtf8StepSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (Utf8Pure.utf8Step (rb.x0.truncate 8) (rb.x1.truncate 8)).zeroExtend 64⌝

#derive_abi_frames frcUtf8StepSpec

private theorem mask8_eq_zext32 (x : BitVec 64) :
    x.truncate 32 &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, h255, Nat.and_two_pow_sub_one_eq_mod]
  have hmod1 : (x.toNat % 2 ^ 32) % 2 ^ 8 = x.toNat % 2 ^ 8 := by
    have : 2 ^ 8 ∣ 2 ^ 32 := ⟨2 ^ 24, by decide⟩
    exact Nat.mod_mod_of_dvd x.toNat this
  rw [hmod1]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 8 < 2 ^ 32))).symm

private theorem or_zero_mask8_eq_zext32 (x : BitVec 64) :
    (0x0#32 ||| x.truncate 32) &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by
  rw [BitVec.zero_or]
  exact mask8_eq_zext32 x

private theorem zext64_truncate8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have hlt : b.toNat < 256 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem frcUtf8StepPure_mask (a0 a1 : BitVec 64) :
    Generated.FrcUtf8StepDecomp.frcUtf8StepPure a0 a1 =
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure
        ((a0.truncate 8).zeroExtend 64) ((a1.truncate 8).zeroExtend 64) := by
  unfold Generated.FrcUtf8StepDecomp.frcUtf8StepPure
    Generated.FrcUtf8StepDecomp.frcUtf8StepPureBlk0
  have h0 :
      (0x0#32 ||| a0.truncate 32) &&& 0xff#32 =
        (0x0#32 ||| ((a0.truncate 8).zeroExtend 64).truncate 32) &&& 0xff#32 := by
    rw [or_zero_mask8_eq_zext32, or_zero_mask8_eq_zext32, zext64_truncate8]
  have h1 :
      a1.truncate 32 &&& 0xff#32 =
        ((a1.truncate 8).zeroExtend 64).truncate 32 &&& 0xff#32 := by
    rw [mask8_eq_zext32, mask8_eq_zext32, zext64_truncate8]
  dsimp only
  rw [h0, h1]

private theorem frcUtf8StepPure_st0 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 0#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 0#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st1 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 1#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 1#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st2 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 2#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 2#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st3 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 3#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 3#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st4 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 4#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 4#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st5 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 5#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 5#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st6 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 6#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 6#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_st7 :
    ∀ b : BitVec 8,
      Generated.FrcUtf8StepDecomp.frcUtf8StepPure 7#64 (b.zeroExtend 64) =
        (Utf8Pure.utf8Step 7#8 b).zeroExtend 64 := by
  decide +kernel

private theorem frcUtf8StepPure_ge8_aux (st : BitVec 8) (hst : 8 ≤ st.toNat) (b : BitVec 64) :
    Generated.FrcUtf8StepDecomp.frcUtf8StepPure (st.zeroExtend 64) b = 8#64 := by
  have hst_lt : st.toNat < 256 := st.isLt
  have h0 :
      (0x0#32 ||| (st.zeroExtend 64).truncate 32) &&& 0xff#32 = st.zeroExtend 32 := by
    rw [or_zero_mask8_eq_zext32, zext64_truncate8]
  have hgt3 :
      Arm64.ConditionHolds .GT (AtomSep.subPState (st.zeroExtend 32) 0x3#32) = true := by
    revert st hst
    decide +kernel
  have hgt5 :
      Arm64.ConditionHolds .GT (AtomSep.subPState (st.zeroExtend 32) 0x5#32) = true := by
    revert st hst
    decide +kernel
  have hne6 :
      Arm64.ConditionHolds .EQ (AtomSep.subPState (st.zeroExtend 32) 0x6#32) = false := by
    revert st hst
    decide +kernel
  have hne7 :
      Arm64.ConditionHolds .NE (AtomSep.subPState (st.zeroExtend 32) 0x7#32) = true := by
    revert st hst
    decide +kernel
  have htrunc : (st.zeroExtend 32).zeroExtend 64 = st.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : st.toNat < 2 ^ 32)]
  have htrunc32 : (st.zeroExtend 64).truncate 32 = st.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : st.toNat < 2 ^ 64)]
  unfold Generated.FrcUtf8StepDecomp.frcUtf8StepPure
    Generated.FrcUtf8StepDecomp.frcUtf8StepPureBlk0
  dsimp only
  rw [h0, hgt3]
  simp only [↓reduceIte, htrunc]
  unfold Generated.FrcUtf8StepDecomp.frcUtf8StepPureBlk5
  dsimp only
  rw [htrunc32, hgt5]
  simp only [↓reduceIte]
  unfold Generated.FrcUtf8StepDecomp.frcUtf8StepPureBlk12
  dsimp only
  rw [htrunc32, hne6]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Generated.FrcUtf8StepDecomp.frcUtf8StepPureBlk13
  dsimp only
  rw [htrunc32, hne7]
  simp only [↓reduceIte]
  rfl

private theorem frcUtf8StepPure_spec (a0 a1 : BitVec 64) :
    Generated.FrcUtf8StepDecomp.frcUtf8StepPure a0 a1 =
      (Utf8Pure.utf8Step (a0.truncate 8) (a1.truncate 8)).zeroExtend 64 := by
  rw [frcUtf8StepPure_mask a0 a1]
  generalize a0.truncate 8 = st
  generalize a1.truncate 8 = b
  by_cases hlt : st.toNat < 8
  · have hcases : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 ∨ st.toNat = 3 ∨
        st.toNat = 4 ∨ st.toNat = 5 ∨ st.toNat = 6 ∨ st.toNat = 7 := by omega
    have hbv : st = BitVec.ofNat 8 st.toNat := by simp
    rw [hbv]
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h]
    · exact frcUtf8StepPure_st0 b
    · exact frcUtf8StepPure_st1 b
    · exact frcUtf8StepPure_st2 b
    · exact frcUtf8StepPure_st3 b
    · exact frcUtf8StepPure_st4 b
    · exact frcUtf8StepPure_st5 b
    · exact frcUtf8StepPure_st6 b
    · exact frcUtf8StepPure_st7 b
  · have hge : 8 ≤ st.toNat := by omega
    rw [frcUtf8StepPure_ge8_aux st hge (b.zeroExtend 64)]
    have hstep : Utf8Pure.utf8Step st b = 8#8 := by
      unfold Utf8Pure.utf8Step
      dsimp only
      match hst : st.toNat with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | _ + 8 => rfl
    rw [hstep]
    rfl

/-- `frc_utf8_stepAtom` satisfies `frcUtf8StepSpec` (`stackNeed = 0`). -/
public theorem frc_utf8_step_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr frc_utf8_stepAtom.id)
      (CodeAtomLoaded frc_utf8_stepAtom pl)
      frcUtf8StepSpec :=
  VDec.Extract.abiCallOk_of_pureReg_spec_conseq (stackNeed := 0)
    (preP := fun _ => True)
    (retFn := fun rb =>
      (Utf8Pure.utf8Step (rb.x0.truncate 8) (rb.x1.truncate 8)).zeroExtend 64)
    (Nat.le_refl 0)
    (fun _ => pure_intro trivial)
    (fun _ _ => Entails.refl _)
    (VDec.Extract.liftFnAtom_extractPure_reg_sound
      frc_utf8_stepAtom
      Generated.FrcUtf8StepDecomp.frcUtf8StepMachCFG
      Generated.FrcUtf8StepDecomp.frcUtf8StepHints
      Generated.FrcUtf8StepDecomp.frcUtf8StepIR
      { fn := Generated.FrcUtf8StepDecomp.frcUtf8StepIR, maxFuel := 36 }
      2
      (fun _ => True)
      (fun rb => (Utf8Pure.utf8Step (rb.x0.truncate 8) (rb.x1.truncate 8)).zeroExtend 64)
      (Entails.refl _)
      Generated.FrcUtf8StepDecomp.frcUtf8Step_decompiled
      Generated.FrcUtf8StepDecomp.frcUtf8Step_all64
      rfl rfl rfl
      Generated.FrcUtf8StepDecomp.frcUtf8Step_extractPure
      {}
      (fun rb _ => by
        change VDec.Extract.evalPure _ _ [] [.i64 rb.x0, .i64 rb.x1] = _
        rw [Generated.FrcUtf8StepDecomp.frcUtf8StepPure_eq, frcUtf8StepPure_spec]))

/-! ## 2. Shared Loop Frame & BitVec Helpers -/

private structure Utf8FramePreserved (rb0 rb : MachineRegs) : Prop where
  x21_eq : rb.x21 = rb0.x21
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = rb0.sp - 0x20#64
  sp_eq  : rb.sp = rb0.sp - 0x20#64
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem utf8_frame_after_call {rb0 rb_base rb_call rb_ret rb_cur : MachineRegs}
    (hf : Utf8FramePreserved rb0 rb_base) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (h21 : rb_cur.x21 = rb_base.x21 := by rfl) (h22 : rb_cur.x22 = rb_base.x22 := by rfl)
    (h23 : rb_cur.x23 = rb_base.x23 := by rfl) (h24 : rb_cur.x24 = rb_base.x24 := by rfl)
    (h25 : rb_cur.x25 = rb_base.x25 := by rfl) (h26 : rb_cur.x26 = rb_base.x26 := by rfl)
    (h27 : rb_cur.x27 = rb_base.x27 := by rfl) (h28 : rb_cur.x28 = rb_base.x28 := by rfl)
    (h29 : rb_cur.x29 = rb_base.x29 := by rfl) (hsp : rb_cur.sp = rb_base.sp := by rfl)
    (hsimd : rb_cur.simd = rb_ret.simd := by rfl)
    (hsimd_call : rb_call.simd = rb_base.simd := by rfl) :
    Utf8FramePreserved rb0 rb_cur :=
  ⟨h21.trans hf.x21_eq, h22.trans hf.x22_eq, h23.trans hf.x23_eq, h24.trans hf.x24_eq,
   h25.trans hf.x25_eq, h26.trans hf.x26_eq, h27.trans hf.x27_eq, h28.trans hf.x28_eq,
   h29.trans hf.x29_eq, hsp.trans hf.sp_eq,
   ((congrArg (fun s => s.v8.truncate 64) hsimd).trans
     (hcs.d8_eq.trans (congrArg (fun s => s.v8.truncate 64) hsimd_call))).trans hf.d8_eq,
   ((congrArg (fun s => s.v9.truncate 64) hsimd).trans
     (hcs.d9_eq.trans (congrArg (fun s => s.v9.truncate 64) hsimd_call))).trans hf.d9_eq,
   ((congrArg (fun s => s.v10.truncate 64) hsimd).trans
     (hcs.d10_eq.trans (congrArg (fun s => s.v10.truncate 64) hsimd_call))).trans hf.d10_eq,
   ((congrArg (fun s => s.v11.truncate 64) hsimd).trans
     (hcs.d11_eq.trans (congrArg (fun s => s.v11.truncate 64) hsimd_call))).trans hf.d11_eq,
   ((congrArg (fun s => s.v12.truncate 64) hsimd).trans
     (hcs.d12_eq.trans (congrArg (fun s => s.v12.truncate 64) hsimd_call))).trans hf.d12_eq,
   ((congrArg (fun s => s.v13.truncate 64) hsimd).trans
     (hcs.d13_eq.trans (congrArg (fun s => s.v13.truncate 64) hsimd_call))).trans hf.d13_eq,
   ((congrArg (fun s => s.v14.truncate 64) hsimd).trans
     (hcs.d14_eq.trans (congrArg (fun s => s.v14.truncate 64) hsimd_call))).trans hf.d14_eq,
   ((congrArg (fun s => s.v15.truncate 64) hsimd).trans
     (hcs.d15_eq.trans (congrArg (fun s => s.v15.truncate 64) hsimd_call))).trans hf.d15_eq⟩

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private theorem ptsTo_cons_eq (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (rest : List (BitVec 8)) (h : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) := by
  have h1 : ([b] : List (BitVec 8)).length + rest.length ≤ 2 ^ 64 := by
    simp only [List.length_singleton]; omega
  simpa using ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := rest) h1

private theorem sp_sub32_aligned16 {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 32 ≤ sp.toNat) :
    (sp - 0x20#64).toNat % 16 = 0 := by
  have h32 : (0x20#64 : BitVec 64).toNat = 32 := by decide
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h32]; exact hle)), h32]
  omega

private theorem zext64_and_tst_ff (b : BitVec 8) :
    BitVec.truncate 32 (b.zeroExtend 64 &&& 1095216660735#64) = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 256 := b.isLt
  have h1 : (b.zeroExtend 64 &&& 1095216660735#64).toNat = b.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
    have hmask : (1095216660735#64 : BitVec 64).toNat = 255 + 255 * 2 ^ 32 := by decide
    have hlo : b.toNat &&& (255 + 255 * 2 ^ 32) = b.toNat := by
      have : ∀ x : BitVec 8, x.toNat &&& (255 + 255 * 2 ^ 32) = x.toNat := by decide +kernel
      exact this b
    rw [hmask, hlo]
  simp only [BitVec.toNat_setWidth, h1]

private theorem zext32_zeroExtend64 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have hlt : b.toNat < 256 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem zext_eq_iff (w : Nat) (hw : 8 ≤ w) (b1 b2 : BitVec 8) :
    b1.zeroExtend w = b2.zeroExtend w ↔ b1 = b2 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at hnat
    have hpow : 256 ≤ 2 ^ w := by
      have : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      omega
    have h1 : b1.toNat < 256 := b1.isLt
    have h2 : b2.toNat < 256 := b2.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hnat
  · rintro rfl; rfl

private theorem zext32_eq_iff (b1 b2 : BitVec 8) :
    (b1.zeroExtend 32 == b2.zeroExtend 32) = (b1 == b2) := by
  cases hb : (b1 == b2)
  · rw [beq_eq_false_iff_ne] at hb ⊢
    exact fun h => hb ((zext_eq_iff 32 (by decide) b1 b2).mp h)
  · rw [beq_iff_eq] at hb ⊢
    exact (zext_eq_iff 32 (by decide) b1 b2).mpr hb

private theorem zext64_beq_zero (b : BitVec 8) :
    (b.zeroExtend 64 == 0#64) = (b == 0#8) := by
  have h0 : (0#8 : BitVec 8).zeroExtend 64 = 0#64 := rfl
  rw [← h0]
  cases hb : (b == 0#8)
  · rw [beq_eq_false_iff_ne] at hb ⊢
    exact fun h => hb ((zext_eq_iff 64 (by decide) b 0#8).mp h)
  · rw [beq_iff_eq] at hb ⊢
    exact (zext_eq_iff 64 (by decide) b 0#8).mpr hb

private theorem zext32_bne_iff (b1 b2 : BitVec 8) :
    (b1.zeroExtend 32 != b2.zeroExtend 32) = (b1 != b2) := by
  simp only [bne, zext32_eq_iff]

private theorem ofNat64_sub1_eq (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 := BitVec.ofNat_add n 1
  rw [h1]
  bv_omega

private theorem ofNat64_add2_ne_one {n : Nat} (hlt : n + 2 < 2 ^ 64) :
    (BitVec.ofNat 64 (n + 1 + 1) != 1#64) = true := by
  rw [bne_iff_ne]
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 + 1 < 2 ^ 64)] at hnat
  simp only [BitVec.toNat_ofNat] at hnat
  omega

private theorem cset_eq_zero_byte (st : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (st.zeroExtend 32 != 0#32) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
    (if st == 0#8 then 1#64 else 0#64) := by
  have h0 : (0#32 : BitVec 32) = (0#8 : BitVec 8).zeroExtend 32 := rfl
  rw [h0, zext32_bne_iff]
  cases h : (st == 0#8)
  · simp [bne, h]
  · simp [bne, h]

private theorem csel_ne_zero_wzr (x : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (x != 0#32) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) = 0#64 := by
  split <;> rfl

private theorem csel_ne_zero_one (st : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (st.zeroExtend 32 != 0#32) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else 1#64)) =
    (if st == 0#8 then 1#64 else 0#64) := by
  have h0 : (0#32 : BitVec 32) = (0#8 : BitVec 8).zeroExtend 32 := rfl
  rw [h0, zext32_bne_iff]
  cases h : (st == 0#8)
  · simp [bne, h]
  · simp [bne, h]

/-! ## 3. `frc_utf8_valid` (`stackNeed = 32`) -/

/-- AAPCS64 contract for `frc_utf8_valid(const unsigned char *buf, size_t len)` (`stackNeed = 32`).
    Because `ptsTo ptr dq [] = emp`, empty slices are accepted for any `buf` pointer including NULL. -/
@[expose] public def frcUtf8ValidSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq bs
  post := fun rb rb' =>
    ⌜rb'.x0 = if Utf8Pure.utf8Valid bs then 1#64 else 0#64⌝ ∗
    ptsTo rb.x0 dq bs

#derive_abi_frames frcUtf8ValidSpec

/-- Loop invariant for `frc_utf8_valid` at `+0x1c` over a non-empty suffix `b :: rest`. -/
private theorem utf8Valid_loop_at_0x1c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_utf8_validAtom pl)
    (hstep : AbiCallOk onExit (pl.symAddr "frc_utf8_step") ctx frcUtf8StepSpec)
    (hven : pl.veneerAt frc_utf8_validAtom.id 0x20 = none)
    (dq : Dfrac) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb0.sp.toNat) :
    ∀ (rest : List (BitVec 8)) (b st : BitVec 8) (ptr : BitVec 64)
      (rb : MachineRegs) (R : SepProp) (Q : MachineRegs → SepProp),
      rest.length + 1 < 2 ^ 64 →
      Utf8FramePreserved rb0 rb →
      rb.x0 = st.zeroExtend 64 →
      rb.x19 = BitVec.ofNat 64 (rest.length + 1) →
      rb.x20 = ptr →
      (∀ rb' : MachineRegs,
        rb'.x0 = (if Utf8Pure.utf8Fold st (b :: rest) == 0#8 then 1#64 else 0#64) →
        (ptsTo ptr dq (b :: rest) ∗ R) ⊢ Q rb') →
      let sp' := rb0.sp - 0x20#64
      Reaches onExit (pl.atomAddr frc_utf8_validAtom.id + 0x1c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' 0 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsTo ptr dq (b :: rest) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 32 ∗ Q rb') := by
  intro rest
  induction rest with
  | nil =>
    intro b st ptr rb R Q _len hf hx0 hx19 hx20 hpost sp'
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub32_aligned16 hsp0 hsp_bound
    let rb1 : MachineRegs :=
      { rb with
        x0 := st.zeroExtend 64, x19 := 1#64, x20 := ptr,
        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
        x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := sp', sp := sp' }
    have hrb : rb = rb1 := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20,
        hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
        hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
      rfl
    have hf' : Utf8FramePreserved rb0 rb1 := hrb ▸ hf
    rw [hrb]
    dsimp only [rb1]
    sym_step
    sym_call hstep
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = (Utf8Pure.utf8Step st b).zeroExtend 64)
      (by
        rw [zext64_truncate8, zext64_truncate8]
        sep_cancel)
    intro hx0_ret
    rw [hx0_ret]
    let st' := Utf8Pure.utf8Step st b
    rw [show Utf8Pure.utf8Step st b = st' from rfl]
    sym_steps 2
    rw [zext64_and_tst_ff, zext32_zeroExtend64]
    sym_branch hrej
    · -- st' = 8#8: jump to +0x4c, return 0#64
      have hst'_eq : st' = 8#8 := by
        have h8 : BitVec.truncate 32 8#64 = (8#8 : BitVec 8).zeroExtend 32 := rfl
        rw [h8, zext32_eq_iff, beq_iff_eq] at hrej
        exact hrej
      sym_steps 3
      simp only [sp', BitVec.sub_add_cancel]
      sym_stack_free
      have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
        hcs.d8_eq.trans hf'.d8_eq
      have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
        hcs.d9_eq.trans hf'.d9_eq
      have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
        hcs.d10_eq.trans hf'.d10_eq
      have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
        hcs.d11_eq.trans hf'.d11_eq
      have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
        hcs.d12_eq.trans hf'.d12_eq
      have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
        hcs.d13_eq.trans hf'.d13_eq
      have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
        hcs.d14_eq.trans hf'.d14_eq
      have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
        hcs.d15_eq.trans hf'.d15_eq
      sym_ret
      have hres : (0#64 : BitVec 64) =
          (if Utf8Pure.utf8Fold st [b] == 0#8 then 1#64 else 0#64) := by
        simp [Utf8Pure.utf8Fold_cons, Utf8Pure.utf8Fold_nil, st', hst'_eq]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (hpost _ hres)
      sep_cancel
    · -- st' ≠ 8#8, x19 - 1 = 0: exit loop at +0x38, return (st' == 0)
      sym_step
      sym_branch hloop
      sym_steps 5
      simp only [sp', BitVec.sub_add_cancel]
      sym_stack_free
      have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
        hcs.d8_eq.trans hf'.d8_eq
      have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
        hcs.d9_eq.trans hf'.d9_eq
      have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
        hcs.d10_eq.trans hf'.d10_eq
      have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
        hcs.d11_eq.trans hf'.d11_eq
      have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
        hcs.d12_eq.trans hf'.d12_eq
      have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
        hcs.d13_eq.trans hf'.d13_eq
      have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
        hcs.d14_eq.trans hf'.d14_eq
      have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
        hcs.d15_eq.trans hf'.d15_eq
      sym_ret
      have hres :
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (st'.zeroExtend 32 != 0#32) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
          (if Utf8Pure.utf8Fold st [b] == 0#8 then 1#64 else 0#64) := by
        rw [cset_eq_zero_byte]
        rfl
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (hpost _ hres)
      sep_cancel
  | cons b' rest' ih =>
    intro b st ptr rb R Q hlen hf hx0 hx19 hx20 hpost sp'
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub32_aligned16 hsp0 hsp_bound
    have hlen' : rest'.length + 1 < 2 ^ 64 := by
      simp only [List.length_cons] at hlen; omega
    have hsplit : ptsTo ptr dq (b :: b' :: rest') =
        (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq (b' :: rest')) :=
      ptsTo_cons_eq ptr dq b (b' :: rest') (by omega)
    let rb1 : MachineRegs :=
      { rb with
        x0 := st.zeroExtend 64, x19 := BitVec.ofNat 64 ((b' :: rest').length + 1), x20 := ptr,
        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
        x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := sp', sp := sp' }
    have hrb : rb = rb1 := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20,
        hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
        hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
    have hf' : Utf8FramePreserved rb0 rb1 := hrb ▸ hf
    rw [hrb, hsplit]
    dsimp only [rb1]
    sym_step
    sym_call hstep
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = (Utf8Pure.utf8Step st b).zeroExtend 64)
      (by
        rw [zext64_truncate8, zext64_truncate8]
        sep_cancel)
    intro hx0_ret
    rw [hx0_ret]
    let st' := Utf8Pure.utf8Step st b
    rw [show Utf8Pure.utf8Step st b = st' from rfl]
    sym_steps 2
    rw [zext64_and_tst_ff, zext32_zeroExtend64]
    sym_branch hrej
    · -- st' = 8#8: jump to +0x4c, return 0#64
      have hst'_eq : st' = 8#8 := by
        have h8 : BitVec.truncate 32 8#64 = (8#8 : BitVec 8).zeroExtend 32 := rfl
        rw [h8, zext32_eq_iff, beq_iff_eq] at hrej
        exact hrej
      sym_steps 3
      simp only [sp', BitVec.sub_add_cancel]
      sym_stack_free
      have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
        hcs.d8_eq.trans hf'.d8_eq
      have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
        hcs.d9_eq.trans hf'.d9_eq
      have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
        hcs.d10_eq.trans hf'.d10_eq
      have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
        hcs.d11_eq.trans hf'.d11_eq
      have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
        hcs.d12_eq.trans hf'.d12_eq
      have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
        hcs.d13_eq.trans hf'.d13_eq
      have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
        hcs.d14_eq.trans hf'.d14_eq
      have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
        hcs.d15_eq.trans hf'.d15_eq
      sym_ret
      have hres : (0#64 : BitVec 64) =
          (if Utf8Pure.utf8Fold st (b :: b' :: rest') == 0#8 then 1#64 else 0#64) := by
        rw [Utf8Pure.utf8Fold_cons]
        change (0#64 : BitVec 64) =
          (if Utf8Pure.utf8Fold st' (b' :: rest') == 0#8 then 1#64 else 0#64)
        rw [hst'_eq, Utf8Pure.utf8Fold_reject]
        rfl
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (hpost _ hres)
      rw [hsplit]
      sep_cancel
    · -- st' ≠ 8#8, x19 - 1 ≠ 0: branch back to +0x1c
      sym_step
      rw [ofNat64_sub1_eq (rest'.length + 1)]
      sym_branch hloop
      · apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by sep_cancel)
          (ih b' st' (ptr + 1#64) rb_cur (ptsTo ptr dq [b] ∗ R) Q hlen'
            (utf8_frame_after_call hf' hcs) rfl rfl rfl fun rb' hx0' => ?_)
        have hrecomb :
            (ptsTo (ptr + 1#64) dq (b' :: rest') ∗ (ptsTo ptr dq [b] ∗ R)) ⊢
            (ptsTo ptr dq (b :: b' :: rest') ∗ R) := by
          rw [hsplit]; sep_perm
        exact Entails.trans hrecomb (hpost rb' hx0')
      · exact absurd (ofNat64_add2_ne_one (by simpa [List.length_cons] using hlen))
          (by simp [hloop])

/-- `frc_utf8_validAtom` satisfies `frcUtf8ValidSpec` (`stackNeed = 32`). -/
public theorem frc_utf8_valid_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded frc_utf8_validAtom pl)
    (hstep : AbiCallOk onExit (pl.symAddr "frc_utf8_step") ctx frcUtf8StepSpec)
    (hven : pl.veneerAt frc_utf8_validAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.atomAddr frc_utf8_validAtom.id) ctx (frcUtf8ValidSpec dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcUtf8ValidSpec]
  apply Reaches.assert_pure
    (φ := rb0.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hx1, hlen⟩
  cases bs with
  | nil =>
    have hx1_zero : rb0.x1 = 0#64 := hx1
    sym_branch hz
    · -- cbz x1 taken: +0x44 `mov w0, #1; ret`
      sym_step
      sym_ret
    · simp [hx1_zero] at hz
  | cons b rest =>
    have hnz : (rb0.x1 == 0#64) = false := by
      rw [hx1, beq_eq_false_iff_ne]
      intro h
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at hnat
      simp only [List.length_cons, BitVec.toNat_ofNat] at hnat
      omega
    sym_branch hz
    sym_stack_alloc 32
    sym_steps 6
    apply with_cur_regs; intro rb_cur
    have hsp_bound : 32 ≤ rb0.sp.toNat := by omega
    have hlen' : rest.length + 1 < 2 ^ 64 := by simpa [List.length_cons] using hlen
    have hf0 : Utf8FramePreserved rb0 rb_cur :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre (by sep_cancel)
      (utf8Valid_loop_at_0x1c hcode hstep hven dq rb0 hsp0 hsp_bound
        rest b 0#8 rb0.x0 rb_cur emp
        (fun rb' => ⌜rb'.x0 = if Utf8Pure.utf8Valid (b :: rest) then 1#64 else 0#64⌝ ∗
          ptsTo rb0.x0 dq (b :: rest))
        hlen' hf0 rfl hx1 rfl fun rb' hx0' => ?_)
    exact Entails.trans (by sep_perm)
      (pure_sepConj_intro_left hx0' Entails.rfl)

/-! ## 4. `frc_utf8_valid_cstr` (`stackNeed = 32`) -/

/-- AAPCS64 contract for `frc_utf8_valid_cstr(const unsigned char *buf, size_t len)`
    (`stackNeed = 32`). Because `ptsTo ptr dq [] = emp`, empty slices are accepted for any `buf`
    pointer including NULL. -/
@[expose] public def frcUtf8ValidCstrSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq bs
  post := fun rb rb' =>
    ⌜rb'.x0 = if Utf8Pure.utf8ValidCstr bs then 1#64 else 0#64⌝ ∗
    ptsTo rb.x0 dq bs

#derive_abi_frames frcUtf8ValidCstrSpec

private theorem utf8ValidCstr_goal_of_nul (st : BitVec 8) (rest : List (BitVec 8)) :
    (Utf8Pure.utf8Fold st (0#8 :: rest) == 0#8 && !(0#8 :: rest).contains 0#8) = false := by
  simp

private theorem utf8ValidCstr_goal_of_reject (b : BitVec 8) (rest : List (BitVec 8)) :
    (Utf8Pure.utf8Fold 8#8 rest == 0#8 && !(b :: rest).contains 0#8) = false := by
  rw [Utf8Pure.utf8Fold_reject]
  rfl

private theorem contains_zero_cons_of_ne {b : BitVec 8} (hb : b ≠ 0#8) (rest : List (BitVec 8)) :
    (b :: rest).contains 0#8 = rest.contains 0#8 := by
  simp [hb.symm]

/-- Loop invariant for `frc_utf8_valid_cstr` at `+0x1c` over a non-empty suffix `b :: rest`. -/
private theorem utf8ValidCstr_loop_at_0x1c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_utf8_valid_cstrAtom pl)
    (hstep : AbiCallOk onExit (pl.symAddr "frc_utf8_step") ctx frcUtf8StepSpec)
    (hven : pl.veneerAt frc_utf8_valid_cstrAtom.id 0x24 = none)
    (dq : Dfrac) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb0.sp.toNat) :
    ∀ (rest : List (BitVec 8)) (b st : BitVec 8) (ptr : BitVec 64)
      (rb : MachineRegs) (R : SepProp) (Q : MachineRegs → SepProp),
      rest.length + 1 < 2 ^ 64 →
      Utf8FramePreserved rb0 rb →
      rb.x0 = st.zeroExtend 64 →
      rb.x19 = BitVec.ofNat 64 (rest.length + 1) →
      rb.x20 = ptr →
      (∀ rb' : MachineRegs,
        rb'.x0 = (if (Utf8Pure.utf8Fold st (b :: rest) == 0#8 &&
            !(b :: rest).contains 0#8) then 1#64 else 0#64) →
        (ptsTo ptr dq (b :: rest) ∗ R) ⊢ Q rb') →
      let sp' := rb0.sp - 0x20#64
      Reaches onExit (pl.atomAddr frc_utf8_valid_cstrAtom.id + 0x1c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' 0 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsTo ptr dq (b :: rest) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 32 ∗ Q rb') := by
  intro rest
  induction rest with
  | nil =>
    intro b st ptr rb R Q _len hf hx0 hx19 hx20 hpost sp'
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub32_aligned16 hsp0 hsp_bound
    let rb1 : MachineRegs :=
      { rb with
        x0 := st.zeroExtend 64, x19 := 1#64, x20 := ptr,
        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
        x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := sp', sp := sp' }
    have hrb : rb = rb1 := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20,
        hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
        hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
      rfl
    have hf' : Utf8FramePreserved rb0 rb1 := hrb ▸ hf
    rw [hrb]
    dsimp only [rb1]
    sym_step
    sym_branch hnul
    · -- b = 0#8: jump to +0x44, return 0#64
      have hb_zero : b = 0#8 := by
        rw [zext64_beq_zero, beq_iff_eq] at hnul
        exact hnul
      subst hb_zero
      sym_steps 5
      simp only [sp', BitVec.sub_add_cancel]
      sym_stack_free
      have hd8 : rb1.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hf'.d8_eq
      have hd9 : rb1.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hf'.d9_eq
      have hd10 : rb1.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hf'.d10_eq
      have hd11 : rb1.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hf'.d11_eq
      have hd12 : rb1.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hf'.d12_eq
      have hd13 : rb1.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hf'.d13_eq
      have hd14 : rb1.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hf'.d14_eq
      have hd15 : rb1.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hf'.d15_eq
      sym_ret
      have hres :
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitVec.truncate 32 (st.zeroExtend 64 &&& 1095216660735#64) != 0#32) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else
                BitVec.zeroExtend 64
                  (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                      BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) =
          (if (Utf8Pure.utf8Fold st [0#8] == 0#8 && ![0#8].contains 0#8) then 1#64 else 0#64) := by
        rw [csel_ne_zero_wzr, utf8ValidCstr_goal_of_nul]
        rfl
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (hpost _ hres)
      sep_cancel
    · -- b ≠ 0#8: call frc_utf8_step
      have hb_ne : b ≠ 0#8 := by
        rw [zext64_beq_zero, beq_eq_false_iff_ne] at hnul
        exact hnul
      sym_call hstep
      apply Reaches.assert_pure
        (φ := rb_ret.x0 = (Utf8Pure.utf8Step st b).zeroExtend 64)
        (by
          rw [zext64_truncate8, zext64_truncate8]
          sep_cancel)
      intro hx0_ret
      rw [hx0_ret]
      let st' := Utf8Pure.utf8Step st b
      rw [show Utf8Pure.utf8Step st b = st' from rfl]
      sym_steps 2
      rw [zext64_and_tst_ff, zext32_zeroExtend64]
      sym_branch hrej
      · -- st' = 8#8: jump to +0x44, return 0#64
        have hst'_eq : st' = 8#8 := by
          have h8 : BitVec.truncate 32 8#64 = (8#8 : BitVec 8).zeroExtend 32 := rfl
          rw [h8, zext32_eq_iff, beq_iff_eq] at hrej
          exact hrej
        sym_steps 5
        simp only [sp', BitVec.sub_add_cancel]
        sym_stack_free
        have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
          hcs.d8_eq.trans hf'.d8_eq
        have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
          hcs.d9_eq.trans hf'.d9_eq
        have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
          hcs.d10_eq.trans hf'.d10_eq
        have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
          hcs.d11_eq.trans hf'.d11_eq
        have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
          hcs.d12_eq.trans hf'.d12_eq
        have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
          hcs.d13_eq.trans hf'.d13_eq
        have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
          hcs.d14_eq.trans hf'.d14_eq
        have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
          hcs.d15_eq.trans hf'.d15_eq
        sym_ret
        have hres :
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (if (BitVec.truncate 32 (st'.zeroExtend 64 &&& 1095216660735#64) != 0#32) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) =
            (if (Utf8Pure.utf8Fold st [b] == 0#8 && ![b].contains 0#8) then 1#64 else 0#64) := by
          rw [csel_ne_zero_wzr, Utf8Pure.utf8Fold_cons]
          change (0#64 : BitVec 64) =
            (if (Utf8Pure.utf8Fold st' [] == 0#8 && ![b].contains 0#8) then 1#64 else 0#64)
          rw [hst'_eq, utf8ValidCstr_goal_of_reject]
          rfl
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (hpost _ hres)
        sep_cancel
      · -- st' ≠ 8#8, x19 - 1 = 0: exit loop at +0x3c, w8 = 1, csel
        sym_step
        sym_branch hloop
        sym_steps 6
        simp only [sp', BitVec.sub_add_cancel]
        sym_stack_free
        have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
          hcs.d8_eq.trans hf'.d8_eq
        have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
          hcs.d9_eq.trans hf'.d9_eq
        have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
          hcs.d10_eq.trans hf'.d10_eq
        have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
          hcs.d11_eq.trans hf'.d11_eq
        have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
          hcs.d12_eq.trans hf'.d12_eq
        have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
          hcs.d13_eq.trans hf'.d13_eq
        have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
          hcs.d14_eq.trans hf'.d14_eq
        have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
          hcs.d15_eq.trans hf'.d15_eq
        sym_ret
        have hres :
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (if (BitVec.truncate 32 (st'.zeroExtend 64 &&& 1095216660735#64) != 0#32) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else 1#64)) =
            (if (Utf8Pure.utf8Fold st [b] == 0#8 && ![b].contains 0#8) then 1#64 else 0#64) := by
          rw [zext64_and_tst_ff, csel_ne_zero_one, contains_zero_cons_of_ne hb_ne]
          simp [Utf8Pure.utf8Fold_cons, Utf8Pure.utf8Fold_nil, st']
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (hpost _ hres)
        sep_cancel
  | cons b' rest' ih =>
    intro b st ptr rb R Q hlen hf hx0 hx19 hx20 hpost sp'
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub32_aligned16 hsp0 hsp_bound
    have hlen' : rest'.length + 1 < 2 ^ 64 := by
      simp only [List.length_cons] at hlen; omega
    have hsplit : ptsTo ptr dq (b :: b' :: rest') =
        (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq (b' :: rest')) :=
      ptsTo_cons_eq ptr dq b (b' :: rest') (by omega)
    let rb1 : MachineRegs :=
      { rb with
        x0 := st.zeroExtend 64, x19 := BitVec.ofNat 64 ((b' :: rest').length + 1), x20 := ptr,
        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
        x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := sp', sp := sp' }
    have hrb : rb = rb1 := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20,
        hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
        hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
    have hf' : Utf8FramePreserved rb0 rb1 := hrb ▸ hf
    rw [hrb, hsplit]
    dsimp only [rb1]
    sym_step
    sym_branch hnul
    · -- b = 0#8: jump to +0x44, return 0#64
      have hb_zero : b = 0#8 := by
        rw [zext64_beq_zero, beq_iff_eq] at hnul
        exact hnul
      subst hb_zero
      sym_steps 5
      simp only [sp', BitVec.sub_add_cancel]
      sym_stack_free
      have hd8 : rb1.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hf'.d8_eq
      have hd9 : rb1.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hf'.d9_eq
      have hd10 : rb1.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hf'.d10_eq
      have hd11 : rb1.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hf'.d11_eq
      have hd12 : rb1.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hf'.d12_eq
      have hd13 : rb1.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hf'.d13_eq
      have hd14 : rb1.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hf'.d14_eq
      have hd15 : rb1.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hf'.d15_eq
      sym_ret
      have hres :
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitVec.truncate 32 (st.zeroExtend 64 &&& 1095216660735#64) != 0#32) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else
                BitVec.zeroExtend 64
                  (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                      BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) =
          (if (Utf8Pure.utf8Fold st (0#8 :: b' :: rest') == 0#8 &&
              !(0#8 :: b' :: rest').contains 0#8) then 1#64 else 0#64) := by
        rw [csel_ne_zero_wzr, utf8ValidCstr_goal_of_nul]
        rfl
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (hpost _ hres)
      rw [hsplit]
      sep_cancel
    · -- b ≠ 0#8: call frc_utf8_step
      have hb_ne : b ≠ 0#8 := by
        rw [zext64_beq_zero, beq_eq_false_iff_ne] at hnul
        exact hnul
      sym_call hstep
      apply Reaches.assert_pure
        (φ := rb_ret.x0 = (Utf8Pure.utf8Step st b).zeroExtend 64)
        (by
          rw [zext64_truncate8, zext64_truncate8]
          sep_cancel)
      intro hx0_ret
      rw [hx0_ret]
      let st' := Utf8Pure.utf8Step st b
      rw [show Utf8Pure.utf8Step st b = st' from rfl]
      sym_steps 2
      rw [zext64_and_tst_ff, zext32_zeroExtend64]
      sym_branch hrej
      · -- st' = 8#8: jump to +0x44, return 0#64
        have hst'_eq : st' = 8#8 := by
          have h8 : BitVec.truncate 32 8#64 = (8#8 : BitVec 8).zeroExtend 32 := rfl
          rw [h8, zext32_eq_iff, beq_iff_eq] at hrej
          exact hrej
        sym_steps 5
        simp only [sp', BitVec.sub_add_cancel]
        sym_stack_free
        have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
          hcs.d8_eq.trans hf'.d8_eq
        have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
          hcs.d9_eq.trans hf'.d9_eq
        have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
          hcs.d10_eq.trans hf'.d10_eq
        have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
          hcs.d11_eq.trans hf'.d11_eq
        have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
          hcs.d12_eq.trans hf'.d12_eq
        have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
          hcs.d13_eq.trans hf'.d13_eq
        have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
          hcs.d14_eq.trans hf'.d14_eq
        have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
          hcs.d15_eq.trans hf'.d15_eq
        sym_ret
        have hres :
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (if (BitVec.truncate 32 (st'.zeroExtend 64 &&& 1095216660735#64) != 0#32) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) =
            (if (Utf8Pure.utf8Fold st (b :: b' :: rest') == 0#8 &&
                !(b :: b' :: rest').contains 0#8) then 1#64 else 0#64) := by
          rw [csel_ne_zero_wzr, Utf8Pure.utf8Fold_cons]
          change (0#64 : BitVec 64) =
            (if (Utf8Pure.utf8Fold st' (b' :: rest') == 0#8 &&
                !(b :: b' :: rest').contains 0#8) then 1#64 else 0#64)
          rw [hst'_eq, utf8ValidCstr_goal_of_reject]
          rfl
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (hpost _ hres)
        rw [hsplit]
        sep_cancel
      · -- st' ≠ 8#8, x19 - 1 ≠ 0: branch back to +0x1c
        sym_step
        rw [ofNat64_sub1_eq (rest'.length + 1)]
        sym_branch hloop
        · apply with_cur_regs; intro rb_cur
          refine Reaches.mono_pre (by sep_cancel)
            (ih b' st' (ptr + 1#64) rb_cur (ptsTo ptr dq [b] ∗ R) Q hlen'
              (utf8_frame_after_call hf' hcs) rfl rfl rfl fun rb' hx0' => ?_)
          have hrecomb :
              (ptsTo (ptr + 1#64) dq (b' :: rest') ∗ (ptsTo ptr dq [b] ∗ R)) ⊢
              (ptsTo ptr dq (b :: b' :: rest') ∗ R) := by
            rw [hsplit]; sep_perm
          have hx0_eq :
              rb'.x0 = (if (Utf8Pure.utf8Fold st (b :: b' :: rest') == 0#8 &&
                  !(b :: b' :: rest').contains 0#8) then 1#64 else 0#64) := by
            rw [Utf8Pure.utf8Fold_cons, contains_zero_cons_of_ne hb_ne]
            exact hx0'
          exact Entails.trans hrecomb (hpost rb' hx0_eq)
        · exact absurd (ofNat64_add2_ne_one (by simpa [List.length_cons] using hlen))
            (by simp [hloop])

/-- `frc_utf8_valid_cstrAtom` satisfies `frcUtf8ValidCstrSpec` (`stackNeed = 32`). -/
public theorem frc_utf8_valid_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded frc_utf8_valid_cstrAtom pl)
    (hstep : AbiCallOk onExit (pl.symAddr "frc_utf8_step") ctx frcUtf8StepSpec)
    (hven : pl.veneerAt frc_utf8_valid_cstrAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr frc_utf8_valid_cstrAtom.id) ctx (frcUtf8ValidCstrSpec dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcUtf8ValidCstrSpec]
  apply Reaches.assert_pure
    (φ := rb0.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hx1, hlen⟩
  cases bs with
  | nil =>
    have hx1_zero : rb0.x1 = 0#64 := hx1
    sym_branch hz
    · -- cbz x1 taken: +0x5c `mov w0, #1; ret`
      sym_step
      sym_ret
    · simp [hx1_zero] at hz
  | cons b rest =>
    have hnz : (rb0.x1 == 0#64) = false := by
      rw [hx1, beq_eq_false_iff_ne]
      intro h
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at hnat
      simp only [List.length_cons, BitVec.toNat_ofNat] at hnat
      omega
    sym_branch hz
    sym_stack_alloc 32
    sym_steps 6
    apply with_cur_regs; intro rb_cur
    have hsp_bound : 32 ≤ rb0.sp.toNat := by omega
    have hlen' : rest.length + 1 < 2 ^ 64 := by simpa [List.length_cons] using hlen
    have hf0 : Utf8FramePreserved rb0 rb_cur :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre (by sep_cancel)
      (utf8ValidCstr_loop_at_0x1c hcode hstep hven dq rb0 hsp0 hsp_bound
        rest b 0#8 rb0.x0 rb_cur emp
        (fun rb' => ⌜rb'.x0 = if Utf8Pure.utf8ValidCstr (b :: rest) then 1#64 else 0#64⌝ ∗
          ptsTo rb0.x0 dq (b :: rest))
        hlen' hf0 rfl hx1 rfl fun rb' hx0' => ?_)
    exact Entails.trans (by sep_perm)
      (pure_sepConj_intro_left hx0' Entails.rfl)

/-! ## 5. `FrcUtf8Placement`, `FrcUtf8Ctx`, & `@[fn_spec]` Symbol-Addressed Wrappers -/

/-- Pure symbol-resolution and veneer-absence side conditions for the UTF-8 validator functions
    in `libfrc_cli_runtime.a`. Every field defaults to `by decide`. -/
public structure FrcUtf8Placement (pl : LinkPlacement) : Prop where
  sym_step : pl.symAddr "frc_utf8_step" = pl.atomAddr frc_utf8_stepAtom.id := by decide
  sym_valid : pl.symAddr "frc_utf8_valid" = pl.atomAddr frc_utf8_validAtom.id := by decide
  sym_valid_cstr :
    pl.symAddr "frc_utf8_valid_cstr" = pl.atomAddr frc_utf8_valid_cstrAtom.id := by decide
  ven_valid_step : pl.veneerAt frc_utf8_validAtom.id 0x20 = none := by decide
  ven_valid_cstr_step : pl.veneerAt frc_utf8_valid_cstrAtom.id 0x24 = none := by decide

/-- Persistent loaded-code context for `frc_utf8_step`, `frc_utf8_valid`, and
    `frc_utf8_valid_cstr`. -/
@[expose] public def FrcUtf8Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_utf8_stepAtom pl ∗
  CodeAtomLoaded frc_utf8_validAtom pl ∗
  CodeAtomLoaded frc_utf8_valid_cstrAtom pl

public instance instSepPersistentFrcUtf8Ctx (pl : LinkPlacement) :
    SepPersistent (FrcUtf8Ctx pl) := by
  unfold FrcUtf8Ctx
  infer_instance

@[fn_spec "frc_utf8_step"]
public theorem frc_utf8_step_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FrcUtf8Placement pl) :
    AbiCallOk onExit (pl.symAddr "frc_utf8_step") (FrcUtf8Ctx pl) frcUtf8StepSpec := by
  rw [hpl.sym_step]
  exact AbiCallOk.mono_ctx (by unfold FrcUtf8Ctx; sep_cancel)
    (frc_utf8_step_atom_ok onExit pl)

@[fn_spec "frc_utf8_valid"]
public theorem frc_utf8_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs : List (BitVec 8)) (hpl : FrcUtf8Placement pl) :
    AbiCallOk onExit (pl.symAddr "frc_utf8_valid") (FrcUtf8Ctx pl) (frcUtf8ValidSpec dq bs) := by
  rw [hpl.sym_valid]
  exact frc_utf8_valid_atom_ok dq bs
    (by unfold FrcUtf8Ctx; sep_cancel)
    (frc_utf8_step_sym_ok hpl)
    hpl.ven_valid_step

@[fn_spec "frc_utf8_valid_cstr"]
public theorem frc_utf8_valid_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs : List (BitVec 8)) (hpl : FrcUtf8Placement pl) :
    AbiCallOk onExit (pl.symAddr "frc_utf8_valid_cstr") (FrcUtf8Ctx pl)
      (frcUtf8ValidCstrSpec dq bs) := by
  rw [hpl.sym_valid_cstr]
  exact frc_utf8_valid_cstr_atom_ok dq bs
    (by unfold FrcUtf8Ctx; sep_cancel)
    (frc_utf8_step_sym_ok hpl)
    hpl.ven_valid_cstr_step

end VerifiedLibraries.FrcCli
