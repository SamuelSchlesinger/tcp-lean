/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Builtins.Common
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `__aarch64_cas4_acq` Proof (`VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq`)

Verifies `aarch64_cas4_acqAtom` (`48` B) against `aarch64Cas4AcqSpec`:
- Reads `[lseAddr]` (`__aarch64_have_lse_atomics`) for any byte `lseFlag : BitVec 8` and `dqLse : Dfrac`.
- On LSE (`lseFlag ≠ 0#8`), executes `casa w0, w1, [x2]` and `ret`.
- On LL/SC (`lseFlag = 0#8`), executes the `ldaxr` / `cmp` / `stxr` retry loop by induction on
  `exclFuel k` (`Reaches.intro_exclFuel`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Contract for `__aarch64_cas4_acq(expected : w0, desired : w1, ptr : x2)`:
    atomically compares 32-bit `[x2]` against `w0`, storing `w1` if equal, returning the
    zero-extended previous 32-bit value in `x0`, and preserving `x1..x15` and `x18`. -/
def aarch64Cas4AcqSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x2 .full (if old0 == rb.x0.truncate 32 then rb.x1.truncate 32 else old0)

#derive_abi_frames aarch64Cas4AcqSpec

private theorem cas4_acq_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 4 = 0 →
      rb.x16.truncate 32 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas4_acqAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas4_acqAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes32 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes32 (if old0 == expected then rb.x1.truncate 32 else old0)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      sym_stxr _hk
      · rw [heq]
        simp only [↓reduceIte]
        sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · sym_step
        rw [Nat.add_sub_cancel]
        norm_regs
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas4_acqAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState old0 (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes32 old0) ∗
              exclFuel k)
            (by sep_perm) (ih _ halign hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left
              (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    (Entails.refl _)))))

/-- `aarch64_cas4_acqAtom` satisfies `aarch64Cas4AcqSpec`. -/
theorem aarch64_cas4_acq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas4_acqAtom.id)
      (CodeAtomLoaded aarch64_cas4_acqAtom pl)
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas4AcqSpec, ptsToU8, ptsToU32]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 4 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas4_acqAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes32 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))
    have hx16 : x16Val.truncate 32 = rb.x0.truncate 32 := by
      dsimp only [x16Val]
      apply BitVec.eq_of_toNat_eq
      simp
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas4_acqAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes32 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas4_acq_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 32) k
          { rb with x16 := x16Val } halign hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        (if old0.zeroExtend 64 == (rb.x0.truncate 32).zeroExtend 64 then
          leBytes32 (rb.x1.truncate 32)
        else leBytes32 old0) =
        leBytes32 (if old0 == rb.x0.truncate 32 then rb.x1.truncate 32 else old0) := by
      have hbeq : (old0.zeroExtend 64 == (rb.x0.truncate 32).zeroExtend 64) =
          (old0 == rb.x0.truncate 32) := by
        cases h : (old0 == rb.x0.truncate 32)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          intro heq
          apply h
          have ht := congrArg (BitVec.truncate 32) heq
          have hl : (old0.zeroExtend 64).truncate 32 = old0 := by
            apply BitVec.eq_of_toNat_eq; simp
          have hr : ((rb.x0.truncate 32).zeroExtend 64).truncate 32 = rb.x0.truncate 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          rwa [hl, hr] at ht
        · simp only [beq_iff_eq] at h ⊢
          rw [h]
      rw [hbeq]
      cases (old0 == rb.x0.truncate 32) <;> rfl
    rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas4_acq"]
theorem aarch64_cas4_acq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq")
      (CodeAtomLoaded aarch64_cas4_acqAtom pl)
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas4_acq_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end
