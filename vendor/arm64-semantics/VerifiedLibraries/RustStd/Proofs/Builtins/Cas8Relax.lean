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
# `__aarch64_cas8_relax` Proof (`VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Relax`)

Verifies `aarch64_cas8_relaxAtom` (`48` B) against `aarch64Cas8RelaxSpec`:
- Reads `[lseAddr]` (`__aarch64_have_lse_atomics`) for any byte `lseFlag : BitVec 8` and `dqLse : Dfrac`.
- On LSE (`lseFlag ≠ 0#8`), executes `cas x0, x1, [x2]` and `ret`.
- On LL/SC (`lseFlag = 0#8`), executes the `ldxr` / `cmp` / `stxr` retry loop by induction on
  `exclFuel k` (`Reaches.intro_exclFuel`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Contract for `__aarch64_cas8_relax(expected : x0, desired : x1, ptr : x2)`:
    atomically compares 64-bit `[x2]` against `x0`, storing `x1` if equal, returning the
    previous 64-bit value in `x0`, and preserving `x1..x15` and `x18`. -/
def aarch64Cas8RelaxSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x2 .full (if old0 == rb.x0 then rb.x1 else old0)

#derive_abi_frames aarch64Cas8RelaxSpec

private theorem cas8_relax_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 8 = 0 →
      rb.x16 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas8_relaxAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes64 (if old0 == expected then rb.x1 else old0)))) := by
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
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
              regsOwn { rb with x0 := old0,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState old0 rb.x16 } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes64 old0) ∗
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

/-- `aarch64_cas8_relaxAtom` satisfies `aarch64Cas8RelaxSpec`. -/
theorem aarch64_cas8_relax_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas8_relaxAtom.id)
      (CodeAtomLoaded aarch64_cas8_relaxAtom pl)
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas8RelaxSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas8_relax_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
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
        (if old0 == rb.x0 then leBytes64 rb.x1 else leBytes64 old0) =
        leBytes64 (if old0 == rb.x0 then rb.x1 else old0) := by
      cases (old0 == rb.x0) <;> rfl
    rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas8_relax"]
theorem aarch64_cas8_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_cas8_relax" = pl.atomAddr aarch64_cas8_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax")
      (CodeAtomLoaded aarch64_cas8_relaxAtom pl)
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas8_relax_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end
