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
# `__aarch64_swp4_rel` Proof (`VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel`)

Verifies `aarch64_swp4_relAtom` (`40` B) against `aarch64Swp4RelSpec`:
- Reads `[lseAddr]` (`__aarch64_have_lse_atomics`) for any byte `lseFlag : BitVec 8` and `dqLse : Dfrac`.
- On LSE (`lseFlag ≠ 0#8`), executes `swpl w0, w0, [x1]` and `ret`.
- On LL/SC (`lseFlag = 0#8`), executes the `ldxr` / `stlxr` retry loop by induction on
  `exclFuel k` (`Reaches.intro_exclFuel`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Contract for `__aarch64_swp4_rel(desired : w0, ptr : x1)`:
    atomically swaps 32-bit `[x1]` with `w0`, returning the zero-extended previous 32-bit value
    in `x0`, and preserving `x1..x15` and `x18`. -/
def aarch64Swp4RelSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full (rb.x0.truncate 32)

#derive_abi_frames aarch64Swp4RelSpec

private theorem swp4_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 desired : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 4 = 0 →
      rb.x16.truncate 32 = desired →
      Reaches onExit (pl.atomAddr aarch64_swp4_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_swp4_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes32 desired))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 1
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 1
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_swp4_relAtom pl ∗
            regsOwn { rb with x0 := old0.zeroExtend 64,
                              x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes32 old0) ∗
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

/-- `aarch64_swp4_relAtom` satisfies `aarch64Swp4RelSpec`. -/
theorem aarch64_swp4_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr aarch64_swp4_relAtom.id)
      (CodeAtomLoaded aarch64_swp4_relAtom pl)
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Swp4RelSpec, ptsToU8, ptsToU32]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 4 = 0⌝ ∗
    (CodeAtomLoaded aarch64_swp4_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes32 old0)))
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
        (P' := CodeAtomLoaded aarch64_swp4_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗
          exclFuel k)
        (by sep_perm)
        (swp4_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 32) k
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
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_swp4_rel"]
theorem aarch64_swp4_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel")
      (CodeAtomLoaded aarch64_swp4_relAtom pl)
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_swp4_rel_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end
