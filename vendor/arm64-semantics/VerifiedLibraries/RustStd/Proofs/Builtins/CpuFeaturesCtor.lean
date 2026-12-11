/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `__init_cpu_features_constructor.isra.0` (`VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor`)

Verifies `init_cpu_features_constructor_isra_0Atom`
(`@[fn_spec "__init_cpu_features_constructor.isra.0"]`), which populates
`__aarch64_cpu_features` (`aarch64_cpu_featuresAtom`) with bit 63 set (`≠ 0#64`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Contract for `__init_cpu_features_constructor.isra.0(hwcap_flagged : x0, hwcap2_ptr : x1)`:
    reads `[x1]` (when bit 62 of `x0` is set) and stores a non-zero CPU feature bitmask (bit 63 set)
    into `featAddr` (`__aarch64_cpu_features`). -/
def initCpuFeaturesConstructorSpec (featAddr : BitVec 64) (dqArg : Dfrac)
    (hwcap2 prevFeat : BitVec 64) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ptsToU64 rb.x1 dqArg hwcap2 ∗
    ptsToU64 featAddr .full prevFeat
  post := fun rb _ =>
    ptsToU64 rb.x1 dqArg hwcap2 ∗
    ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal

#derive_abi_frames initCpuFeaturesConstructorSpec

theorem or_bit63_ne_zero (v : BitVec 64) :
    (v ||| 0x8000000000000000#64) ≠ 0#64 := by
  intro h
  have h63 := congrArg (fun x => x.getLsbD 63) h
  simp at h63

theorem ctor_feat_intro (featAddr featVal : BitVec 64) (hne : featVal ≠ 0#64) :
    ptsTo featAddr .full (leBytes64 featVal) ⊢
      ∃ₛ v : BitVec 64, ⌜v ≠ 0#64⌝ ∗ ptsToU64 featAddr .full v := by
  refine Entails.trans ?_
    (sepExists_intro (fun v => ⌜v ≠ 0#64⌝ ∗ ptsToU64 featAddr .full v) featVal)
  dsimp only [ptsToU64]
  exact pure_sepConj_intro_left hne (Entails.refl _)

private def CtorSavedFrame (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
  ptsTo (rb.sp - 64#64 + 16#64) .full (leBytes64 rb.x21 ++ leBytes64 rb.x22) ∗
  ptsTo (rb.sp - 64#64 + 16#64 + 16#64) .full (leBytes64 rb.x23 ++ leBytes64 rb.x24) ∗
  ptsTo (rb.sp - 64#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x30)

private def CtorHighSaved (rb rb_cur : MachineRegs) : Prop :=
  rb_cur.sp = rb.sp - 64#64 ∧
  rb_cur.x26 = rb.x26 ∧ rb_cur.x27 = rb.x27 ∧ rb_cur.x28 = rb.x28 ∧ rb_cur.x29 = rb.x29 ∧
  rb_cur.simd = rb.simd

private theorem ctor_gen_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Code Rest : SepProp} {Q : BitVec 64 → SepProp} {rb rb0 : MachineRegs}
    (hhi0 : CtorHighSaved rb rb0)
    (h : ∀ rb_cur : MachineRegs, CtorHighSaved rb rb_cur →
      Reaches onExit pc (Code ∗ regsOwn rb_cur ∗ Rest) Q) :
    Reaches onExit pc (Code ∗ regsOwn rb0 ∗ Rest) Q :=
  h rb0 hhi0

private theorem ctor_gen_regs_x3 {onExit : ProcessOutcome → Prop} {pc x3v : BitVec 64}
    {Code Rest : SepProp} {Q : BitVec 64 → SepProp} {rb rb0 : MachineRegs}
    (hx3_0 : rb0.x3 = x3v) (hhi0 : CtorHighSaved rb rb0)
    (h : ∀ rb_cur : MachineRegs, rb_cur.x3 = x3v → CtorHighSaved rb rb_cur →
      Reaches onExit pc (Code ∗ regsOwn rb_cur ∗ Rest) Q) :
    Reaches onExit pc (Code ∗ regsOwn rb0 ∗ Rest) Q :=
  h rb0 hx3_0 hhi0

private theorem ctor_from_21c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (rb_cur : MachineRegs)
    (hx3 : rb_cur.x3 = pl.atomAddr aarch64_cpu_featuresAtom.id)
    (hhi : CtorHighSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id + 0x21c#64)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn rb_cur ∗
        CtorSavedFrame rb ∗
        StackBelow (rb.sp - 64#64) 0 ∗
        ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
        ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 64 ∗
          (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
            dqArg hwcap2 prevFeat).post rb rb') := by
  have _ := hsp
  have _ := hsp_bound
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 7; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  rcases hhi with ⟨hsp_cur, hx26, hx27, hx28, hx29, hsimd⟩
  dsimp only [CtorSavedFrame, initCpuFeaturesConstructorSpec]
  -- Step +0x288: `orr x1, x1, #0x8000000000000000`
  sym_steps 1
  -- Step +0x28c..+0x29c: `str x1, [x3]` and 4 `ldp`s restoring `x19..x25, x30, sp`
  rw [hx3, hsp_cur]
  sym_steps 5
  have hread16 : ∀ a b : BitVec 64,
      AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
    fun _ _ => rfl
  simp only [hread16, word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
  sym_stack_free
  rw [hx26, hx27, hx28, hx29, hsimd]
  sep_rw [ctor_feat_intro (pl.atomAddr aarch64_cpu_featuresAtom.id)
    (rb_cur.x1 ||| 0x8000000000000000#64) (or_bit63_ne_zero rb_cur.x1)]
  sym_ret

private theorem ctor_from_198 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (rb_cur : MachineRegs)
    (hx3 : rb_cur.x3 = pl.atomAddr aarch64_cpu_featuresAtom.id)
    (hhi : CtorHighSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id + 0x198#64)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn rb_cur ∗
        CtorSavedFrame rb ∗
        StackBelow (rb.sp - 64#64) 0 ∗
        ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
        ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 64 ∗
          (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
            dqArg hwcap2 prevFeat).post rb rb') := by
  sym_steps 11; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 11; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 11; norm_regs
  exact ctor_from_21c rb hsp hsp_bound dqArg hwcap2 prevFeat _ hx3
    ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩

private theorem ctor_from_11c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (rb_cur : MachineRegs)
    (hx3 : rb_cur.x3 = pl.atomAddr aarch64_cpu_featuresAtom.id)
    (hhi : CtorHighSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id + 0x11c#64)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn rb_cur ∗
        CtorSavedFrame rb ∗
        StackBelow (rb.sp - 64#64) 0 ∗
        ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
        ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 64 ∗
          (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
            dqArg hwcap2 prevFeat).post rb rb') := by
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 11; norm_regs
  exact ctor_from_198 rb hsp hsp_bound dqArg hwcap2 prevFeat _ hx3
    ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩

private theorem ctor_from_88 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (rb_cur : MachineRegs)
    (hhi : CtorHighSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id + 0x88#64)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn rb_cur ∗
        CtorSavedFrame rb ∗
        StackBelow (rb.sp - 64#64) 0 ∗
        ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
        ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 64 ∗
          (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
            dqArg hwcap2 prevFeat).post rb rb') := by
  sym_steps 8; norm_regs
  have hx3_init :
      Add.add (Obj.pageOf (pl.atomAddr aarch64_cpu_featuresAtom.id))
        (Obj.lo12Of (pl.atomAddr aarch64_cpu_featuresAtom.id)) =
      pl.atomAddr aarch64_cpu_featuresAtom.id :=
    AtomSep.Pure.pageOf_add_lo12Of _
  refine ctor_gen_regs_x3 hx3_init ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hhi hx3_init; intro rb_cur hx3 hhi
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 10; norm_regs
  refine ctor_gen_regs_x3 hx3 ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩ ?_
  clear rb_cur hx3 hhi; intro rb_cur hx3 hhi
  sym_steps 9; norm_regs
  exact ctor_from_11c rb hsp hsp_bound dqArg hwcap2 prevFeat _ hx3
    ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩

private theorem ctor_from_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (rb_cur : MachineRegs)
    (hhi : CtorHighSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id + 0x74#64)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn rb_cur ∗
        CtorSavedFrame rb ∗
        StackBelow (rb.sp - 64#64) 0 ∗
        ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
        ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 64 ∗
          (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
            dqArg hwcap2 prevFeat).post rb rb') := by
  sym_steps 2
  sym_branch _hb7
  · norm_regs
    exact ctor_from_88 rb hsp hsp_bound dqArg hwcap2 prevFeat _
      ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩
  · sym_steps 2
    norm_regs
    exact ctor_from_88 rb hsp hsp_bound dqArg hwcap2 prevFeat _
      ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩

/-- `init_cpu_features_constructor_isra_0Atom` satisfies `initCpuFeaturesConstructorSpec`. -/
theorem init_cpu_features_constructor_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl)
      (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        dqArg hwcap2 prevFeat) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initCpuFeaturesConstructorSpec, ptsToU64]
  sym_stack_alloc 64
  sym_steps 4
  sym_branch _hb62
  · -- Taken (`tbz x0, #0x3e` -> `+0x2a4`): clears `x4, x2, x6..x25, x30` and branches to `+0x74`
    sym_steps 12
    norm_regs
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn _ ∗
        (CtorSavedFrame rb ∗
          StackBelow (rb.sp - 64#64) 0 ∗
          ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
          ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat)))
      (by dsimp only [CtorSavedFrame]; sep_cancel) ?_
    refine ctor_gen_regs ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    intro rb_cur hhi
    sym_steps 12
    norm_regs
    exact ctor_from_74 rb hsp hsp_bound dqArg hwcap2 prevFeat _
      ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩
  · -- Fallthrough: loads `hwcap2` from `[rb.x1]` and extracts feature bits up to `+0x74`
    sym_steps 12
    norm_regs
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        regsOwn _ ∗
        (CtorSavedFrame rb ∗
          StackBelow (rb.sp - 64#64) 0 ∗
          ptsTo rb.x1 dqArg (leBytes64 hwcap2) ∗
          ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat)))
      (by dsimp only [CtorSavedFrame]; sep_cancel) ?_
    refine ctor_gen_regs ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    intro rb_cur hhi
    sym_steps 12
    norm_regs
    exact ctor_from_74 rb hsp hsp_bound dqArg hwcap2 prevFeat _
      ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2⟩

@[fn_spec "__init_cpu_features_constructor.isra.0"]
theorem init_cpu_features_constructor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (hsym : pl.symAddr "__init_cpu_features_constructor.isra.0" =
      pl.atomAddr init_cpu_features_constructor_isra_0Atom.id) :
    AbiCallOk onExit (pl.symAddr "__init_cpu_features_constructor.isra.0")
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl)
      (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        dqArg hwcap2 prevFeat) := by
  rw [hsym]
  exact init_cpu_features_constructor_atom_ok onExit pl dqArg hwcap2 prevFeat

end VerifiedLibraries.RustStd

end
