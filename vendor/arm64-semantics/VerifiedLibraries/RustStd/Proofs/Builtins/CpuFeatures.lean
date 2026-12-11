/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor

/-!
# AArch64 CPU Feature Constructors (`VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeatures`)

Verifies the `compiler_builtins` startup CPU-feature detection `.init_array` routines:
1. `init_have_lse_atomicsAtom` (`@[fn_spec "init_have_lse_atomics"]`, `.init_array[0]`):
   queries `getauxval(AT_HWCAP = 16)` and stores bit 8 (`HWCAP_ATOMICS`) into
   `__aarch64_have_lse_atomics` (`aarch64_have_lse_atomicsAtom`).
2. `init_cpu_featuresAtom` (`@[fn_spec "__init_cpu_features"]`, `.init_array[2]`):
   fast-returns if `__aarch64_cpu_features ≠ 0`, otherwise queries `AT_HWCAP` (`16`) and
   `AT_HWCAP2` (`26`) via `getauxval` and invokes `__init_cpu_features_constructor.isra.0`
   (verified in `VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `init_have_lse_atomics` -/

/-- Compute the 1-byte LSE flag stored into `__aarch64_have_lse_atomics` from `AT_HWCAP`
    (`ubfx w0, w0, #8, #1`). -/
def lseFlagOfHwcap (hwcap : BitVec 64) : BitVec 8 :=
  (((hwcap.truncate 32) >>> 8) &&& 1#32).truncate 8

/-- Contract for `init_have_lse_atomics()`: queries `getauxval(16)` and writes `lseFlagOfHwcap`
    into `lseAddr` (`__aarch64_have_lse_atomics`). -/
def initHaveLseAtomicsSpec (lseAddr libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU8 lseAddr .full prevLse
  post := fun _ _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU8 lseAddr .full (lseFlagOfHwcap (lookupAuxvFirst pairs 16#64))

#derive_abi_frames initHaveLseAtomicsSpec

/-- `init_have_lse_atomicsAtom` satisfies `initHaveLseAtomicsSpec`. -/
theorem init_have_lse_atomics_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none) :
    AbiCallOk onExit (pl.atomAddr init_have_lse_atomicsAtom.id)
      (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx)
      (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevLse) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initHaveLseAtomicsSpec, ptsToU8]
  apply Reaches.mono_pre (P' :=
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ((CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx) ∗
      regsOwn rb ∗
      StackBelow rb.sp 48 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn ∗
      ptsTo (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full [prevLse]))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨_hnz, _hbnd⟩
  sym_stack_alloc 16
  sym_steps 2
  have hcall : AbiCallOk onExit (pl.symAddr "getauxval")
      (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx)
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) hgetauxval
  sym_call hcall
  apply Reaches.assert_pure (φ := rb_ret.x0 = lookupAuxvFirst pairs 16#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps 4
  have hubfx :
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 (lookupAuxvFirst pairs 16#64)) >>> 8) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)))).truncate 8 =
      lseFlagOfHwcap (lookupAuxvFirst pairs 16#64) := by
    unfold lseFlagOfHwcap
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_and]
    have hmod : (lookupAuxvFirst pairs 16#64).toNat % 4294967296 % 18446744073709551616 =
        (lookupAuxvFirst pairs 16#64).toNat % 4294967296 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  rw [hubfx]
  sym_stack_free
  sym_ret

@[fn_spec "init_have_lse_atomics"]
theorem init_have_lse_atomics_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8)
    (hsym : pl.symAddr "init_have_lse_atomics" = pl.atomAddr init_have_lse_atomicsAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none) :
    AbiCallOk onExit (pl.symAddr "init_have_lse_atomics")
      (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx)
      (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevLse) := by
  rw [hsym]
  exact init_have_lse_atomics_atom_ok onExit pl calleeCtx libcAddr auxvPtr dqLibc dqAuxv pairs
    prevLse hgetauxval hven

/-! ## 2. `__init_cpu_features` -/

/-- Contract for `__init_cpu_features()` (`.init_array[2]`): ensures `__aarch64_cpu_features` holds
    a non-zero bitmask (`featVal ≠ 0#64`), leaving `libc.auxv`, `pairs`, and `ErrnoOwn` intact. -/
def initCpuFeaturesSpec (featAddr libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64) : AbiSpec where
  stackNeed := 112
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU64 featAddr .full prevFeat
  post := fun _ _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal

#derive_abi_frames initCpuFeaturesSpec

/-- `init_cpu_featuresAtom` satisfies `initCpuFeaturesSpec`. -/
theorem init_cpu_features_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none)
    (hven_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none)
    (hven_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none) :
    AbiCallOk onExit (pl.atomAddr init_cpu_featuresAtom.id)
      (CodeAtomLoaded init_cpu_featuresAtom pl ∗
        CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        calleeCtx)
      (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevFeat) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initCpuFeaturesSpec]
  apply Reaches.mono_pre (P' :=
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ((CodeAtomLoaded init_cpu_featuresAtom pl ∗
        CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        calleeCtx) ∗
      regsOwn rb ∗
      StackBelow rb.sp 112 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn ∗
      ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat)))
  · dsimp only [ptsToU64]; sep_perm
  apply Reaches.pure_left
  rintro ⟨_hnz, _hbnd⟩
  sym_steps 3
  sym_branch hfeat0
  · -- Taken (`prevFeat == 0#64`): query `AT_HWCAP` (16), `AT_HWCAP2` (26), call constructor
    sym_stack_alloc 48
    sym_steps 2
    have hcall_aux : AbiCallOk onExit (pl.symAddr "getauxval")
        (CodeAtomLoaded init_cpu_featuresAtom pl ∗
          CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
          calleeCtx)
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) :=
      AbiCallOk.mono_ctx
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
        hgetauxval
    have hcall_ctor : ∀ hwcap2 : BitVec 64, AbiCallOk onExit
        (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
        (CodeAtomLoaded init_cpu_featuresAtom pl ∗
          CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
          calleeCtx)
        { stackNeed := 64
          pre := fun rb_c =>
            ptsTo rb_c.x1 .full (leBytes64 hwcap2) ∗
            ptsTo (pl.atomAddr aarch64_cpu_featuresAtom.id) .full (leBytes64 prevFeat)
          post := fun rb_c _ =>
            ptsTo rb_c.x1 .full (leBytes64 hwcap2) ∗
            ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗
              ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featVal } :=
      fun hwcap2 => AbiCallOk.mono_ctx
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
        (init_cpu_features_constructor_atom_ok onExit pl .full hwcap2 prevFeat)
    sym_call hcall_aux
    sym_steps 2
    sym_call hcall_aux
    sym_steps 6
    have haddr40 : rb.sp - 48#64 + 16#64 + 24#64 = rb.sp - 48#64 + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [haddr40]
    sym_call (hcall_ctor rb_ret.x0)
    sym_steps 1
    sym_stack_free
    sym_ret
  · -- Fallthrough (`prevFeat ≠ 0#64`): immediate `ret`
    have hne : prevFeat ≠ 0#64 := by
      simpa [beq_eq_false_iff_ne] using hfeat0
    sep_rw [ctor_feat_intro (pl.atomAddr aarch64_cpu_featuresAtom.id) prevFeat hne]
    sym_ret

@[fn_spec "__init_cpu_features"]
theorem init_cpu_features_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64)
    (hsym : pl.symAddr "__init_cpu_features" = pl.atomAddr init_cpu_featuresAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none)
    (hven_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none)
    (hven_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none) :
    AbiCallOk onExit (pl.symAddr "__init_cpu_features")
      (CodeAtomLoaded init_cpu_featuresAtom pl ∗
        CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        calleeCtx)
      (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevFeat) := by
  rw [hsym]
  exact init_cpu_features_atom_ok onExit pl calleeCtx libcAddr auxvPtr dqLibc dqAuxv pairs
    prevFeat hgetauxval hven_aux1 hven_aux2 hven_ctor

end VerifiedLibraries.RustStd
end
