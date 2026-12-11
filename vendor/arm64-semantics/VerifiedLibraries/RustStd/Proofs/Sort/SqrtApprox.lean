/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.DriftPure
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import VerifiedLibraries.RustStd.Generated.SqrtApproxDecomp

/-!
# `core::slice::sort::stable::drift::sqrt_approx` Proof (`VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox`)

Verifies `rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom`
(`44` B / `11` instructions, `stackNeed = 0`, zero memory accesses) against `Pure.sqrtApprox`,
and registers `@[fn_spec "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"]`
via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink VDec.V2
open VerifiedLibraries.RustStd.Generated.SqrtApproxDecomp

private abbrev sqrtApproxCallSpec : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun _ => emp)
    (post := fun x0 rx0 => ⌜rx0 = Pure.sqrtApprox x0⌝)

/-- AAPCS64 contract for `core::slice::sort::stable::drift::sqrt_approx(n: usize) -> usize`:
    zero stack need, zero memory accesses, returns `Pure.sqrtApprox rb.x0` in `x0`. -/
@[expose] def sqrtApproxSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = Pure.sqrtApprox rb.x0⌝

#derive_abi_frames sqrtApproxSpec

private theorem arm64_clz64_eq_clz_toNat (v : BitVec 64) :
    Arm64.countLeadingZeros v = v.clz.toNat := by
  have h : ∀ k, Arm64.countLeadingZeros.loop v (k + 1) = (BitVec.clzAuxRec v k).toNat := by
    intro k
    induction k with
    | zero =>
      simp only [Arm64.countLeadingZeros.loop, BitVec.clzAuxRec]
      split <;> rfl
    | succ k ih =>
      simp only [Arm64.countLeadingZeros.loop, BitVec.clzAuxRec]
      split
      · simp only [BitVec.toNat_ofNat]; omega
      · exact ih
  exact h 63

private theorem sqrt_shift_nat_fin64 :
    ∀ cf : Fin 64,
      (((cf.val % 4294967296 ^^^ 63) % 2 + (cf.val % 4294967296 ^^^ 63) >>> 1) % 64) =
        ((63 - cf.val) &&& 1) + ((63 - cf.val) >>> 1) := by
  decide

/-- Atom-level verification of `core::slice::sort::stable::drift::sqrt_approx`. -/
theorem sqrtApprox_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom.id)
      (CodeAtomLoaded rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom pl)
      sqrtApproxSpec := by
  refine liftFn_abiCallOk_decompiled_noRelocs
    rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom
    sqrtApproxMachCFG sqrtApproxHints sqrtApproxIR sqrtApproxCallSpec
    (Entails.refl _) sqrtApprox_decompiled ?_
    (hrel := sqrtApprox_relocs_eq)
  v2_start
  wp_steps
  wp_ret
  rw [arm64_clz64_eq_clz_toNat]
  have hfin := sqrt_shift_nat_fin64 ⟨(a0 ||| 1#64).clz.toNat, Pure.bv64_or_one_clz_lt a0⟩
  dsimp only at hfin
  simp only [Pure.sqrtApprox]
  rw [hfin]

#derive_fn_specs sym "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"
  from sqrtApprox_atom_ok as sqrtApprox_sym_ok

end VerifiedLibraries.RustStd

end
