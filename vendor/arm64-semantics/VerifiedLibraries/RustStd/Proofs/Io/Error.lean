/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `std::sys::io::error::unix` Proofs (`VerifiedLibraries.RustStd.Proofs.Io.Error`)

Verifies:
1. `_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted` (`is_interruptedAtom`):
   checks `w0 == 4` (`EINTR`).
2. `_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind` (`decode_error_kindAtom`):
   maps any 32-bit `errno` (`w0`) to its `std::io::ErrorKind` discriminant (`Pure.decodeErrorKind`),
   in particular mapping `EINTR = 4` to `ErrorKind::Interrupted = 0x23`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. `is_interrupted` -/

/-- Contract for `std::sys::io::error::unix::is_interrupted(errno : i32) -> bool`:
    returns `1#64` if `w0 == 4#32` (`EINTR`) and `0#64` otherwise. -/
def isInterruptedSpec : AbiSpec where
  stackNeed := 0
  pre := fun _rb => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (if rb.x0.truncate 32 == Pure.EINTR then 1#64 else 0#64)⌝

#derive_abi_frames isInterruptedSpec

/-- `rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom` satisfies `isInterruptedSpec`. -/
theorem is_interrupted_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id)
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl)
      isInterruptedSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [isInterruptedSpec, Pure.EINTR]
  sym_steps
  sym_ret

@[fn_spec "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted"]
theorem is_interrupted_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted" =
      pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted")
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl)
      isInterruptedSpec := by
  rw [hsym]
  exact is_interrupted_atom_ok onExit pl

/-! ## 2. `decode_error_kind` -/

/-- Persistent code and `.rodata` jump-table context for `decode_error_kind`. -/
def decodeErrorKindCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
  RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl

instance instSepPersistentDecodeErrorKindCtx (pl : LinkPlacement) :
    SepPersistent (decodeErrorKindCtx pl) := by
  unfold decodeErrorKindCtx
  infer_instance

/-- Contract for `std::sys::io::error::unix::decode_error_kind(errno : i32) -> io::ErrorKind`:
    returns `(Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64` in `x0`
    (in particular `0x23#64` = `Interrupted` when `w0 = 4#32` = `EINTR`). -/
def decodeErrorKindSpec : AbiSpec where
  stackNeed := 0
  pre := fun _rb => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝

#derive_abi_frames decodeErrorKindSpec

private theorem decodeErrorKind_rodata_bytes :
    std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.bytes =
      Pure.decodeErrorKindTable := by
  decide

private theorem drop_take1_table_fin (i : Fin 122) :
    (Pure.decodeErrorKindTable.drop i.val).take 1 =
      [Pure.decodeErrorKindTable.getD i.val 0#8] := by
  revert i; decide

private theorem intro_rodata_byte (pl : LinkPlacement) {idx : Nat} (hidx : idx < 122) :
    RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ⊢
      RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
        ptsTo
          (pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
            BitVec.ofNat 64 idx)
          .discarded [Pure.decodeErrorKindTable.getD idx 0#8] := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine sepConj_mono_right _ ?_
  have hsub : idx + 1 ≤ std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.size := by
    change idx + 1 ≤ 122; omega
  have hlen :
      std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.bytes.length =
        std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.size := by
    rw [decodeErrorKind_rodata_bytes]
    rfl
  have hread := roDataAtomLoaded_extract_slice
    (atom := std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom)
    (pl := pl) (off := idx) (len := 1) hsub (hlen := hlen)
  rw [decodeErrorKind_rodata_bytes, drop_take1_table_fin ⟨idx, hidx⟩] at hread
  exact hread

private theorem zeroExtend32_eq_ofNat (v : BitVec 32) :
    v.zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem decode_error_kind_even_lo (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb rb1 : MachineRegs) (k : Fin 38) (hk : k.val < 19)
    (hcs : CalleeSavedPreserved rb rb1) (hx30 : rb1.x30 = rb.x30) :
    Reaches onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id +
        (40#64 + BitVec.zeroExtend 64 (BitVec.ofNat 8 (2 * k.val)) <<< 2))
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
        regsOwn rb1 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (Pure.decodeErrorKindFromSlot (BitVec.ofNat 8 (2 * k.val)))⌝) := by
  have hsp : rb1.sp = rb.sp := hcs.sp_eq
  refine Reaches.mono_post (post' := fun pc' =>
      ⌜pc' = rb1.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb1.sp 0 ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (Pure.decodeErrorKindFromSlot (BitVec.ofNat 8 (2 * k.val)))⌝)
    (fun pc' => ?_) ?_
  · rw [hx30, hsp]
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs hcs') (Entails.refl _))
  · rw [← hsp]
    have hk_cases :
        k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨
        k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨
        k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨ k.val = 14 ∨
        k.val = 15 ∨ k.val = 16 ∨ k.val = 17 ∨ k.val = 18 := by omega
    rcases hk_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; sym_steps; sym_ret)

private theorem decode_error_kind_even_hi (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb rb1 : MachineRegs) (k : Fin 38) (hk : 19 ≤ k.val)
    (hcs : CalleeSavedPreserved rb rb1) (hx30 : rb1.x30 = rb.x30) :
    Reaches onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id +
        (40#64 + BitVec.zeroExtend 64 (BitVec.ofNat 8 (2 * k.val)) <<< 2))
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
        regsOwn rb1 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (Pure.decodeErrorKindFromSlot (BitVec.ofNat 8 (2 * k.val)))⌝) := by
  have hlt38 : k.val < 38 := k.isLt
  have hsp : rb1.sp = rb.sp := hcs.sp_eq
  refine Reaches.mono_post (post' := fun pc' =>
      ⌜pc' = rb1.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb1.sp 0 ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (Pure.decodeErrorKindFromSlot (BitVec.ofNat 8 (2 * k.val)))⌝)
    (fun pc' => ?_) ?_
  · rw [hx30, hsp]
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs hcs') (Entails.refl _))
  · rw [← hsp]
    have hk_cases :
        k.val = 19 ∨ k.val = 20 ∨ k.val = 21 ∨ k.val = 22 ∨ k.val = 23 ∨
        k.val = 24 ∨ k.val = 25 ∨ k.val = 26 ∨ k.val = 27 ∨ k.val = 28 ∨
        k.val = 29 ∨ k.val = 30 ∨ k.val = 31 ∨ k.val = 32 ∨ k.val = 33 ∨
        k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases hk_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; sym_steps; sym_ret)

/-- `rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom` satisfies `decodeErrorKindSpec`. -/
theorem decode_error_kind_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id)
      (decodeErrorKindCtx pl)
      decodeErrorKindSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [decodeErrorKindSpec, decodeErrorKindCtx]
  sym_steps 2
  sym_branch hhi
  · -- Out of range (`errno - 1 > 121`): jumps to `+0x150`, returns `0x2a` (`Uncategorized`)
    have hgt : 121 < (rb.x0.truncate 32 - 1#32).toNat := by
      have hlt : 0x79#32 < rb.x0.truncate 32 - 1#32 := of_decide_eq_true hhi
      exact BitVec.lt_def.mp hlt
    have hnle : ¬ ((rb.x0.truncate 32 - 1#32).toNat ≤ 121) := by omega
    have hkind_out : Pure.decodeErrorKind (rb.x0.truncate 32) = Pure.ERROR_KIND_UNCATEGORIZED := by
      dsimp only [Pure.decodeErrorKind]
      simp only [hnle, ↓reduceIte]
    rw [hkind_out]
    sym_steps
    sym_ret
  · -- In range (`errno - 1 ≤ 121`): table lookup + jump slot
    have hle : (rb.x0.truncate 32 - 1#32).toNat ≤ 121 := by
      have hnlt : ¬ (0x79#32 < rb.x0.truncate 32 - 1#32) := of_decide_eq_false hhi
      rw [BitVec.lt_def] at hnlt
      change ¬ (121 < (rb.x0.truncate 32 - 1#32).toNat) at hnlt
      omega
    have hidx : (rb.x0.truncate 32 - 1#32).toNat < 122 := by omega
    refine Reaches.mono_pre
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (intro_rodata_byte pl hidx)))) ?_
    have hidx_eq :
        BitVec.ofNat 64 (rb.x0.truncate 32 - 1#32).toNat =
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0 - BitVec.truncate 32 1#64) :=
      (zeroExtend32_eq_ofNat (rb.x0.truncate 32 - 1#32)).symm
    rw [hidx_eq]
    sym_steps
    -- Drop the discarded byte copy and `RODataAtomLoaded`
    refine Reaches.mono_pre
      (sepConj_mono_right _ (sepConj_mono_right _
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))) ?_
    rw [BitVec.add_assoc]
    have hkind_eq :
        Pure.decodeErrorKind (rb.x0.truncate 32) =
          Pure.decodeErrorKindFromSlot
            (Pure.decodeErrorKindTable.getD (rb.x0.truncate 32 - 1#32).toNat 0#8) := by
      dsimp only [Pure.decodeErrorKind]
      simp only [hle, ↓reduceIte]
    rw [hkind_eq]
    rcases Pure.decodeErrorKindTable_slot_valid hidx with hb1 | ⟨k, hbk⟩
    · rw [hb1]
      sym_steps
      sym_ret
    · rw [hbk]
      by_cases hk : k.val < 19
      · exact decode_error_kind_even_lo onExit pl rb _ k hk (by constructor <;> rfl) rfl
      · exact decode_error_kind_even_hi onExit pl rb _ k (by omega) (by constructor <;> rfl) rfl

@[fn_spec "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind"]
theorem decode_error_kind_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind" =
      pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind")
      (decodeErrorKindCtx pl)
      decodeErrorKindSpec := by
  rw [hsym]
  exact decode_error_kind_atom_ok onExit pl

end VerifiedLibraries.RustStd
end
