/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation

/-!
# MuslRust `getauxval` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval`)

Verifies `getauxvalAtom` (`100` B, `32`-byte stack frame) against
`getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs`:
- Rejects `AT_SECURE = 23` branch via `rb.x0 ≠ 23#64`.
- Loads `auxvPtr` from `[__libc + 8]`.
- Scans `(tag, val)` pairs by induction on `pairs` (`∀ p ∈ pairs, p.1 ≠ 0#64`):
  - Returns `val` on first matching `tag` (`ErrnoOwn` unchanged).
  - Calls `___errno_location` and writes `ENOENT = 2#32` into `ErrnoOwn`, returning `0#64`,
    upon hitting the `(0, 0)` terminator.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, length_leBytes64, List.length_cons, ih]
    omega

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem errnoOwn_intro_ptsTo (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 val)) ⊢ ErrnoOwn :=
  errnoOwn_intro tp val

private def errnoLocationCtxSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

private theorem errno_location_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationCtxSpec tp) := by
  rw [hsym_errno]
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [errnoLocationCtxSpec]
  sym_steps
  sym_ret

private theorem reaches_mono_ret_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {spCap : Nat}
    {post post' : MachineRegs → SepProp}
    (hpost : ∀ rb', post' rb' ⊢ post rb')
    (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp spCap ∗ post' rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp spCap ∗ post rb') := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) h
  refine sepExists_elim fun rb' => Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))) ?_
  exact sepExists_intro
    (fun y => ⌜CalleeSavedPreserved rb y⌝ ∗ regsOwn y ∗ StackBelow rb.sp spCap ∗ post y) rb'

private theorem getauxval_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb.sp.toNat)
    (tp : BitVec 64) (errnoVal : BitVec 32) (dqAuxv : Dfrac)
    (rem : List (BitVec 64 × BitVec 64))
    (curPtr x19Init : BitVec 64) (psInit : PState) (R : SepProp)
    (hnz : ∀ p ∈ rem, p.1 ≠ 0#64)
    (hbnd : curPtr.toNat + (rem.length + 1) * 16 ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr getauxvalAtom.id + 0x1c#64)
      ((CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tpidrOwn .discarded tp) ∗
        regsOwn { rb with x1 := curPtr, x19 := x19Init, x29 := rb.sp - 32#64,
                          sp := rb.sp - 32#64, pstate := psInit } ∗
        ptsTo curPtr dqAuxv (encodeAuxvPairs rem) ∗
        ptsToU32 (tp - 0xa4#64) .full errnoVal ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
        StackBelow (rb.sp - 32#64) 0 ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 32 ∗
          (⌜rb'.x0 = lookupAuxvFirst rem rb.x0⌝ ∗
            ptsTo curPtr dqAuxv (encodeAuxvPairs rem) ∗
            ErrnoOwn ∗ R)) := by
  have _ := hsp
  have _ := hsp_bound
  induction rem generalizing curPtr x19Init psInit R with
  | nil =>
    dsimp only [encodeAuxvPairs, lookupAuxvFirst]
    sym_steps
    sym_call (errno_location_ctx_ok tp hsym_errno)
    apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
    intro hx0
    dsimp only [ptsToU32]
    rw [hx0]
    sym_steps
    sep_rw [errnoOwn_intro_ptsTo tp 2#32]
    sym_stack_free
    sym_ret
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    have hk_nz : k ≠ 0#64 := hnz (k, v) (.head _)
    have hnz_rest : ∀ p ∈ rest, p.1 ≠ 0#64 := fun p hp => hnz p (.tail _ hp)
    have hsplit : ptsTo curPtr dqAuxv (encodeAuxvPairs ((k, v) :: rest)) =
        (ptsTo curPtr dqAuxv (leBytes64 k ++ leBytes64 v) ∗
          ptsTo (curPtr + 16#64) dqAuxv (encodeAuxvPairs rest)) := by
      change ptsTo curPtr dqAuxv ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest) = _
      have hlen_pair : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
      have hlen_rest : (encodeAuxvPairs rest).length = (rest.length + 1) * 16 :=
        encodeAuxvPairs_length rest
      have happ := ptsTo_append (addr := curPtr) (dq := dqAuxv)
        (bs1 := leBytes64 k ++ leBytes64 v) (bs2 := encodeAuxvPairs rest)
        (by rw [hlen_pair, hlen_rest]; simp only [List.length_cons] at hbnd; omega)
      rw [hlen_pair] at happ
      exact happ
    rw [hsplit]
    sym_steps 2
    sym_branch hcbz
    · exfalso
      exact hk_nz (LawfulBEq.eq_of_beq hcbz)
    · sym_branch heq
      · dsimp only [lookupAuxvFirst]
        rw [heq]
        simp only [↓reduceIte]
        sym_steps
        sep_rw [errnoOwn_intro tp errnoVal]
        sym_stack_free
        sym_ret
      · dsimp only [lookupAuxvFirst]
        rw [heq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        sym_steps
        have hbnd_rest : (curPtr + 16#64).toNat + (rest.length + 1) * 16 ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbnd
          have hcur16 : (curPtr + 16#64).toNat = curPtr.toNat + 16 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : (16 : Nat) % 2 ^ 64 = 16 := by decide
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        norm_regs
        refine reaches_mono_ret_post
          (post' := fun rb' => ⌜rb'.x0 = lookupAuxvFirst rest rb.x0⌝ ∗
            ptsTo (curPtr + 16#64) dqAuxv (encodeAuxvPairs rest) ∗
            ErrnoOwn ∗ (ptsTo curPtr dqAuxv (leBytes64 k ++ leBytes64 v) ∗ R))
          (fun _ => by sep_perm) ?_
        refine Reaches.mono_pre ?_
          (ih (curPtr + 16#64) k (subPState k rb.x0)
            (ptsTo curPtr dqAuxv (leBytes64 k ++ leBytes64 v) ∗ R) hnz_rest hbnd_rest)
        sep_perm

/-- `getauxvalAtom` satisfies `getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs`. -/
theorem getauxval_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.atomAddr getauxvalAtom.id)
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getauxvalSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 23#64 ∧ rb.x0 ≠ 0#64 ∧
      (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ((∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
      ((CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs))))
  · unfold ErrnoOwn; sep_perm
  apply Reaches.pure_left
  rintro ⟨hne23, _hne0, hnz, hbnd⟩
  simp only [sepExists_sepConj_left]
  apply Reaches.exists_left
  intro tp
  apply Reaches.exists_left
  intro errnoVal
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tpidrOwn .discarded tp) ∗
      regsOwn rb ∗ StackBelow rb.sp 32 ∗
      ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr) ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ptsToU32 (tp - 0xa4#64) .full errnoVal)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  sym_stack_alloc 32
  sym_steps 4
  sym_branch heq23
  · exfalso
    exact hne23 (LawfulBEq.eq_of_beq heq23)
  · sym_steps 2
    norm_regs
    refine reaches_mono_ret_post
      (post' := fun rb' => ⌜rb'.x0 = lookupAuxvFirst pairs rb.x0⌝ ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ErrnoOwn ∗ ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr))
      (fun _ => by dsimp only [ptsToU64]; sep_perm) ?_
    refine Reaches.mono_pre ?_
      (getauxval_loop hsym_errno hven_errno rb hsp hsp_bound tp errnoVal dqAuxv pairs
        auxvPtr rb.x19 (subPState rb.x0 23#64)
        (ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr)) hnz hbnd)
    sep_perm

@[fn_spec "getauxval"]
theorem getauxval_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.symAddr "getauxval")
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hsym]
  exact getauxval_atom_ok onExit pl auxvPtr dqLibc dqAuxv pairs hsym_errno hven_errno

end VerifiedLibraries.MuslRust
end
