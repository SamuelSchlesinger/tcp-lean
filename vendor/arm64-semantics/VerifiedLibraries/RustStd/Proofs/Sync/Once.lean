/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel

/-!
# `std::sys::sync::once::futex::Once::call` (`VerifiedLibraries.RustStd.Proofs.Sync.Once`)

Verifies `rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom` (`604` B)
for single-threaded callers (`OnceLock<Stdin>`, `OnceLock<Stdout>`, `rt::cleanup`):
1. `onceCallCompleteSpec` / `once_call_complete_atom_ok` / `once_call_complete_sym_ok`:
   when `*oncePtr = ONCE_COMPLETE` (`0#32`), returns immediately preserving `*oncePtr = 0#32`
   regardless of `ignore_poisoning` (`w1`).
2. `onceCallIncompleteSpec` / `once_call_incomplete_atom_ok` / `once_call_incomplete_sym_ok` /
   `once_call_incomplete_builtins_sym_ok`:
   when `*oncePtr = ONCE_INCOMPLETE` (`3#32`), atomically transitions `*oncePtr` to
   `ONCE_RUNNING` (`1#32`) via `__aarch64_cas4_acq`, invokes the `&mut dyn FnMut(&OnceState)`
   closure (`fnPtr` at `[vtablePtr + 0x20]`) via `blr x9` with `x0 = closurePtr`, and transitions
   `*oncePtr` to `ONCE_COMPLETE` (`0#32`) via `__aarch64_swp4_rel` without waking futex waiters.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Already-completed contract for `Once::call(oncePtr, ignore_poisoning, closurePtr, vtablePtr, panicLoc)`:
    when `[oncePtr] = ONCE_COMPLETE` (`0#32`), returns without invoking the closure or atomics. -/
def onceCallCompleteSpec (oncePtr : BitVec 64) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0⌝ ∗
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE
  post := fun _ _ =>
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE

#derive_abi_frames onceCallCompleteSpec

/-- Closure contract for `&mut dyn FnMut(&OnceState)` invoked by `Once::call` with `x0 = closurePtr`. -/
def onceClosureSpec (closurePtr : BitVec 64) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := closureStack
  pre := fun rb => ⌜rb.x0 = closurePtr⌝ ∗ closurePre
  post := fun _ _ => closurePost

#derive_abi_frames onceClosureSpec

/-- First-initialization contract for `Once::call`: transitions `[oncePtr]` from `ONCE_INCOMPLETE`
    (`3#32`) to `ONCE_COMPLETE` (`0#32`) while transforming `closurePre` into `closurePost` via
    the closure function pointer `fnPtr` at `[vtablePtr + 0x20]`, for any `ignore_poisoning` (`w1`). -/
def onceCallIncompleteSpec (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := 96 + closureStack
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧
      oncePtr.toNat % 4 = 0 ∧
      rb.x2 = closurePtr ∧
      rb.x3 = vtablePtr⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePre
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePost

#derive_abi_frames onceCallIncompleteSpec

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem sp_sub96_aligned {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbound : 96 ≤ sp.toNat) : (sp - 96#64).toNat % 16 = 0 := by
  have hle : (96#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr hbound
  rw [BitVec.toNat_sub_of_le hle]; change (sp.toNat - 96) % 16 = 0; omega

private theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post; cases h; subst_vars; rfl

private theorem readSlice16_eq (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
  List.take_of_length_le (by simp [leBytes64])

private theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice16_eq, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice16_eq, word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

/-- Execute an `AbiCallOk` subroutine once `sym_steps` has already stepped `blr` to `pc = entry`
    with `rb.x30` set to the return PC, framing `R` and normalizing callee-saved GPRs + `sp`. -/
private theorem exec_abi_call_norm {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (cap : Nat) (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ (StackBelow rb.sp cap ∗ spec.pre rb) ∗ R)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } →
      Reaches onExit rb.x30
        (ctx ∗
          regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
          StackBelow rb.sp cap ∗
          spec.post rb { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R)
        post) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ P_rest) post := by
  have hmono :
      (ctx ∗ regsOwn rb ∗ P_rest) ⊢
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
    conv => lhs; rw [pers_dup ctx]
    exact Entails.of_eq (by ac_rfl)
  refine Reaches.mono_pre hmono ?_
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗ (ctx ∗ R)) =
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hcs => ?_
  have hnorm_eq : rb' = { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } :=
    callee_saved_regs_eq hcs
  have hcs_norm : CalleeSavedPreserved rb { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
    rw [← hnorm_eq]; exact hcs
  have hgoal_eq :
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) =
      (ctx ∗ regsOwn { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
        StackBelow rb.sp cap ∗ spec.post rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R) := by
    rw [← hnorm_eq]
  rw [hgoal_eq]
  exact hcont rb' hcs_norm

theorem once_call_complete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr : BitVec 64)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
      ctx
      (onceCallCompleteSpec oncePtr) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [onceCallCompleteSpec, Pure.ONCE_COMPLETE]
  refine reaches_pure_4th fun ⟨hx0, honce_align⟩ => ?_
  subst hx0
  sym_stack_alloc 96
  sym_steps
  sym_branch hbr_ign
  · sym_steps
    sym_stack_free
    simp only [readSlice16_word0, readSlice16_word8]
    sym_ret
  · sym_steps
    sym_stack_free
    simp only [readSlice16_word0, readSlice16_word8]
    sym_ret

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem once_call_complete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr : BitVec 64)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallCompleteSpec oncePtr) := by
  rw [hsym]
  exact once_call_complete_atom_ok oncePtr hcode

private abbrev onceCallAtom :=
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom

private theorem once_call_incomplete_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag stateByte : BitVec 8) (closureStack : Nat)
    (closurePost : SepProp) (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hx0 : rb2.x0 = 1#64) (hsp2 : rb2.sp = rb.sp - 96#64)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hcs2 :
      CalleeSavedPreserved
        { rb with
            x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
            x22 := rb2.x22, x23 := rb2.x23, x24 := rb2.x24,
            x29 := rb2.x29, sp := rb.sp - 96#64 }
        rb2) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + BitVec.ofNat 64 296)
      (ctx ∗ regsOwn rb2 ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 8 ∗
        ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes32 0#32) ∗
        ptsTo (rb.sp - 96#64 + 12#64) .full [stateByte] ∗
        ptsToUninit (rb.sp - 96#64 + 12#64 + 1#64) 19 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  have hrb2 : rb2 = { rb2 with x0 := 1#64, sp := rb.sp - 96#64 } := by
    cases rb2; dsimp at hx0 hsp2; subst hx0 hsp2; rfl
  conv => arg 3; rw [hrb2]
  sym_steps
  sym_stack_free
  simp only [readSlice16_word0, readSlice16_word8]
  sym_ret

private theorem once_call_incomplete_join {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (honce_align : rb.x0.toNat % 4 = 0)
    (hx19 : rb1.x19 = rb.x0) (hx20 : rb1.x20 = rb.x2)
    (hx21 : rb1.x21 = rb.x3) (hsp1 : rb1.sp = rb.sp - 96#64)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec rb.x2 closureStack closurePre closurePost))
    (hcs1 :
      CalleeSavedPreserved
        { rb with
            x19 := rb.x0, x20 := rb.x2, x21 := rb.x3,
            x22 := rb1.x22, x23 := rb1.x23, x24 := rb1.x24,
            x29 := rb1.x29, sp := rb.sp - 96#64 }
        rb1) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + BitVec.ofNat 64 260)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 32 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 1#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePre)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  have hrb1 : rb1 = { rb1 with x19 := rb.x0, x20 := rb.x2, x21 := rb.x3, sp := rb.sp - 96#64 } := by
    cases rb1; dsimp at hx19 hx20 hx21 hsp1; subst hx19 hx20 hx21 hsp1; rfl
  conv => arg 3; rw [hrb1]
  have hsp96 : (rb.sp - 96#64).toNat % 16 = 0 := sp_sub96_aligned hsp hsp_bound
  have hcap_fn : (onceClosureSpec rb.x2 closureStack closurePre closurePost).stackNeed ≤
      (96 + closureStack) - 96 := by
    change closureStack ≤ (96 + closureStack) - 96; omega
  sym_steps
  sym_step
  apply exec_abi_call_norm (96 + closureStack - 96) hfn
  · exact hsp96
  · exact hcap_fn
  · dsimp only [onceClosureSpec]; sep_cancel; exact Entails.rfl
  · intro rb_blr hcs_blr
    dsimp only [onceClosureSpec] at hcs_blr ⊢
    sym_steps
    sym_call hswp
    refine reaches_pure_4th fun ⟨hx0_swp, _⟩ => ?_
    dsimp only [Pure.ONCE_RUNNING] at hx0_swp
    rw [hx0_swp]
    have hcs_swp := ‹CalleeSavedPreserved _ _›
    refine Reaches.mono_pre ?hpre (once_call_incomplete_epilogue lseAddr fnPtr dqLse dqVtab
      lseFlag ?sb closureStack closurePost rb ?rb2 hsp hsp_bound ?hx0 ?hsp2 hcode ?hcs2)
    case hpre => sep_cancel; exact sepConj_elim_right _ _
    case hx0 => rfl
    case hsp2 => rfl
    case hcs2 =>
      exact {
        x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
        x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
        d8_eq := hcs_swp.d8_eq.trans (hcs_blr.d8_eq.trans hcs1.d8_eq)
        d9_eq := hcs_swp.d9_eq.trans (hcs_blr.d9_eq.trans hcs1.d9_eq)
        d10_eq := hcs_swp.d10_eq.trans (hcs_blr.d10_eq.trans hcs1.d10_eq)
        d11_eq := hcs_swp.d11_eq.trans (hcs_blr.d11_eq.trans hcs1.d11_eq)
        d12_eq := hcs_swp.d12_eq.trans (hcs_blr.d12_eq.trans hcs1.d12_eq)
        d13_eq := hcs_swp.d13_eq.trans (hcs_blr.d13_eq.trans hcs1.d13_eq)
        d14_eq := hcs_swp.d14_eq.trans (hcs_blr.d14_eq.trans hcs1.d14_eq)
        d15_eq := hcs_swp.d15_eq.trans (hcs_blr.d15_eq.trans hcs1.d15_eq) }

private theorem once_call_incomplete_arm2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (honce_align : rb.x0.toNat % 4 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_cas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec rb.x2 closureStack closurePre closurePost)) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + 52#64)
      (ctx ∗
        regsOwn { rb with
          x8 := rb.sp - 96#64 + 8#64, x19 := rb.x0, x20 := rb.x2, x21 := rb.x3,
          x22 := 3#64, x24 := rb.sp - 96#64 + 16#64, x29 := rb.sp - 96#64 + 32#64,
          sp := rb.sp - 96#64 } ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 32 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 3#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePre)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  sym_steps
  sym_call hcas
  refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
  dsimp only [Pure.ONCE_INCOMPLETE] at hx0_cas
  rw [hx0_cas]
  sym_steps 4
  have hcs_cas := ‹CalleeSavedPreserved _ _›
  refine Reaches.mono_pre ?hpre2 (once_call_incomplete_join lseAddr fnPtr dqLse dqVtab
    lseFlag closureStack closurePre closurePost rb ?rb1b hsp hsp_bound honce_align
    ?hx19b ?hx20b ?hx21b ?hsp1b hcode hven_swp hswp hfn ?hcs1b)
  case hpre2 => sep_cancel; exact sepConj_elim_right _ _
  case hx19b => rfl
  case hx20b => rfl
  case hx21b => rfl
  case hsp1b => rfl
  case hcs1b =>
    exact {
      d8_eq := hcs_cas.d8_eq, d9_eq := hcs_cas.d9_eq
      d10_eq := hcs_cas.d10_eq, d11_eq := hcs_cas.d11_eq
      d12_eq := hcs_cas.d12_eq, d13_eq := hcs_cas.d13_eq
      d14_eq := hcs_cas.d14_eq, d15_eq := hcs_cas.d15_eq }

theorem once_call_incomplete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
      ctx
      (onceCallIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [onceCallIncompleteSpec, Pure.ONCE_INCOMPLETE, Pure.ONCE_COMPLETE]
  refine reaches_pure_4th fun ⟨hx0, honce_align, hx2, hx3⟩ => ?_
  subst hx0 hx2 hx3
  sym_stack_alloc 96
  sym_steps
  sym_branch hbr_ign
  · sym_steps
    sym_call hcas
    refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
    dsimp only [Pure.ONCE_INCOMPLETE] at hx0_cas
    rw [hx0_cas]
    sym_steps 4
    have hcs_cas := ‹CalleeSavedPreserved _ _›
    refine Reaches.mono_pre ?hpre1 (once_call_incomplete_join lseAddr fnPtr dqLse dqVtab
      lseFlag closureStack closurePre closurePost rb ?rb1a hsp hsp_bound honce_align
      ?hx19a ?hx20a ?hx21a ?hsp1a hcode hven_swp hswp hfn ?hcs1a)
    case hpre1 => sep_cancel; exact sepConj_elim_right _ _
    case hx19a => rfl
    case hx20a => rfl
    case hx21a => rfl
    case hsp1a => rfl
    case hcs1a =>
      exact {
        d8_eq := hcs_cas.d8_eq, d9_eq := hcs_cas.d9_eq
        d10_eq := hcs_cas.d10_eq, d11_eq := hcs_cas.d11_eq
        d12_eq := hcs_cas.d12_eq, d13_eq := hcs_cas.d13_eq
        d14_eq := hcs_cas.d14_eq, d15_eq := hcs_cas.d15_eq }
  · refine Reaches.mono_pre ?hpre2 (once_call_incomplete_arm2 lseAddr fnPtr dqLse dqVtab
      lseFlag closureStack closurePre closurePost rb hsp hsp_bound honce_align
      hcode hven_cas2 hven_swp hcas hswp hfn)
    sep_cancel

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem once_call_incomplete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  rw [hsym]
  exact once_call_incomplete_atom_ok lseAddr oncePtr closurePtr vtablePtr fnPtr
    dqLse dqVtab lseFlag closureStack closurePre closurePost
    hcode hven_cas1 hven_cas2 hven_swp hcas hswp hfn

/-- Ready-to-use `Once::call` initialization theorem wiring `__aarch64_cas4_acq` and
    `__aarch64_swp4_rel` directly from `CodeAtomLoaded` in `ctx`. -/
theorem once_call_incomplete_builtins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas :
      pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp :
      pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        oncePtr closurePtr vtablePtr fnPtr dqLse dqVtab lseFlag closureStack
        closurePre closurePost) :=
  once_call_incomplete_sym_ok (pl.symAddr "__aarch64_have_lse_atomics")
    oncePtr closurePtr vtablePtr fnPtr dqLse dqVtab lseFlag closureStack closurePre closurePost
    hsym hcode hven_cas1 hven_cas2 hven_swp
    (AbiCallOk.mono_ctx hcode_cas (aarch64_cas4_acq_sym_ok dqLse lseFlag Pure.ONCE_INCOMPLETE hsym_cas))
    (AbiCallOk.mono_ctx hcode_swp (aarch64_swp4_rel_sym_ok dqLse lseFlag Pure.ONCE_RUNNING hsym_swp))
    hfn

end VerifiedLibraries.RustStd

end
