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
# `core::fmt::Formatter::pad_integral::write_prefix` & Shared `core::fmt::Write` Callback Contract

Verifies the unprefixed non-negative fast path (`sign_char = 0xffffffff#32`, `prefix_ptr = 0#64`)
of `core::fmt::Formatter::pad_integral::write_prefix`, together with the reusable
`FmtWriteVtable` callback bundle and indirect tail-jump (`BR Xn`) helper shared by
`Formatter::pad_integral`, `<usize/u64 as Display>::fmt`, and `core::fmt::write`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## Shared `core::fmt::Write` Vtable Callback Contract & `Formatter` Layout -/

/-- AAPCS64 specification for a `core::fmt::Write::write_str` vtable method:
    reads `bs` at `(x1 = strPtr, x2 = bs.length)` under arbitrary fraction `dq`, updates receiver
    state `recv dataPtr s false` to `recv dataPtr s' failed` satisfying `onWrite s bs s' failed`,
    and returns `w0 = 0#32` (`Ok`) or `w0 = 1#32` (`Err`). -/
def fmtWriteStrSpec {σ : Type} (stackNeed : Nat)
    (recv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗
    recv dataPtr s false
  post := fun _ rb' =>
    ptsTo strPtr dq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      recv dataPtr s' failed

#derive_abi_frames fmtWriteStrSpec

/-- Abstract callback bundle for a `core::fmt::Write` trait-object vtable (`vtablePtr`),
    whose `+0x18` slot holds `writeStrFn` satisfying `fmtWriteStrSpec`. -/
structure FmtWriteVtable (onExit : ProcessOutcome → Prop) (ctx : SepProp) (σ : Type) where
  vtablePtr     : BitVec 64
  writeStrFn    : BitVec 64
  stackNeed     : Nat
  recv          : BitVec 64 → σ → Bool → SepProp
  onWrite       : σ → List (BitVec 8) → σ → Bool → Prop
  hvtable_bound : vtablePtr.toNat + 0x20 ≤ 2 ^ 64
  hvtable_align : vtablePtr.toNat % 8 = 0
  hvtable_slot  : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn)
  hwrite_str    : ∀ (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ),
    AbiCallOk onExit writeStrFn ctx
      (fmtWriteStrSpec stackNeed recv onWrite dataPtr strPtr dq bs s)

theorem FmtWriteVtable.slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) :
    (vt.vtablePtr + 0x18#64).toNat % 8 = 0 := by
  have hb := vt.hvtable_bound
  have ha := vt.hvtable_align
  have hadd : (vt.vtablePtr + 0x18#64).toNat = vt.vtablePtr.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]
    rfl
  omega

/-- 24-byte `core::fmt::Formatter` memory image (right-associated for `simplifyReadSlice`):
    `[+0x00] = dataPtr`, `[+0x08] = vtablePtr`, `[+0x10] = flags`,
    `[+0x14] = width`, `[+0x16] = prec`. -/
def formatterBytes (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) : List (BitVec 8) :=
  leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
    (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)))

@[simp]
theorem formatterBytes_length (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (formatterBytes dataPtr vtablePtr flags width prec).length = 24 :=
  rfl

@[simp]
theorem readSlice_zero_pair64 (v1 v2 : BitVec 64) :
    AtomSep.Pure.readSlice (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0 16 =
      Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2 :=
  rfl

/-- Indirect tail-call rule (`BR Xn` at non-relocated code-atom offset `off`) threading an
    in-body register state `rb_cur` (`CalleeSavedPreserved rb rb_cur`, `rb_cur.x30 = rb.x30`)
    and caller spatial frame `R` into `AbiCallOk onExit entry ctx spec`. -/
theorem step_atom_tail_call_br {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide +kernel)
    (hnone : relocSiteAt atom.relocs off = none := by decide +kernel)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn) := by decide +kernel)
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb.sp cap ∗ spec.pre rb_cur ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  have heval :
      evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.br rn) rb_cur =
        some (entry, rb_cur) := by
    change some (rb_cur.readReg64 rn, rb_cur) = _
    rw [htarget]
  have hframe_in :
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb.sp cap ∗ spec.pre rb_cur ∗ R) =
        (ctx ∗ regsOwn rb_cur ∗ (StackBelow rb.sp cap ∗ spec.pre rb_cur ∗ R)) := by ac_rfl
  rw [hframe_in]
  apply step_atom_pure_noReloc hcode hoff_align hoff_bound hnone halign_atom hdec heval
  have hsp_cur : rb_cur.sp.toNat % 16 = 0 := by rw [hcs.sp_eq]; exact hsp
  have hpre_eq :
      (ctx ∗ regsOwn rb_cur ∗ (StackBelow rb.sp cap ∗ spec.pre rb_cur ∗ R)) =
        (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp cap ∗ (spec.frame R).pre rb_cur) := by
    dsimp only [AbiSpec.frame]
    rw [hcs.sp_eq]
  rw [hpre_eq]
  refine Reaches.mono_post (fun pc' => ?_) (AbiCallOk.frame R hok rb_cur cap hsp_cur hcap)
  rw [hx30]
  refine sepConj_mono_right ⌜pc' = rb.x30⌝ ?_
  refine sepExists_mono fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs' => ?_
  have hcs_tot : CalleeSavedPreserved rb rb' := CalleeSavedPreserved.trans hcs hcs'
  rw [hcs.sp_eq]
  refine pure_sepConj_intro_left hcs_tot ?_
  dsimp only [AbiSpec.frame]
  have hassoc :
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec.post rb_cur rb' ∗ R) =
        (regsOwn rb' ∗ StackBelow rb.sp cap) ∗ (spec.post rb_cur rb' ∗ R) := by ac_rfl
  have hassoc' :
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb' =
        (regsOwn rb' ∗ StackBelow rb.sp cap) ∗ callerPost rb' := by ac_rfl
  rw [hassoc, hassoc']
  exact sepConj_mono_right (regsOwn rb' ∗ StackBelow rb.sp cap) (hpost rb' hcs_tot)

/-! ## `core::fmt::Formatter::pad_integral::write_prefix` Contract & Verification -/

/-- AAPCS64 contract for `core::fmt::Formatter::pad_integral::write_prefix` on the unprefixed
    non-negative fast path (`w2 = 0xffffffff#32` meaning `None` sign char, `x3 = 0#64` meaning
    empty radix prefix): returns `x0 = 0#64` (`Ok(())`) using 48 stack bytes. -/
def writePrefixSpec : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x2.truncate 32 = 0xffffffff#32 ∧ rb.x3 = 0#64⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝

#derive_abi_frames writePrefixSpec

/-- Atom-level verification of `core::fmt::Formatter::pad_integral::write_prefix`. -/
theorem write_prefix_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      ctx writePrefixSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [writePrefixSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.truncate 32 = 0xffffffff#32 ∧ rb.x3 = 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hw2, hx3⟩
  sym_stack_alloc 48
  sym_steps
  -- +0x24: b.eq +0x50 (taken because w2 + 1 = 0)
  sym_branch hbeq
  · -- Taken (+0x50): cbz x20, +0x74 (taken because x20 = rb.x3 = 0)
    sym_branch hcbz
    · -- Taken (+0x74): mov w0, wzr; ldp ...; ret
      sym_steps 4
      norm_regs
      sym_stack_free
      sym_ret
    · -- Not taken: impossible since x20 = rb.x3 = 0
      exfalso
      revert hcbz
      rw [hx3]
      decide
  · -- Not taken: impossible since w2 = 0xffffffff#32
    exfalso
    revert hbeq
    rw [hw2]
    decide

/-- Symbol-level `AbiCallOk` for `_RNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefix`. -/
@[fn_spec "_RNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefix"]
theorem write_prefix_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hsym : pl.symAddr "_RNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefix" =
      pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefix")
      ctx writePrefixSpec := by
  rw [hsym]
  exact write_prefix_atom_ok onExit pl ctx hcode

end VerifiedLibraries.RustStd
