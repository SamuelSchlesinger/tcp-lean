/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

/-!
# `core::fmt` String & `Formatter` Helpers (`VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplay`)

Verifies three core string-formatting entrypoints against the abstract `FmtWriteVtable` contract:
1. `core::fmt::Formatter::write_str` and `<Formatter as Write>::write_str`
   (`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom`, 3 insns): loads
   `(dataPtr, vtablePtr)` and tail-calls `vtable[3]` (`write_str`) for arbitrary `Formatter` flags.
2. `core::fmt::Formatter::pad`
   (`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom`) on the unpadded fast path
   (`flags &&& 0x18000000#32 = 0#32`, neither width nor precision set): saves/restores the 80-byte
   frame and tail-calls `vtable[3]` (`write_str`).
3. `<str as core::fmt::Display>::fmt`
   (`rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom`, 5 insns): permutes
   `(strPtr, len, fmtPtr)` to `(fmtPtr, strPtr, len)` and tail-calls `Formatter::pad`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Helper Lemmas -/

private theorem formatterBytes_readSlice_0_16 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 16 =
      leBytes64 dataPtr ++ leBytes64 vtablePtr := by
  unfold formatterBytes AtomSep.Pure.readSlice
  rw [List.drop_zero, show (16 : Nat) = 8 + 8 by rfl, List.take_add]
  have h1 : (leBytes64 dataPtr).length = 8 := by simp
  have h2 : (leBytes64 vtablePtr).length = 8 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem formatterBytes_readSlice_16_4 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 16 4 =
      leBytes32 flags := by
  unfold formatterBytes AtomSep.Pure.readSlice
  have h1 : (leBytes64 dataPtr).length = 8 := by simp
  have h2 : (leBytes64 vtablePtr).length = 8 := by simp
  have h3 : (leBytes32 flags).length = 4 := by simp
  rw [List.drop_append, h1, show (16 : Nat) - 8 = 8 by rfl, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_append, h2, Nat.sub_self, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem flags_width_prec_tst_zero {flags : BitVec 32}
    (h : flags &&& 0x18000000#32 = 0#32) (mask : BitVec 64)
    (hmask : mask.truncate 32 = 0x18000000#32) :
    (BitVec.zeroExtend 64 flags &&& mask).truncate 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  have hm := congrArg (fun v : BitVec 32 => v.getLsbD i) hmask
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and] at hm
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_zero, hi, show i < 64 by omega, decide_true,
    Bool.true_and, hm, h1]

/-! ## 1. `core::fmt::Formatter::write_str` & `<Formatter as Write>::write_str` -/

/-- AAPCS64 contract for `core::fmt::Formatter::write_str` (and `<Formatter as Write>::write_str`).
    Reads `(dataPtr, vtablePtr)` from `fmtPtr`, dispatches to `vt.writeStrFn` via `vtable[3]`,
    and preserves both the `Formatter` and the input byte slice for arbitrary `flags/width/prec`. -/
@[expose] def formatterWriteStrSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames formatterWriteStrSpec

/-- Atom-level verification of `core::fmt::Formatter::write_str`. -/
theorem formatter_write_str_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id)
      ctx
      (formatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [formatterWriteStrSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = fmtPtr ∧ rb0.x1 = strPtr ∧ rb0.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hstr_bnd⟩
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode
  sep_apply vt.hvtable_slot
  have hfmt_len : (formatterBytes dataPtr vt.vtablePtr flags width prec).length = 24 :=
    formatterBytes_length dataPtr vt.vtablePtr flags width prec
  ptsTo_focus fmtPtr 0 16
  have hslice : ptsTo (fmtPtr + BitVec.ofNat 64 0) fdq
      (AtomSep.Pure.readSlice (formatterBytes dataPtr vt.vtablePtr flags width prec) 0 16) =
      ptsTo fmtPtr fdq (leBytes64 dataPtr ++ leBytes64 vt.vtablePtr) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      formatterBytes_readSlice_0_16]
  sep_rw [hslice]
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx2]
  sym_steps to 0x08
  sep_rw [← hslice]
  ptsTo_unfocus fmtPtr
  sym_bind_regs rbTail
  refine Reaches.mono_pre (by
      dsimp only [rbTail, fmtWriteStrSpec]
      sep_frame)
    (step_atom_tail_call_br
      (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom)
      (pl := pl) (off := 8) (rn := .x3) (entry := vt.writeStrFn)
      (ctx := ctx)
      (R := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec))
      (rb := rb0) (rb_cur := rbTail) (cap := vt.stackNeed)
      (spec := fmtWriteStrSpec vt.stackNeed vt.recv vt.onWrite dataPtr strPtr sdq bs s)
      (callerPost := fun rb' =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo strPtr sdq bs ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s bs s' failed ∧
            rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed)
      hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl hsp (Nat.le_refl _) (vt.hwrite_str dataPtr strPtr sdq bs s)
      (fun rb' _ => by dsimp only [fmtWriteStrSpec]; sep_perm))

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
  from formatter_write_str_atom_ok as formatter_write_str_sym_ok

#derive_fn_specs sym "_RNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write9write_str"
  from formatter_write_str_atom_ok as formatter_as_write_write_str_sym_ok

/-! ## 2. `core::fmt::Formatter::pad` (Unpadded Fast Path) -/

/-- AAPCS64 contract for `core::fmt::Formatter::pad` on the unpadded fast path
    (`flags &&& 0x18000000#32 = 0#32`, i.e., neither `WIDTH` nor `PRECISION` flag is set). -/
@[expose] def formatterPadUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames formatterPadUnpaddedSpec

/-- Atom-level verification of `core::fmt::Formatter::pad` on the unpadded fast path. -/
theorem formatter_pad_unpadded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
      ctx
      (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [formatterPadUnpaddedSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = fmtPtr ∧ rb0.x1 = strPtr ∧ rb0.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hstr_bnd, hflags⟩
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode
  sep_apply vt.hvtable_slot
  sym_stack_alloc 80
  stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
  have hfmt_len : (formatterBytes dataPtr vt.vtablePtr flags width prec).length = 24 :=
    formatterBytes_length dataPtr vt.vtablePtr flags width prec
  ptsTo_focus fmtPtr 16 4
  have hslice_flags : ptsTo (fmtPtr + BitVec.ofNat 64 16) fdq
      (AtomSep.Pure.readSlice (formatterBytes dataPtr vt.vtablePtr flags width prec) 16 4) =
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) := by
    rw [formatterBytes_readSlice_16_4]
  sep_rw [hslice_flags]
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx2]
  sym_steps to 0x28
  sep_rw [← hslice_flags]
  ptsTo_unfocus fmtPtr
  sym_branch htst
  · -- Fast unpadded path (`+0x244 .. +0x268`)
    ptsTo_focus fmtPtr 0 16
    have hslice_hdr : ptsTo (fmtPtr + BitVec.ofNat 64 0) fdq
        (AtomSep.Pure.readSlice (formatterBytes dataPtr vt.vtablePtr flags width prec) 0 16) =
        ptsTo fmtPtr fdq (leBytes64 dataPtr ++ leBytes64 vt.vtablePtr) := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        formatterBytes_readSlice_0_16]
    sep_rw [hslice_hdr]
    sym_steps to 0x268
    sep_rw [← hslice_hdr]
    ptsTo_unfocus fmtPtr
    stack_frame join (rb0.sp - 80#64)
    sym_stack_free
    sym_bind_regs rbTail
    refine Reaches.mono_pre (by
        dsimp only [rbTail, fmtWriteStrSpec]
        sep_frame)
      (step_atom_tail_call_br
        (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom)
        (pl := pl) (off := 0x268) (rn := .x3) (entry := vt.writeStrFn)
        (ctx := ctx)
        (R := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec))
        (rb := rb0) (rb_cur := rbTail) (cap := Nat.max 80 vt.stackNeed)
        (spec := fmtWriteStrSpec vt.stackNeed vt.recv vt.onWrite dataPtr strPtr sdq bs s)
        (callerPost := fun rb' =>
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s bs s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed)
        hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl hsp (Nat.le_max_right 80 vt.stackNeed) (vt.hwrite_str dataPtr strPtr sdq bs s)
        (fun rb' _ => by dsimp only [fmtWriteStrSpec]; sep_perm))
  · exfalso
    rw [flags_width_prec_tst_zero hflags] at htst
    · simp at htst
    · decide

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad"
  from formatter_pad_unpadded_atom_ok as formatter_pad_unpadded_sym_ok

/-! ## 3. `<str as core::fmt::Display>::fmt` -/

/-- AAPCS64 contract for `<str as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`flags &&& 0x18000000#32 = 0#32`). Takes `(&str, &mut Formatter)` in `(x0, x1, x2)` and
    tail-calls `Formatter::pad`. -/
@[expose] def strDisplaySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames strDisplaySpec

/-- Atom-level verification of `<str as core::fmt::Display>::fmt`. -/
theorem str_display_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (hven_pad : pl.veneerAt
      rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id 0x10 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id)
      ctx
      (strDisplaySpec vt strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strDisplaySpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = strPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hstr_bnd, hflags⟩
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx2]
  sym_steps to 0x10
  sym_call (formatter_pad_unpadded_sym_ok ctx hsym_pad vt fmtPtr dataPtr fdq flags width prec
    strPtr sdq bs s hcode_pad)

#derive_fn_specs sym "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt"
  from str_display_atom_ok as str_display_sym_ok

end VerifiedLibraries.RustStd

end
