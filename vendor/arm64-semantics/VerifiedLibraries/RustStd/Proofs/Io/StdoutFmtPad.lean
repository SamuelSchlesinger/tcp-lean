/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `Formatter::pad_integral` & `<usize/u64 as Display>::fmt` on `Adapter<StdoutLock>` (`Io.StdoutFmtPad`)

Specializes `Formatter::pad_integral` and `<usize/u64 as Display>::fmt` directly to the concrete
`Adapter<StdoutLock>` receiver (`stdoutAdapterRecv`), threading the bounded capacity invariant
`bufBytes.length + digits.length < cap.toNat` required by `adapterStdoutLockWriteStrSpec`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local simp]
  writePrefixSpec_frameX16 writePrefixSpec_frameX30
  fmtInnerU64Spec_frameX16 fmtInnerU64Spec_frameX30

abbrev adapterStdoutLockVtableAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId

abbrev adapterStdoutLockWriteStrAtom : CodeAtom :=
  rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom

#derive_abi_frames adapterStdoutLockWriteStrSpec

attribute [local simp]
  adapterStdoutLockWriteStrSpec_frameX16 adapterStdoutLockWriteStrSpec_frameX30

/-- Receiver resources threaded through `Adapter<StdoutLock>` formatting calls. -/
def stdoutAdapterRecv (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ptsToU64 adapterPtr adq lockPtr ∗
  ptsToU64 lockPtr ldq reentrantPtr ∗
  stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
  stdoutStream outBytes

/-- Pure layout invariants on `Adapter<StdoutLock>` pointers and `cap`. -/
def StdoutAdapterBounds (adapterPtr lockPtr reentrantPtr cap bufPtr : BitVec 64) : Prop :=
  adapterPtr.toNat % 8 = 0 ∧
  lockPtr.toNat % 8 = 0 ∧
  reentrantPtr.toNat % 8 = 0 ∧
  reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
  bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
  cap.toNat < syscallErrThreshold.toNat

theorem adapterVtable_slot24_align (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ⌜(adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0⌝ := by
  refine Entails.trans
    (roDataAtomLoaded_bounds lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl) ?_
  rw [← sepConj_emp ⌜_ ∧ _⌝, ← sepConj_emp ⌜(adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0⌝]
  apply pure_sepConj_elim_left; rintro ⟨hal, hbnd⟩
  have hal8 : (adapterStdoutLockVtableAddr pl).toNat % 8 = 0 := hal
  have hb48 : (adapterStdoutLockVtableAddr pl).toNat + 48 ≤ 2 ^ 48 := hbnd
  have hadd : (adapterStdoutLockVtableAddr pl + 24#64).toNat =
      (adapterStdoutLockVtableAddr pl).toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by change (adapterStdoutLockVtableAddr pl).toNat + 24 < 2 ^ 64; omega)
  sep_cancel
  omega

/-! ## 1. `Formatter::pad_integral` Specialized to `Adapter<StdoutLock>` -/

private theorem flags_bit21_zero_and {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr, h21]

private theorem flags_bit23_getLsbD_false {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags).getLsbD 23 = false := by
  rw [BitVec.zeroExtend_eq_setWidth]
  have hbit := congrArg (fun x => x.getLsbD 23) h23
  simpa [BitVec.getLsbD_and] using hbit

private theorem step_atom_tail_call_br_framed {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hpre : P ⊢ spec.pre rb_cur ∗ ctx ∗ StackBelow rb.sp cap ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (regsOwn rb_cur ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  refine Reaches.mono_pre ?_
    (step_atom_tail_call_br hcode hoff_align hoff_bound hnone halign_atom hdec
      htarget hcs hx30 hsp hcap hok hpost)
  refine Entails.trans (sepConj_mono_right (regsOwn rb_cur) hpre) ?_
  sep_perm

private theorem stack_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

/-- Pure pointer, flag, and capacity invariants for `padIntegralStdoutSpec`. -/
def PadIntegralStdoutInvs (fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (digitsPtr : BitVec 64) (digits bufBytes : List (BitVec 8)) : Prop :=
  fmtPtr.toNat % 8 = 0 ∧
  fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
  digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
  flags &&& 0x200000#32 = 0#32 ∧
  flags &&& 0x800000#32 = 0#32 ∧
  StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
  bufBytes.length + digits.length < cap.toNat

def padIntegralStdoutSpec (pl : LinkPlacement)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
        flags digitsPtr digits bufBytes⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes digits
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr res.2 res.1

#derive_abi_frames padIntegralStdoutSpec

attribute [local simp] padIntegralStdoutSpec_frameX16 padIntegralStdoutSpec_frameX30

private theorem pad_integral_stdout_post_wp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits bufBytes outBytes : List (BitVec 8))
    (rb rb_mid : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 112 ≤ rb.sp.toNat)
    (hdig_bnd : digitsPtr.toNat + digits.length ≤ 2 ^ 64)
    (hab : StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr)
    (hfit : bufBytes.length + digits.length < cap.toNat)
    (hsp_mid : rb_mid.sp = rb.sp - 112#64)
    (hx19_mid : rb_mid.x19 = BitVec.ofNat 64 digits.length)
    (hx21_mid : rb_mid.x21 = adapterStdoutLockVtableAddr pl)
    (hx25_mid : rb_mid.x25 = adapterPtr)
    (hx28_mid : rb_mid.x28 = digitsPtr)
    (hd8 : rb_mid.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rb_mid.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_mid.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rb_mid.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_mid.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rb_mid.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_mid.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rb_mid.simd.v15.truncate 64 = rb.simd.v15.truncate 64)
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hws_ok : AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        digitsPtr ddq digits bufBytes outBytes)) :
    Reaches onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id + 144#64)
      (regsOwn rb_mid ∗
        (ctx ∗
          StackBelow (rb.sp - 112#64) (256 - 112) ∗
          ptsToUninit (rb.sp - 112#64) 16 ∗
          ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
          ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
          ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
          ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo fmtPtr fdq (leBytes64 adapterPtr ++ (leBytes64 (adapterStdoutLockVtableAddr pl) ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
          ptsTo digitsPtr ddq digits ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 256 ∗
          (padIntegralStdoutSpec pl fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
            flags prec digitsPtr ddq digits bufBytes outBytes).post rb rb') := by
  rcases rb_mid with
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
     x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
     sp, pstate, fpsr,
     ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
      v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp_mid hx19_mid hx21_mid hx25_mid hx28_mid hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst hsp_mid hx19_mid hx21_mid; subst x25 x28
  rw [← sepConj_assoc, sepConj_comm (regsOwn _) ctx, sepConj_assoc]
  apply Reaches.assert_pure (φ := (adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0)
    (Entails.trans (by sep_frame : _ ⊢ ctx) (Entails.trans hvtab (adapterVtable_slot24_align pl)))
  intro hvt_slot_align
  have hvtab_slot : ctx ⊢ ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
      (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) :=
    Entails.trans hvtab (adapterStdoutLockVtable_write_str_slot pl)
  apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
  sym_steps 11
  norm_regs
  sym_stack_free
  rw [← sepConj_assoc, ← sepConj_assoc,
      sepConj_comm (StackBelow _ _ ∗ ctx) (regsOwn _), sepConj_assoc]
  rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
  refine step_atom_tail_call_br_framed
    (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom)
    (pl := pl) (off := 0xbc) (rn := .gpr 3#5) (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
    (ctx := ctx)
    (R := ptsTo fmtPtr fdq (leBytes64 adapterPtr ++ (leBytes64 (adapterStdoutLockVtableAddr pl) ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
          ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
            (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)))
    (rb := rb) (cap := 256)
    (spec := adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
      digitsPtr ddq digits bufBytes outBytes)
    ?_ hcode_pad (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    rfl hsp (Nat.le_refl 256) hws_ok ?_
  · dsimp only [adapterStdoutLockWriteStrSpec, stdoutAdapterRecv]
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hdig_bnd, hcap_err, hfit⟩ ?_
    sep_perm
  · intro rb' _hcs'
    dsimp only [adapterStdoutLockWriteStrSpec, padIntegralStdoutSpec, stdoutAdapterRecv, formatterBytes]
    sep_frame

set_option maxHeartbeats 400000 in
theorem pad_integral_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits bufBytes outBytes : List (BitVec 8))
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hws_ok : AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        digitsPtr ddq digits bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id) ctx
      (padIntegralStdoutSpec pl fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
        flags prec digitsPtr ddq digits bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [padIntegralStdoutSpec, PadIntegralStdoutInvs, formatterBytes]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧ rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32 ∧ StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
      bufBytes.length + digits.length < cap.toNat⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 256 ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr ++ (leBytes64 (adapterStdoutLockVtableAddr pl) ++
        (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
      ptsTo digitsPtr ddq digits ∗
      stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hw1, hx3, hx4, hx5, hfmt_align, hfmt_bnd, hdig_bnd, hf21, hf23, hab, hfit⟩
  have hfmt10_align : (fmtPtr + 16#64).toNat % 4 = 0 := by
    have hadd : (fmtPtr + 16#64).toNat = fmtPtr.toNat + 16 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 16 < 2 ^ 64; omega)]; rfl
    omega
  have hfmt14_align : (fmtPtr + 20#64).toNat % 2 = 0 := by
    have hadd : (fmtPtr + 20#64).toNat = fmtPtr.toNat + 20 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 20 < 2 ^ 64; omega)]; rfl
    omega
  sym_stack_alloc 112
  sym_steps 23
  sym_branch htbnz23
  · exfalso; rw [flags_bit23_getLsbD_false hf23] at htbnz23; cases htbnz23
  · sym_steps 3
    sym_branch hblo_w
    · exfalso
      have hlt := BitVec.lt_def.mp (of_decide_eq_true hblo_w)
      simp at hlt
    · sym_steps 6
      have hldp_vt :
          word64OfBytesLE
            (AtomSep.Pure.readSlice
              (leBytes64 adapterPtr ++ (leBytes64 (adapterStdoutLockVtableAddr pl) ++
                (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) 0 16) 8 =
            adapterStdoutLockVtableAddr pl := by
        change word64OfBytesLE (leBytes64 adapterPtr ++ leBytes64 (adapterStdoutLockVtableAddr pl)) 8 =
          adapterStdoutLockVtableAddr pl
        simp
      have hldp_dp :
          word64OfBytesLE
            (AtomSep.Pure.readSlice
              (leBytes64 adapterPtr ++ (leBytes64 (adapterStdoutLockVtableAddr pl) ++
                (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) 0 16) 0 =
            adapterPtr := by
        change word64OfBytesLE (leBytes64 adapterPtr ++ leBytes64 (adapterStdoutLockVtableAddr pl)) 0 =
          adapterPtr
        simp
      rw [hldp_vt, hldp_dp]
      have hwp_ok := write_prefix_atom_ok onExit pl ctx hcode_wp
      have hw2_wp :
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (if (BitVec.truncate 32 rb.x1 != BitVec.truncate 32 0#64) = true then
                    BitVec.zeroExtend 64
                      (BitVec.truncate 32
                        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 flags &&& 2097152#64) !=
                            BitVec.truncate 32 0#64) = true then
                          BitVec.zeroExtend 64 (BitVec.truncate 32 43#64)
                        else ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
                  else BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)))) =
            0xffffffff#32 := by
        rw [hw1, flags_bit21_zero_and hf21]; decide
      sym_call hwp_ok
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_wp
      rw [hx0_wp]
      sym_branch htbnz_wp
      simp only [stack_off_48, stack_off_64, stack_off_80, stack_off_96]
      rw [← sepConj_assoc, sepConj_comm ctx (regsOwn _), sepConj_assoc]
      refine Reaches.mono_pre (sepConj_mono_right _ ?_)
        (pad_integral_stdout_post_wp_ok fmtPtr adapterPtr fdq adq lockPtr ldq
          reentrantPtr cap bufPtr flags prec digitsPtr ddq digits bufBytes outBytes
          rb _ hsp hsp_bound hdig_bnd hab hfit rfl hx5 rfl rfl hx4
          hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
          hvtab hcode_pad hws_ok)
      sep_frame

/-! ## 2. `<usize / u64 as Display>::fmt` Specialized to `Adapter<StdoutLock>` -/

def displayU64StdoutSpec (pl : LinkPlacement)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 336
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32 ∧
      StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
      bufBytes.length + 20 < cap.toNat⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
      (bufBytes ++ formatDecimalNat v.toNat) outBytes

#derive_abi_frames displayU64StdoutSpec

private theorem disp_off_56 (s : BitVec 64) : s + 48#64 + 8#64 = s + 56#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch32 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ⊢ |==> ptsToUninit s 32 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega : 12 + off ≤ 2 ^ 64)]
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : (12 + off) + bs.length ≤ 2 ^ 64),
      show (12 + off) + bs.length = 32 by omega]
  exact Entails.refl _

private theorem bupd_reclaim_after_regs {C Regs Tail Rest : SepProp} (s : BitVec 64) {off : Nat}
    (bs : List (BitVec 8)) (hsum : off + bs.length = 20)
    (hperm : Tail ⊢ (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ∗ Rest) :
    (C ∗ Regs ∗ Tail) ⊢ |==> (C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) := by
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (reclaim_scratch32 s bs hsum)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

set_option maxHeartbeats 400000 in
theorem display_u64_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufBytes outBytes : List (BitVec 8))
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hws_ok : ∀ (digitsPtr : BitVec 64),
      bufBytes.length + (formatDecimalNat v.toNat).length < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          digitsPtr .full (formatDecimalNat v.toNat) bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayU64StdoutSpec pl valPtr vdq v fmtPtr adapterPtr fdq adq lockPtr ldq
        reentrantPtr cap bufPtr flags prec bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [displayU64StdoutSpec, ptsToU64]
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 336 ∗ _) _
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32 ∧
      StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
      bufBytes.length + 20 < cap.toNat⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 336 ∗ ptsTo valPtr vdq (leBytes64 v) ∗
      ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
      stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hval_align, hfmt_align, hfmt_bnd, hf21, hf23, hab, hfit20⟩
  sym_stack_alloc 80
  sym_steps 11
  rw [hx1, ptsToUninit_add (addr := rb.sp - 80#64) (m := 12) (n := 20) (by decide)]
  have hsp_sub_toNat : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := BitVec.toNat_sub_of_le hsp_bound
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have hbuf_toNat : ((rb.sp - 80#64) + 12#64).toNat = rb.sp.toNat - 80 + 12 := by
    rw [BitVec.toNat_add, hsp_sub_toNat, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 80) + 12 < 2 ^ 64; omega)]
    rfl
  have hbuf_bnd : ((rb.sp - 80#64) + 12#64).toNat + 20 ≤ 2 ^ 64 := by omega
  have hinner_ok := fmt_inner_atom_ok onExit pl ctx v ((rb.sp - 80#64) + 12#64) hcode_inner hlut
  sym_call hinner_ok
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 (20 - (formatDecimalNat v.toNat).length)) (by sep_frame)
  intro hx0_inner
  rw [hx0_inner]
  sym_steps 6
  have hlen20 : (formatDecimalNat v.toNat).length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
  have hfit_dig : bufBytes.length + (formatDecimalNat v.toNat).length < cap.toNat := by omega
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 20#64) = 20#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      sub_twenty_sub_len hlen20]
  have hdig_bnd :
      ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat +
        (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
    have hoff_lt : 12 + (20 - (formatDecimalNat v.toNat).length) < 2 ^ 64 := by omega
    have hadd :
        ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat =
          (rb.sp - 80#64).toNat + (12 + (20 - (formatDecimalNat v.toNat).length)) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
          Nat.mod_eq_of_lt (by omega)]
    omega
  have hw1_tr : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
  have hpad_invs : PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
      flags ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length)))
      (formatDecimalNat v.toNat) bufBytes :=
    ⟨hfmt_align, hfmt_bnd, hdig_bnd, hf21, hf23, hab, hfit_dig⟩
  have hpad_ok : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralStdoutSpec pl fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
        flags prec ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length)))
        .full (formatDecimalNat v.toNat) bufBytes outBytes) := by
    rw [hsym_pad]
    exact pad_integral_stdout_atom_ok fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
      flags prec ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length)))
      .full (formatDecimalNat v.toNat) bufBytes outBytes
      hvtab hcode_pad hcode_wp hven_wp
      (hws_ok ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))) hfit_dig)
  sym_call hpad_ok
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_pad
  simp only [disp_off_56, Pure.lineWriterStep_formatDecimalNat]
  apply Reaches.bupd_left (bupd_reclaim_after_regs (Rest :=
    StackBelow (rb.sp - 80#64) (336 - 80) ∗
    ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x21) ∗
    ptsToUninit (rb.sp - 80#64 + 56#64) 8 ∗
    ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsTo valPtr vdq (leBytes64 v) ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
      (bufBytes ++ formatDecimalNat v.toNat) outBytes)
    (rb.sp - 80#64) (off := 20 - (formatDecimalNat v.toNat).length)
    (formatDecimalNat v.toNat) (by omega) (by sep_cancel))
  sym_steps 4
  sym_stack_free
  rw [hx0_pad]
  sym_ret

end VerifiedLibraries.RustStd

end
