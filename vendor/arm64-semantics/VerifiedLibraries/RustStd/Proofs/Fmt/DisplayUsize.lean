/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
import ProofLib.VDec.V2
import VerifiedLibraries.RustStd.Generated.DisplayUsizeDecomp

/-!
# `<usize / u64 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize`)

Verifies `rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom`,
which implements both:
- `@[fn_spec "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"]` (`<usize as Display>::fmt`)
- `@[fn_spec "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"]` (`<u64 as Display>::fmt`)

Loads `*valPtr`, formats its decimal representation into a 20-byte stack scratch buffer via
`_fmt_inner`, and delegates to `Formatter::pad_integral` on the unpadded non-negative fast path.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract for `<usize / u64 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
@[expose] def displayU64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 80 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayU64Spec

private def abiToCallSpec (nArgs : Nat) (s : AbiSpec) : AtomSep.ABI.V2.CallSpec :=
  let regsOf (xs : List AtomSep.ABI.V2.AbiVal) : MachineRegs :=
    { x0 := AtomSep.ABI.V2.CallSpec.a64 xs 0, x1 := AtomSep.ABI.V2.CallSpec.a64 xs 1,
      x2 := AtomSep.ABI.V2.CallSpec.a64 xs 2, x3 := AtomSep.ABI.V2.CallSpec.a64 xs 3,
      x4 := AtomSep.ABI.V2.CallSpec.a64 xs 4, x5 := AtomSep.ABI.V2.CallSpec.a64 xs 5 }
  { sig := AtomSep.ABI.V2.CallSig.c nArgs 1 s.stackNeed
    pre := fun args => s.pre (regsOf args)
    post := fun args rets => s.post (regsOf args) { x0 := AtomSep.ABI.V2.CallSpec.a64 rets 0 } }

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch20 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s 20 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.refl _

/-- Atom-level verification of `<usize / u64 as core::fmt::Display>::fmt`. -/
theorem display_u64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  open AtomSep.ABI.V2 AtomSep.IPM VDec.V2 VerifiedLibraries.RustStd.Generated.DisplayUsizeDecomp in
  have hven : ctx ⊢ AtomVeneersLoaded
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => by
      simp only [displayUsize_relocs_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption)
  let dispSpec := abiToCallSpec 2 (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s)
  refine liftFn_abiCallOk_decompiled
    rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom
    displayUsizeMachCFG displayUsizeHints displayUsizeIR dispSpec
    hcode_disp hven displayUsize_decompiled ?_
    (hchkSpec := by
      simp [dispSpec, abiToCallSpec, displayU64Spec,
        VDec.V2.checkFnCallSpec, VDec.Lift.FrameLayout.allAllocasNonNull,
        displayUsizeMachCFG, displayUsizeHints, displayUsizeIR, CallSig.c, RegLoc.gprs]
      decide)
  v2_start
  dsimp only [dispSpec, abiToCallSpec, displayU64Spec, ptsToU64, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iDestruct H1 as [%hpre hVal hFmt hRecv]
  rcases hpre with ⟨hx0, hx1, hval_align, hfmt_align, hfmt_bnd, hf21, hf23⟩
  subst a0 a1
  have hbuf_bnd : (allocaBase 0).toNat + 20 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 20 rfl).2 (by decide)
  wp_steps
  -- Call `_fmt_inner(v, allocaBase 0, 20#64)` (SymId 1)
  let innerSpec := abiToCallSpec 3 (fmtInnerU64Spec v (allocaBase 0))
  iDestruct (fnSpecAt_of_abiCallOk_conseq (spec := innerSpec) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fmt_inner_atom_ok onExit pl ctx v (allocaBase 0) hcode_inner hlut)) as #hInner
  have hchk_inner : (CallCfg.ofFn pl displayUsizeMachCFG displayUsizeHints
      (dispSpec.sig.stackNeed - displayUsizeHints.layout.frameSize) dispSpec.sig.flavor).checkCall
      (some 1) 3 1 innerSpec.sig = true := by
    simp [dispSpec, innerSpec, abiToCallSpec, displayU64Spec, fmtInnerU64Spec,
      CallCfg.ofFn, CallCfg.checkCall, symSigOfSigs, symSigMatches,
      displayUsizeMachCFG, displayUsizeHints, CallSig.c, CallSig.fitsCall, RegLoc.gprs]
    exact ⟨Nat.le_trans (by decide : 16 ≤ 160) (Nat.le_max_left 160 vt.stackNeed), rfl⟩
  wp_call innerSpec
  iSplitL []
  · rw [show rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId =
        rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id from rfl]
    iExact #hInner
  iSplitL [H11]
  · dsimp only [innerSpec, abiToCallSpec, fmtInnerU64Spec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iFrame!
  iIntros %r0 hInnerPost
  dsimp only [innerSpec, abiToCallSpec, fmtInnerU64Spec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iDestruct hInnerPost as [%hr0 hUninit hDigits]
  subst r0
  wp_steps
  -- Call `Formatter::pad_integral` (SymId 0)
  let digits := formatDecimalNat v.toNat
  have hlen1 : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length v.isLt).1
  have hlen20 : digits.length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
  let padSpec := abiToCallSpec 6 (padIntegralSpec vt fmtPtr dataPtr fdq flags prec
    (allocaBase 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits s)
  iDestruct (fnSpecAt_of_abiCallOk_conseq (spec := padSpec) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
      (allocaBase 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits s
      hsym_pad hcode_pad hcode_wp hven_wp)) as #hPad
  have hchk_pad : (CallCfg.ofFn pl displayUsizeMachCFG displayUsizeHints
      (dispSpec.sig.stackNeed - displayUsizeHints.layout.frameSize) dispSpec.sig.flavor).checkCall
      (some 0) 6 1 padSpec.sig = true := by
    simp [dispSpec, padSpec, abiToCallSpec, displayU64Spec, padIntegralSpec,
      CallCfg.ofFn, CallCfg.checkCall, symSigOfSigs, symSigMatches,
      displayUsizeMachCFG, displayUsizeHints, CallSig.c, CallSig.fitsCall, RegLoc.gprs]
    rfl
  wp_call padSpec
  iSplitL [hFmt hDigits hRecv]
  · dsimp only [padSpec, abiToCallSpec, padIntegralSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iFrame!
    exact ⟨rfl, sub_twenty_sub_len hlen20, hfmt_align, by omega, by omega, hf21, hf23⟩
  iIntros %ret hPadPost
  dsimp only [padSpec, abiToCallSpec, padIntegralSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iDestruct hPadPost as [hFmt' hDigits' hRes]
  iMod (reclaim_scratch20 (allocaBase 0) (off := 20 - digits.length) digits (by omega))
    with [hUninit hDigits'] as hAlloca
  wp_ret

/-- Symbol-level `AbiCallOk` for `<usize as core::fmt::Display>::fmt`. -/
@[fn_spec "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"]
theorem display_usize_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

/-- Symbol-level `AbiCallOk` for `<u64 as core::fmt::Display>::fmt`. -/
@[fn_spec "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"]
theorem display_u64_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt")
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

end VerifiedLibraries.RustStd
