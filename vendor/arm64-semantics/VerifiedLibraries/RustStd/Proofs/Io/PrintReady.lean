/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt
public import VerifiedLibraries.RustStd.Proofs.Io.PrintBase

/-!
# Steady-State `std::io::stdio::_print` for `u64` / `usize` (`Io.PrintReady`)

End-to-end verification of `std::io::stdio::_print`
(`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print`) on an already-initialized
`StdoutInstanceReady pl m []`, formatting `u64` / `usize` decimal + `"\n"` and
appending `formatDecimalNat v.toNat ++ [0x0a#8]` to `stdoutStream`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Pure invariants for `stdio::_print` on `u64`/`usize` + `"\n"` (`StdoutInstanceReady`). -/
def StdioPrintU64ReadyInvs (pl : LinkPlacement)
    (templatePtr argsPtr valPtr tp tid : BitVec 64) : Prop :=
  templatePtr.toNat + 4 ≤ 2 ^ 64 ∧
  argsPtr.toNat % 8 = 0 ∧
  valPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0

/-- ABI contract for `stdio::_print` on `StdoutInstanceReady pl m []` formatting `u64`/`usize` + `"\n"`. -/
def stdioPrintU64ReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 672
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧
      rb.x1 = argsPtr ∧
      StdioPrintU64ReadyInvs pl templatePtr argsPtr valPtr tp tid⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    StdoutInstanceReady pl m [] ∗
    stdoutStream outBytes
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    StdoutInstanceReady pl m [] ∗
    stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ [0x0a#8]))

#derive_abi_frames stdioPrintU64ReadySpec

/-- End-to-end `stdio::_print` contract on `StdoutInstanceReady pl m []` for `u64`/`usize` + `"\n"`. -/
theorem stdio_print_u64_ready_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (outBytes : List (BitVec 8))
    (hsym : pl.symAddr stdioPrintSym = pl.atomAddr stdioPrintAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64ReadySpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdioPrintU64ReadySpec, StdoutInstanceReady]
  apply Reaches.assert_pure
    (φ := rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧
      StdioPrintU64ReadyInvs pl templatePtr argsPtr valPtr tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, htpl_bnd, hargs_al, hval_al, htid_ne0, htls_al⟩
  refine reaches_unpack_stdoutPayloadReady m [] (by sep_frame; exact Entails.rfl) ?_
  intro bufPtr hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
  let fmtPre : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    stdoutStream outBytes
  let fmtPost : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ [0x0a#8]))
  have hgen := stdio_print_ready_sym_ok templatePtr argsPtr tp tid dqCap .full dqTp dqTid dqLse lseFlag
    448 fmtPre fmtPost hsym hcode hcode_cap hcode_wf hsym_wf hcas4 hswp4
    hven_cap hven_wf hven_wf_cas hven_wf_fw hven_wf_swp
    (fun adapterPtr lockPtr _ had_al hlk_al => by
      have hbnds : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
        ⟨had_al, hlk_al, hstd_al, by omega,
          by simpa [Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
      have hcore := core_fmt_write_u64_stdout_ok templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v adapterPtr .full lockPtr .full (stdoutGlobalAddr pl) 1024#64 bufPtr
        [] outBytes (by simpa [Pure.STDOUT_BUF_CAP] using hbuf_inv) hfmt_fn_eq hdeps
      refine AbiCallOk.conseq ?_ ?_ ?_
        (AbiCallOk.frame (ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
          ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8)) hcore)
      · exact Nat.le_refl _
      · intro _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre, stdoutAdapterRecv, fmtPre]
        have hp : ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧
            valPtr.toNat % 8 = 0 ∧
            StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr ∧
            ([] : List (BitVec 8)).length + 21 < (1024#64 : BitVec 64).toNat⌝ = (emp : SepProp) := by
          simp [htpl_bnd, hargs_al, hval_al, hbnds]
        rw [hp]; sep_cancel
      · intro _ _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, stdoutAdapterRecv, fmtPost,
          List.nil_append]
        sep_cancel)
  have hrun := hgen rb 672 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
  · dsimp only [stdioPrintReadySpec, fmtPre]
    have hinvs : StdioPrintReadyInvs pl tp tid := ⟨htid_ne0, htls_al, hstd_al, hstd_bnd48⟩
    have hp : ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintReadyInvs pl tp tid⌝ =
        (emp : SepProp) := by simp [hx0, hx1, hinvs]
    rw [hp]; sep_cancel
  · intro pc'
    apply sepConj_mono_right; apply sepExists_mono; intro rb'
    dsimp only [stdioPrintReadySpec, fmtPost]
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    refine pack_stdoutPayloadReady m bufPtr []
      hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
      (by sep_frame; exact Entails.rfl) ?_
    sep_cancel

end VerifiedLibraries.RustStd

end
