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
public import VerifiedLibraries.RustStd.Proofs.Io.PrintReady

/-!
# `std::io::stdio::_print` (`Io.Print`)

Layout-independent verification of `std::io::stdio::_print`
(`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print`, `rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom`):

1. **Parameterized over `hfmt` (`coreFmtWriteTargetSpec`)** (re-exported from `Io.PrintBase`):
   - `stdio_print_ready_atom_ok` / `stdio_print_ready_sym_ok`: fast path when `STDOUT` is
     already initialized (`Once.state = 0#32` at `+56`).
   - `stdio_print_first_atom_ok` / `stdio_print_first_sym_ok`: cold-start path from
     uninitialized `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap`, running
     `OnceLock<Stdout>::initialize` (`stdout`) to allocate the 1024-byte `LineWriter` buffer
     and then formatting into `STDOUT`.
2. **End-to-end `u64` / `usize` decimal + newline instantiations**:
   - `stdio_print_u64_ready_sym_ok` (re-exported from `Io.PrintReady`): starting from
     `StdoutInstanceReady pl m []`, appends `formatDecimalNat v.toNat ++ [0x0a#8]` to
     `stdoutStream` and leaves `StdoutInstanceReady pl m []`.
   - `@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print"]` `stdio_print_u64_first_sym_ok`:
     starting from `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap`, initializes `STDOUT` to
     `StdoutInstanceReady pl m []` and flushes `formatDecimalNat v.toNat ++ [0x0a#8]`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## End-to-End Cold-Start `u64` / `usize` Decimal + Newline Instantiation -/

/-- Pure invariants for `stdio::_print` first call (uninitialized `STDOUT`) on `u64`/`usize`. -/
def StdioPrintU64FirstInvs (pl : LinkPlacement)
    (templatePtr argsPtr valPtr tp tid : BitVec 64)
    (physAvail slotsAvail : Nat) : Prop :=
  stdoutGlobalAddr pl ≠ 0#64 ∧
  templatePtr.toNat + 4 ≤ 2 ^ 64 ∧
  argsPtr.toNat % 8 = 0 ∧
  valPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
  Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail

/-- ABI contract for `stdio::_print` starting from uninitialized `RWDataAtomInit stdoutGlobalAtom pl`
    + `m.Heap`, initializing `STDOUT` to `StdoutInstanceReady pl m []` and flushing `u64`/`usize` + `"\n"`. -/
def stdioPrintU64FirstSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 96 + Nat.max (176 + allocStackNeed) 576
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧
      rb.x1 = argsPtr ∧
      StdioPrintU64FirstInvs pl templatePtr argsPtr valPtr tp tid physAvail slotsAvail⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    m.Heap physAvail slotsAvail ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutStream outBytes
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    StdoutInstanceReady pl m [] ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ [0x0a#8]))

#derive_abi_frames stdioPrintU64FirstSpec

private theorem stdoutGlobal_rwInit_bounds {pl : LinkPlacement} {P R : SepProp}
    (hperm : P ⊢ RWDataAtomInit stdoutGlobalAtom pl ∗ R) :
    P ⊢ ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ := by
  refine Entails.trans hperm (Entails.trans (sepConj_elim_left _ _) ?_)
  exact Entails.trans (stdoutGlobal_rwInit_split pl) (sepConj_elim_left _ _)

/-- End-to-end cold-start `stdio::_print` contract from uninitialized `STDOUT`, initializing
    `StdoutInstanceReady pl m []` and flushing `formatDecimalNat v.toNat ++ [0x0a#8]` to `stdoutStream`. -/
@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print"]
theorem stdio_print_u64_first_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (outBytes : List (BitVec 8))
    (hsym : pl.symAddr stdioPrintSym = pl.atomAddr stdioPrintAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hinit : AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_init : pl.veneerAt stdioPrintAtom.id 0x78 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64FirstSpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail allocStackNeed outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdioPrintU64FirstSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧
      StdioPrintU64FirstInvs pl templatePtr argsPtr valPtr tp tid physAvail slotsAvail)
    (by sep_frame)
  rintro ⟨hx0, hx1, hstd_ne0, htpl_bnd, hargs_al, hval_al, htid_ne0, htls_al, hphys, hslots⟩
  apply Reaches.assert_pure
    (φ := (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (stdoutGlobal_rwInit_bounds (by sep_frame; exact Entails.rfl))
  rintro ⟨hstd_al, hstd_bnd48⟩
  let fmtPre : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutStream outBytes
  let fmtPost : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    ptsToU64 valPtr valDq v ∗
    stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ [0x0a#8]))
  have hgen := stdio_print_first_sym_ok m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
    physAvail slotsAvail allocStackNeed 448 [] fmtPre fmtPost
    hsym hcode hcode_cap hcode_wf hsym_wf hinit hcas4 hswp4
    hven_cap hven_wf hven_init hven_wf_cas hven_wf_fw hven_wf_swp
    (fun adapterPtr lockPtr bufPtr _ had_al hlk_al _ _ hbuf_bnd64 => by
      have hbnds : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
        ⟨had_al, hlk_al, hstd_al, by omega,
          by simpa [Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
      have hcore := core_fmt_write_u64_stdout_ok templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v adapterPtr .full lockPtr .full (stdoutGlobalAddr pl) 1024#64 bufPtr
        [] outBytes (Pure.LineWriterBufInv_init _) hfmt_fn_eq hdeps
      refine AbiCallOk.conseq ?_ ?_ ?_ hcore
      · exact Nat.le_refl _
      · intro _
        dsimp only [coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre, stdoutAdapterRecv, fmtPre]
        have hp : ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧
            valPtr.toNat % 8 = 0 ∧
            StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr ∧
            ([] : List (BitVec 8)).length + 21 < (1024#64 : BitVec 64).toNat⌝ = (emp : SepProp) := by
          simp [htpl_bnd, hargs_al, hval_al, hbnds]
        rw [hp]; sep_cancel
      · intro _ _
        dsimp only [coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, stdoutAdapterRecv, fmtPost,
          List.nil_append]
        have hp_inv : ⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP ([] : List (BitVec 8))⌝ =
            (emp : SepProp) := by
          simp only [Pure.LineWriterBufInv_init, pure_true]
        rw [hp_inv]; sep_cancel)
  have hrun := hgen rb (96 + Nat.max (176 + allocStackNeed) 576) hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
  · dsimp only [stdioPrintFirstSpec, fmtPre]
    have hinvs : StdioPrintFirstInvs pl tp tid physAvail slotsAvail :=
      ⟨hstd_ne0, htid_ne0, htls_al, hphys, hslots⟩
    have hp : ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧
        StdioPrintFirstInvs pl tp tid physAvail slotsAvail⌝ = (emp : SepProp) := by
      simp [hx0, hx1, hinvs]
    rw [hp]; sep_cancel
  · intro pc'
    apply sepConj_mono_right; apply sepExists_mono; intro rb'
    dsimp only [stdioPrintFirstSpec, fmtPost]
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    sep_cancel

end VerifiedLibraries.RustStd

end
