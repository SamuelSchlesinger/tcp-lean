/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt

/-!
# Parameterized `std::io::stdio::_print` (`Io.PrintBase`)

Layout-independent verification of `std::io::stdio::_print`
(`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print`, `rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom`),
parameterized over `hfmt` (`coreFmtWriteTargetSpec`):

1. `stdio_print_at_40`: shared join-point continuation at `+0x40` once `STDOUT` is initialized.
2. `stdio_print_ready_atom_ok` / `stdio_print_ready_sym_ok`: fast path when `STDOUT` is already
   initialized (`Once.state = 0#32` at `+56`).
3. `stdio_print_first_atom_ok` / `stdio_print_first_sym_ok`: cold-start path from uninitialized
   `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap`, running `OnceLock<Stdout>::initialize`
   (`stdout`) to allocate the 1024-byte `LineWriter` buffer and then formatting into `STDOUT`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

abbrev stdioPrintAtom : CodeAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom
abbrev stdioPrintSym : String := "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print"

attribute [local simp]
  printToBufferIfCaptureUsedSpec_frameX16 printToBufferIfCaptureUsedSpec_frameX30
  stdoutInitializeIncompleteSpec_frameX16 stdoutInitializeIncompleteSpec_frameX30
  stdoutWriteFmtSpec_frameX16 stdoutWriteFmtSpec_frameX30
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  coreFmtWriteTargetSpec_frameX16 coreFmtWriteTargetSpec_frameX30

private theorem sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega

private theorem sp_sub96_slots {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hcap : 96 ≤ sp.toNat) :
    (sp - 96#64).toNat % 16 = 0 ∧
    (sp - 96#64 + 16#64).toNat % 8 = 0 ∧
    (sp - 96#64 + 32#64).toNat % 8 = 0 := by
  let M := 2 ^ 64; have hspM : sp.toNat < M := sp.isLt
  have hsub : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp.toNat; omega))]; rfl
  have ha16 : (sp - 96#64 + 16#64).toNat = sp.toNat - 80 := by
    rw [BitVec.toNat_add, hsub, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (show sp.toNat - 96 + 16 < M by omega)]; omega
  have ha32 : (sp - 96#64 + 32#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_add, hsub, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (show sp.toNat - 96 + 32 < M by omega)]; omega
  exact ⟨by omega, by omega, by omega⟩

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-! ## 1. Shared Join-Point Continuation at `+0x40` -/

/-- Pure register-preservation bundle across calls prior to `+0x40` in `stdio::_print`. -/
def PrintSavedFrom (rb : MachineRegs) (templatePtr argsPtr : BitVec 64)
    (rc : MachineRegs) : Prop :=
  rc.x19 = argsPtr ∧ rc.x20 = templatePtr ∧
  rc.x21 = rb.x21 ∧ rc.x22 = rb.x22 ∧ rc.x23 = rb.x23 ∧ rc.x24 = rb.x24 ∧
  rc.x25 = rb.x25 ∧ rc.x26 = rb.x26 ∧ rc.x27 = rb.x27 ∧ rc.x28 = rb.x28 ∧
  rc.sp = rb.sp - 96#64 ∧
  rc.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rc.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rc.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rc.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rc.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rc.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rc.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rc.simd.v15.truncate 64 = rb.simd.v15.truncate 64

set_option maxHeartbeats 400000 in
/-- Join-point continuation of `stdio::_print` at `+0x40` (`STDOUT` initialized), parameterized
    over `hwf` for `<&Stdout as Write>::write_fmt`. -/
theorem stdio_print_at_40 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb rc : MachineRegs)
    (templatePtr argsPtr : BitVec 64) (scratch16 : List (BitVec 8)) (hscr : scratch16.length = 16)
    (topSubNeed wfNeed : Nat) (wfPre wfPost tailFrame : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 96 + topSubNeed ≤ rb.sp.toNat)
    (hwf_le : wfNeed ≤ topSubNeed) (hsaved : PrintSavedFrom rb templatePtr argsPtr rc)
    (hwf : ∀ (selfRefPtr stdoutStructPtr : BitVec 64),
      selfRefPtr = rb.sp - 96#64 + 32#64 → stdoutStructPtr = rb.sp - 96#64 + 16#64 →
      selfRefPtr.toNat % 8 = 0 → stdoutStructPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
        ({ stackNeed := wfNeed
           pre := fun r =>
             ⌜r.x0 = selfRefPtr ∧ r.x1 = templatePtr ∧ r.x2 = argsPtr⌝ ∗
             ptsToU64 selfRefPtr .full stdoutStructPtr ∗
             ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPre
           post := fun _ r' =>
             ⌜r'.x0 = 0#64⌝ ∗
             ptsToU64 selfRefPtr .full stdoutStructPtr ∗
             ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPost })) :
    let sp0 := rb.sp - 96#64
    Reaches onExit (pl.atomAddr stdioPrintAtom.id + 0x40#64)
      (ctx ∗ regsOwn rc ∗ StackBelow sp0 topSubNeed ∗
        ptsTo sp0 .full scratch16 ∗ ptsToUninit (sp0 + 16#64) 48 ∗
        ptsTo (sp0 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp0 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        wfPre ∗ tailFrame)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (96 + topSubNeed) ∗ (wfPost ∗ tailFrame)) := by
  intro sp0
  obtain ⟨hsp96, hslot16_al, hslot32_al⟩ := sp_sub96_slots hsp (by omega)
  rcases hsaved with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsp_rc,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrc_eq : rc = { rc with x19 := argsPtr, x20 := templatePtr, sp := sp0 } := by
    cases rc; dsimp only at hx19 hx20 hsp_rc; subst hx19 hx20 hsp_rc; rfl
  let callSpec : AbiSpec :=
    { stackNeed := wfNeed
      pre := fun r =>
        ⌜r.x0 = sp0 + 32#64 ∧ r.x1 = templatePtr ∧ r.x2 = argsPtr⌝ ∗
        ptsToU64 (sp0 + 32#64) .full (sp0 + 16#64) ∗
        ptsToU64 (sp0 + 16#64) .full (stdoutGlobalAddr pl) ∗ wfPre
      post := fun _ r' =>
        ⌜r'.x0 = 0#64⌝ ∗
        ptsToU64 (sp0 + 32#64) .full (sp0 + 16#64) ∗
        ptsToU64 (sp0 + 16#64) .full (stdoutGlobalAddr pl) ∗ wfPost }
  have hwf_call : AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx callSpec :=
    hwf (sp0 + 32#64) (sp0 + 16#64) rfl rfl hslot32_al hslot16_al
  have hwf_x16 : callSpec.FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hwf_x30 : callSpec.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  dsimp only [callSpec] at hwf_call hwf_x16 hwf_x30
  rw [hrc_eq]
  sym_steps 8
  norm_regs
  sym_call hwf_call
  rcases hcs with ⟨_, _, hx21_w, hx22_w, hx23_w, hx24_w, hx25_w, hx26_w, hx27_w, hx28_w, _, hsp_w,
    hd8_w, hd9_w, hd10_w, hd11_w, hd12_w, hd13_w, hd14_w, hd15_w⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_wf
  have hrb_ret : rb_ret = { rb_ret with x0 := 0#64, sp := sp0 } := by
    cases rb_ret; dsimp only at hx0_wf hsp_w; subst hx0_wf hsp_w; rfl
  rw [hrb_ret]
  sym_branch hcbnz_wf
  refine uninit_of_ptsTo_left (addr := sp0) (n := 16) (by sep_frame; exact Entails.rfl) hscr ?_
  refine uninit_of_ptsTo_left (addr := sp0 + 16#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine uninit_of_ptsTo_left (addr := sp0 + 32#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  sym_steps 3
  dsimp only [sp0]
  have hx21' := hx21_w.trans hx21; have hx22' := hx22_w.trans hx22
  have hx23' := hx23_w.trans hx23; have hx24' := hx24_w.trans hx24
  have hx25' := hx25_w.trans hx25; have hx26' := hx26_w.trans hx26
  have hx27' := hx27_w.trans hx27; have hx28' := hx28_w.trans hx28
  simp only [BitVec.sub_add_cancel]
  sym_stack_free
  have hd8' := hd8_w.trans hd8; have hd9' := hd9_w.trans hd9
  have hd10' := hd10_w.trans hd10; have hd11' := hd11_w.trans hd11
  have hd12' := hd12_w.trans hd12; have hd13' := hd13_w.trans hd13
  have hd14' := hd14_w.trans hd14; have hd15' := hd15_w.trans hd15
  sym_ret

/-! ## 2. Parameterized `stdio::_print` Contracts (`ready` & `first`) -/

/-- Pure layout and thread-ID invariants for `stdio::_print` when `STDOUT` is initialized. -/
def StdioPrintReadyInvs (pl : LinkPlacement) (tp tid : BitVec 64) : Prop :=
  tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48

/-- Parameterized ABI contract for `stdio::_print` when `STDOUT` is already initialized
    (`Once.state = 0#32` at `STDOUT + 56`). -/
def stdioPrintReadySpec (pl : LinkPlacement) (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 224 + fmtNeed
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintReadyInvs pl tp tid⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost

#derive_abi_frames stdioPrintReadySpec

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

set_option maxHeartbeats 400000 in
/-- Atom-level proof of `stdio::_print` on initialized `STDOUT` (`Once.state = 0#32`),
    parameterized over `hfmt`. -/
theorem stdio_print_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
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
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintReadySpec pl templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
        fmtNeed fmtPre fmtPost) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdioPrintReadySpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintReadyInvs pl tp tid) (by sep_frame)
  rintro ⟨hx0, hx1, htid_ne0, htls_al, hstd_al, hstd_bnd48⟩
  apply Reaches.assert_pure (φ := 224 + fmtNeed ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp96 := sp_sub_aligned 96 (by decide) hsp (by omega) (by decide)
  have hstd56_al := stdoutGlobal_once_align hstd_al hstd_bnd48
  have hstd_bnd64 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 := by omega
  have hcap_call := print_to_buffer_if_capture_used_atom_ok (onExit := onExit) dqCap hcode_cap
  have hrb_in : rb = { rb with x0 := templatePtr, x1 := argsPtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  conv in (regsOwn rb) => rw [hrb_in]
  sym_stack_alloc 96
  sym_steps 9
  norm_regs
  sym_call hcap_call
  rcases hcs with ⟨hx19_c, hx20_c, hx21_c, hx22_c, hx23_c, hx24_c, hx25_c, hx26_c, hx27_c, hx28_c, _, hsp_c,
    hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_cap
  have hrb_cap : rb_ret = { rb_ret with x0 := 0#64, sp := rb.sp - 96#64 } := by
    cases rb_ret; dsimp only at hx0_cap hsp_c; subst hx0_cap hsp_c; rfl
  rw [hrb_cap]
  sym_branch htbnz_cap
  sym_steps 1
  rw [resolve_stdoutGlobal56 pl]
  sym_steps 1
  sym_branch hcbnz_once
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc_def => ?_
  have hsaved : PrintSavedFrom rb templatePtr argsPtr rc := by
    subst hrc_def; dsimp only [PrintSavedFrom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | rfl | assumption
  have h6 : BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) = 6#64 := rfl
  have hsub96 : 224 + fmtNeed - 96 = 128 + fmtNeed := by omega
  rw [h6, hsub96]
  have hcont := stdio_print_at_40 rb rc templatePtr argsPtr
    (leBytes64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId) ++ leBytes64 6#64)
    (by simp [leBytes64]) (128 + fmtNeed) (128 + fmtNeed)
    (tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre)
    (tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost)
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32)
    hcode hven_wf hsp (by omega) (Nat.le_refl _) hsaved
    (fun selfRefPtr stdoutStructPtr _ _ href_al hstr_al => by
      have hwf_raw := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        .full .full dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost
        hsym_wf hcode_wf hcas4 hswp4 hven_wf_cas hven_wf_fw hven_wf_swp hfmt
      refine AbiCallOk.conseq ?_ ?_ ?_ hwf_raw
      · exact Nat.le_refl _
      · intro r
        dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre]
        have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
          ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, hstd_bnd64⟩
        apply pure_sepConj_elim_left; rintro ⟨hr0, hr1, hr2⟩
        have hp : ⌜r.x0 = selfRefPtr ∧ r.x1 = templatePtr ∧ r.x2 = argsPtr ∧
            StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ = (emp : SepProp) := by
          simp [hr0, hr1, hr2, hinvs]
        rw [hp]; sep_cancel
      · intro _ _; dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPost]; sep_cancel)
  dsimp only at hcont
  have hstack_eq : 96 + (128 + fmtNeed) = 224 + fmtNeed := by omega
  rw [hstack_eq] at hcont
  refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hcont)
  intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
  apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
  sep_cancel

theorem stdio_print_ready_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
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
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintReadySpec pl templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
        fmtNeed fmtPre fmtPost) := by
  rw [hsym]
  exact stdio_print_ready_atom_ok templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
    fmtNeed fmtPre fmtPost hcode hcode_cap hcode_wf hsym_wf hcas4 hswp4
    hven_cap hven_wf hven_wf_cas hven_wf_fw hven_wf_swp hfmt

/-- Pure invariants for `stdio::_print` on first call (uninitialized `STDOUT`). -/
def StdioPrintFirstInvs (pl : LinkPlacement) (tp tid : BitVec 64)
    (physAvail slotsAvail : Nat) : Prop :=
  stdoutGlobalAddr pl ≠ 0#64 ∧ tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
  Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail

/-- Parameterized ABI contract for `stdio::_print` starting from uninitialized
    `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap physAvail slotsAvail`. -/
def stdioPrintFirstSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 96 + Nat.max (176 + allocStackNeed) (128 + fmtNeed)
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintFirstInvs pl tp tid physAvail slotsAvail⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ fmtPre
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    StdoutInstanceReady pl m outBuf ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ fmtPost

#derive_abi_frames stdioPrintFirstSpec

private theorem reaches_split_stdoutGlobal_rwInit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ RWDataAtomInit stdoutGlobalAtom pl ∗ R)
    (hk : (stdoutGlobalAddr pl).toNat % 8 = 0 → (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 →
      Reaches onExit pc
        (StdoutPayloadZero pl ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
          ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (stdoutGlobal_rwInit_split pl))) ?_
  refine Reaches.mono_pre (by simp only [sepConj_assoc]; exact Entails.rfl)
    (Reaches.pure_left fun hp => ?_)
  exact Reaches.mono_pre (by sep_cancel) (hk hp.1 hp.2)

private theorem elim_pure_left_of_perm {φ : Prop} {P Q R : SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left hk)

theorem pack_stdoutPayloadReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (outBuf : List (BitVec 8))
    {P Q R : SepProp}
    (h1 : stdoutGlobalAddr pl ≠ 0#64) (h2 : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (h3 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) (b1 : bufPtr ≠ 0#64) (b2 : bufPtr.toNat % 16 = 0)
    (b3 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT)
    (b4 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64)
    (b5 : Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf)
    (hperm : P ⊢ (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗ R)
    (hrest : StdoutPayloadReady pl m outBuf ∗ R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (stdoutPayloadReady_of_refCell pl m bufPtr outBuf h1 h2 h3 b1 b2 b3 b4 b5))
    hrest)

set_option maxHeartbeats 400000 in
/-- Atom-level proof of `stdio::_print` from uninitialized `STDOUT` (`Once.state = 3#32`),
    parameterized over `hinit` (`OnceLock<Stdout>::initialize`) and `hfmt` (`core::fmt::write`). -/
theorem stdio_print_first_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp)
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
    (hfmt : ∀ (adapterPtr lockPtr bufPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 → bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
          (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
            ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintFirstSpec pl m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdioPrintFirstSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintFirstInvs pl tp tid physAvail slotsAvail)
    (by sep_frame)
  rintro ⟨hx0, hx1, hstd_ne0, htid_ne0, htls_al, hphys, hslots⟩
  refine reaches_split_stdoutGlobal_rwInit (by sep_frame; exact Entails.rfl) fun hstd_al hstd_bnd48 => ?_
  let topSubNeed := Nat.max (176 + allocStackNeed) (128 + fmtNeed)
  apply Reaches.assert_pure (φ := 96 + topSubNeed ≤ rb.sp.toNat)
    (by dsimp only [StackBelow, topSubNeed]; sep_frame); intro hsp_cap
  have hsp96 := sp_sub_aligned 96 (by decide) hsp (by omega) (by decide)
  have hstd56_al := stdoutGlobal_once_align hstd_al hstd_bnd48
  have hstd_bnd64 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 := by omega
  have hstd_le_va : (stdoutGlobalAddr pl).toNat ≤ 281474976710592 := by omega
  have hinit_le : 176 + allocStackNeed ≤ topSubNeed := Nat.le_max_left _ _
  have hcap_call := print_to_buffer_if_capture_used_atom_ok (onExit := onExit) dqCap hcode_cap
  have hrb_in : rb = { rb with x0 := templatePtr, x1 := argsPtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  conv in (regsOwn rb) => rw [hrb_in]
  sym_stack_alloc 96
  sym_steps 9
  norm_regs
  sym_call hcap_call
  rcases hcs with ⟨hx19_c, hx20_c, hx21_c, hx22_c, hx23_c, hx24_c, hx25_c, hx26_c, hx27_c, hx28_c, _, hsp_c,
    hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_cap
  let rc1 := rb_ret
  have hrc1 : rb_ret = { rc1 with x0 := 0#64, sp := rb.sp - 96#64 } := by
    dsimp only [rc1]; cases rb_ret; dsimp only at hx0_cap hsp_c; subst hx0_cap hsp_c; rfl
  rw [hrc1]
  sym_branch htbnz_cap
  sym_steps 1
  rw [resolve_stdoutGlobal56 pl]
  sym_steps 1
  sym_branch hcbnz_once
  norm_regs
  sym_call hinit
  rcases hcs with ⟨hx19_i, hx20_i, hx21_i, hx22_i, hx23_i, hx24_i, hx25_i, hx26_i, hx27_i, hx28_i, _, hsp_i,
    hd8_i, hd9_i, hd10_i, hd11_i, hd12_i, hd13_i, hd14_i, hd15_i⟩
  sym_steps 1
  dsimp only [StdoutInstanceReady]
  refine reaches_unpack_stdoutPayloadReady m [] (by sep_frame; exact Entails.rfl) ?_
  intro bufPtr _ _ _ hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 _
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc_def => ?_
  have hd8_f := hd8_i.trans hd8_c; have hd9_f := hd9_i.trans hd9_c
  have hd10_f := hd10_i.trans hd10_c; have hd11_f := hd11_i.trans hd11_c
  have hd12_f := hd12_i.trans hd12_c; have hd13_f := hd13_i.trans hd13_c
  have hd14_f := hd14_i.trans hd14_c; have hd15_f := hd15_i.trans hd15_c
  have hsaved : PrintSavedFrom rb templatePtr argsPtr rc := by
    subst hrc_def; dsimp only [PrintSavedFrom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | rfl | assumption
  have h6 : BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) = 6#64 := rfl
  have hsub96 : 96 + topSubNeed - 96 = topSubNeed := Nat.add_sub_cancel_left 96 topSubNeed
  rw [h6, hsub96]
  have hcont := stdio_print_at_40 rb rc templatePtr argsPtr
    (leBytes64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId) ++ leBytes64 6#64)
    (by simp [leBytes64])
    topSubNeed (128 + fmtNeed)
    (tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      (stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre))
    (tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
        stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost))
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP))
    hcode hven_wf hsp hsp_cap (Nat.le_max_right _ _) hsaved
    (fun selfRefPtr stdoutStructPtr _ _ href_al hstr_al => by
      have hwf_raw := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        .full .full dqTp dqTid dqLse lseFlag fmtNeed
        (stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
        (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost)
        hsym_wf hcode_wf hcas4 hswp4 hven_wf_cas hven_wf_fw hven_wf_swp
        (fun adapterPtr lockPtr had_eq had_al hlk_al => by
          have hc := hfmt adapterPtr lockPtr bufPtr had_eq had_al hlk_al hbuf_ne0 hbuf_al16 hbuf_bnd64
          refine AbiCallOk.conseq ?_ ?_ ?_ hc
          · exact Nat.le_refl _
          · intro _; dsimp only [coreFmtWriteTargetSpec]; sep_cancel
          · intro _ _
            dsimp only [coreFmtWriteTargetSpec]
            apply sepConj_mono_right
            apply pure_sepConj_elim_left; intro hinv_out
            have hp_inv : ⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ = (emp : SepProp) := by
              simp only [hinv_out, pure_true]
            rw [hp_inv]; sep_cancel)
      refine AbiCallOk.conseq ?_ ?_ ?_ hwf_raw
      · exact Nat.le_refl _
      · intro r
        dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre]
        have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
          ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, hstd_bnd64⟩
        apply pure_sepConj_elim_left; rintro ⟨hr0, hr1, hr2⟩
        have hp : ⌜r.x0 = selfRefPtr ∧ r.x1 = templatePtr ∧ r.x2 = argsPtr ∧
            StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ = (emp : SepProp) := by
          simp [hr0, hr1, hr2, hinvs]
        rw [hp]; sep_cancel
      · intro _ _; dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPost]; sep_cancel)
  dsimp only at hcont
  refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hcont)
  intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
  apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
  refine elim_pure_left_of_perm (φ := Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf)
    (by sep_frame; exact Entails.rfl) fun hinv_out => ?_
  refine pack_stdoutPayloadReady m bufPtr outBuf
    hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hinv_out
    (by sep_frame; exact Entails.rfl) ?_
  sep_cancel

theorem stdio_print_first_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp)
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
    (hfmt : ∀ (adapterPtr lockPtr bufPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 → bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
          (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
            ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintFirstSpec pl m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost) := by
  rw [hsym]
  exact stdio_print_first_atom_ok m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
    physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost
    hcode hcode_cap hcode_wf hsym_wf hinit hcas4 hswp4
    hven_cap hven_wf hven_init hven_wf_cas hven_wf_fw hven_wf_swp hfmt

end VerifiedLibraries.RustStd

end
