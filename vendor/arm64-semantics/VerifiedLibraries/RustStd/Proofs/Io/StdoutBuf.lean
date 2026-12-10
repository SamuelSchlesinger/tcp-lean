/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufBase
import VerifiedLibraries.RustStd.Proofs.Io.StdinBuf
import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt
import VerifiedLibraries.RustStd.Proofs.Io.PrintBase

/-!
# Buffered `<Stdout as Write>` & `<&Stdout as Write>` (`VerifiedLibraries.RustStd.Proofs.Io.StdoutBuf`)

Verifies the top-level `std::io::Write` methods on `Stdout` and `&Stdout` over
`m : MallocngIface onExit pl`:
1. `<&Stdout as Write>::write_all` (`stdoutRefWriteAllSpec`, `stdout_ref_write_all_atom_ok`,
   `stdout_ref_write_all_sym_ok`).
2. `<Stdout as Write>::write_all` (`stdoutWriteAllSpec`, `stdout_write_all_atom_ok`,
   `stdout_write_all_sym_ok`).
3. `<&Stdout as Write>::flush` (`stdoutRefFlushSpec`, `stdout_ref_flush_atom_ok`,
   `stdout_ref_flush_sym_ok`).
4. `<Stdout as Write>::flush` (`stdoutFlushSpec`, `stdout_flush_atom_ok`,
   `stdout_flush_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  bufWriterFlushBufSpec_frameX16 bufWriterFlushBufSpec_frameX30
  stdoutLockWriteAllFromEmptySpec_frameX16 stdoutLockWriteAllFromEmptySpec_frameX30

abbrev stdoutRefWriteAllSym : String :=
  "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all"

abbrev stdoutRefWriteAllAtom : CodeAtom :=
  rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom

abbrev stdoutWriteAllSym : String :=
  "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_all"

abbrev stdoutWriteAllAtom : CodeAtom :=
  rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom

abbrev stdoutRefFlushSym : String :=
  "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush"

abbrev stdoutRefFlushAtom : CodeAtom :=
  rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom

abbrev stdoutFlushSym : String :=
  "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flush"

abbrev stdoutFlushAtom : CodeAtom :=
  rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom

/-! ## 1. `<&Stdout as Write>::write_all` & `<Stdout as Write>::write_all` -/

/-- Contract for `<&Stdout as Write>::write_all(selfRefPtr, strPtr, bs.length)` (`stackNeed = 352`). -/
@[expose] def stdoutRefWriteAllSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 352
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
      StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutRefWriteAllSpec

attribute [local simp] stdoutRefWriteAllSpec_frameX16 stdoutRefWriteAllSpec_frameX30

set_option maxHeartbeats 400000 in
theorem stdout_ref_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutRefWriteAllAtom pl)
    (hven_cas : pl.veneerAt stdoutRefWriteAllAtom.id 0xc8 = none)
    (hven_wa : pl.veneerAt stdoutRefWriteAllAtom.id 0xec = none)
    (hven_swp : pl.veneerAt stdoutRefWriteAllAtom.id 0x110 = none)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hlock_wa : ∀ (lockPtr bufPtr : BitVec 64),
      lockPtr.toNat % 8 = 0 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllFromEmptySpec lockPtr .full (stdoutGlobalAddr pl) bufPtr strPtr dq
          bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutRefWriteAllAtom.id) ctx
      (stdoutRefWriteAllSpec pl m selfRefPtr stdoutStructPtr strPtr tp tid
        dqRef dqStd dqTp dqTid dqLse dq lseFlag bs outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutRefWriteAllSpec, StdoutInstanceReady]
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, href_al, hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩
  apply Reaches.assert_pure (φ := 352 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  refine reaches_unpack_stdoutPayloadReady m [] (by sep_frame; exact Entails.rfl)
    fun bufPtr hstd_ne hstd_al hstd_bnd hbuf_ne hbuf_al hbuf_va hbuf_64 _hinv0 => ?_
  have hsp96 := stdio_sp_sub_aligned 96 (by decide) hsp (by omega) (by decide)
  have hslot8_al := stdout_sp_slot8_align 96 (by decide) (by decide) (by decide) hsp (by omega)
  obtain ⟨hstd8_al, hstd12_al, _, _, _, hstd56_bnd⟩ :=
    stdout_reentrant_fields_align hstd_al hstd_bnd
  have hbuf_1024 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  have hwa_call := hlock_wa (rb.sp - 96#64 + 8#64) bufPtr hslot8_al hbuf_1024
  have hrb_in : rb = { rb with x0 := selfRefPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  sym_stack_alloc 96
  rw [show regsOwn rb = regsOwn { rb with x0 := selfRefPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } from congrArg regsOwn hrb_in]
  sym_steps 17; sym_branch hcbz_tid
  · exfalso; exact htid_ne0 (eq_of_beq hcbz_tid)
  · sym_steps 2; sym_branch hbne_owner
    · sym_steps 4; norm_regs; sym_call hcas4
      rcases hcs with ⟨hx19_c, hx20_c, hx21_c, hx22_c, _, _, hx25_c, _, hx27_c, hx28_c, _, hsp_c,
        hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hx0_cas
      have hrb_cas : rb_ret =
          { rb_ret with x0 := 0#64, x19 := stdoutGlobalAddr pl,
                        x20 := BitVec.ofNat 64 bs.length, x21 := strPtr, x22 := 1#64,
                        x25 := tid, sp := rb.sp - 96#64 } := by
        cases rb_ret; dsimp only at hx0_cas hx19_c hx20_c hx21_c hx22_c hx25_c hsp_c
        subst hx0_cas hx19_c hx20_c hx21_c hx22_c hx25_c hsp_c; rfl
      rw [hrb_cas]; sym_steps 1; sym_branch hbne_cas; sym_steps 6; norm_regs; sym_call hwa_call
      rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        hd8_w, hd9_w, hd10_w, hd11_w, hd12_w, hd13_w, hd14_w, hd15_w⟩
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_wa
      have hcas_val : (if (0#32 == BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
          then BitVec.truncate 32 1#64 else 0#32) = 1#32 := rfl
      have h48 : rb.sp - 96#64 + 32#64 + 16#64 = rb.sp - 96#64 + 48#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h64 : rb.sp - 96#64 + 48#64 + 16#64 = rb.sp - 96#64 + 64#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h80 : rb.sp - 96#64 + 64#64 + 16#64 = rb.sp - 96#64 + 80#64 := by
        simp only [BitVec.add_assoc]; rfl
      (conv => arg 3; rw [hx0_wa, hcas_val, show BitVec.truncate 32 1#64 = 1#32 from rfl,
        h48, h64, h80])
      (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
      refine Reaches.exists_left fun flushed => Reaches.exists_left fun bufAfter => ?_
      apply Reaches.assert_pure
        (φ := flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter) (by sep_frame)
      rintro ⟨hfb, hinv⟩; sym_steps 3; sym_branch hbne_rc; sym_steps 4; norm_regs; sym_call hswp4
      rcases hcs with ⟨hx19_s, hx20_s, _, _, _, _, _, _, _, _, _, hsp_s,
        hd8_s, hd9_s, hd10_s, hd11_s, hd12_s, hd13_s, hd14_s, hd15_s⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
      intro hx0_swp
      have hrb_swp : rb_ret =
          { rb_ret with x0 := 1#64, x19 := stdoutGlobalAddr pl, x20 := 0#64,
                        sp := rb.sp - 96#64 } := by
        cases rb_ret; dsimp only at hx0_swp hx19_s hx20_s hsp_s
        subst hx0_swp hx19_s hx20_s hsp_s; rfl
      rw [hrb_swp]; sym_steps 3; sym_branch hbeq_swp
      refine stdio_uninit_of_ptsTo_left (addr := rb.sp - 96#64 + 8#64) (n := 8)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      sym_steps 6
      have hd8' := hd8_s.trans (hd8_w.trans hd8_c); have hd9' := hd9_s.trans (hd9_w.trans hd9_c)
      have hd10' := hd10_s.trans (hd10_w.trans hd10_c)
      have hd11' := hd11_s.trans (hd11_w.trans hd11_c)
      have hd12' := hd12_s.trans (hd12_w.trans hd12_c)
      have hd13' := hd13_s.trans (hd13_w.trans hd13_c)
      have hd14' := hd14_s.trans (hd14_w.trans hd14_c)
      have hd15' := hd15_s.trans (hd15_w.trans hd15_c)
      try simp only [stdio_readSlice16_word0, stdio_readSlice16_word8]
      sym_stack_free; sym_ret; refine Entails.trans ?_ (bupd_intro _)
      refine pack_stdoutPayloadReady m bufPtr bufAfter hstd_ne hstd_al hstd_bnd hbuf_ne hbuf_al
        hbuf_va hbuf_64 hinv (by sep_frame; exact Entails.rfl) ?_
      sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ flushed)
      refine Entails.trans ?_ (sepExists_intro _ bufAfter)
      rw [show (⌜flushed ++ bufAfter = bs⌝ : SepProp) = emp by simp [hfb]]; sep_cancel
    · exfalso; exact htid_ne0 (bne_eq_false_iff_eq.mp hbne_owner)

#derive_fn_specs sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all"
  from stdout_ref_write_all_atom_ok as stdout_ref_write_all_sym_ok

/-- Contract for `<Stdout as Write>::write_all(stdoutStructPtr, strPtr, bs.length)`
    (`stackNeed = 384`). -/
@[expose] def stdoutWriteAllSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = stdoutStructPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
      StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutWriteAllSpec

theorem stdout_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (stdoutStructPtr strPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse dq : Dfrac)
    (lseFlag : BitVec 8) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllAtom pl)
    (hven_ref : pl.veneerAt stdoutWriteAllAtom.id 0x14 = none)
    (href_wa : ∀ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr stdoutRefWriteAllSym) ctx
        (stdoutRefWriteAllSpec pl m selfRefPtr stdoutStructPtr strPtr tp tid
          .full dqStd dqTp dqTid dqLse dq lseFlag bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteAllAtom.id) ctx
      (stdoutWriteAllSpec pl m stdoutStructPtr strPtr tp tid
        dqStd dqTp dqTid dqLse dq lseFlag bs outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stdoutWriteAllSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = stdoutStructPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩
  apply Reaches.assert_pure (φ := 384 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp32 := stdio_sp_sub_aligned 32 (by decide) hsp (by omega) (by decide)
  have hslot8_al := stdout_sp_slot8_align 32 (by decide) (by decide) (by decide) hsp (by omega)
  have hcall : AbiCallOk onExit (pl.symAddr stdoutRefWriteAllSym) ctx
      { stackNeed := 352,
        post := (stdoutRefWriteAllSpec pl m (rb.sp - 32#64 + 8#64) stdoutStructPtr strPtr tp tid
          .full dqStd dqTp dqTid dqLse dq lseFlag bs outBytes).post,
        pre := fun r => ⌜r.x0 = rb.sp - 32#64 + 8#64 ∧ r.x1 = strPtr ∧
            r.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsToU64 (rb.sp - 32#64 + 8#64) .full stdoutStructPtr ∗
          ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
          tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes } := by
    refine AbiCallOk.conseq
      (spec := stdoutRefWriteAllSpec pl m (rb.sp - 32#64 + 8#64) stdoutStructPtr strPtr tp tid
        .full dqStd dqTp dqTid dqLse dq lseFlag bs outBytes)
      (Nat.le_refl 352) (fun _ => ?_) (fun _ _ => Entails.rfl)
      (href_wa (rb.sp - 32#64 + 8#64) hslot8_al)
    exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
      pure_sepConj_intro_left
        ⟨h0, h1, h2, hslot8_al, hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩ Entails.rfl
  have hrb_in : rb = { rb with x0 := stdoutStructPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  sym_stack_alloc 32
  rw [show regsOwn rb = regsOwn { rb with x0 := stdoutStructPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } from congrArg regsOwn hrb_in]
  sym_steps 5; norm_regs; sym_call hcall
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, hsp_c,
    hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_c
  have hrb_c : rb_ret = { rb_ret with x0 := 0#64, sp := rb.sp - 32#64 } := by
    cases rb_ret; dsimp only at hx0_c hsp_c; subst hx0_c hsp_c; rfl
  rw [hrb_c]
  refine stdio_uninit_of_ptsTo_left (addr := rb.sp - 32#64 + 8#64) (n := 8)
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  sym_steps 2; sym_stack_free; sym_ret

#derive_fn_specs sym "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_all"
  from stdout_write_all_atom_ok as stdout_write_all_sym_ok

/-! ## 2. `<&Stdout as Write>::flush` & `<Stdout as Write>::flush` -/

/-- Contract for `<&Stdout as Write>::flush(selfRefPtr)` (`stackNeed = 208`). -/
@[expose] def stdoutRefFlushSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames stdoutRefFlushSpec

attribute [local simp] stdoutRefFlushSpec_frameX16 stdoutRefFlushSpec_frameX30

set_option maxHeartbeats 400000 in
theorem stdout_ref_flush_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutRefFlushAtom pl)
    (hven_cas : pl.veneerAt stdoutRefFlushAtom.id 0xb8 = none)
    (hven_fl : pl.veneerAt stdoutRefFlushAtom.id 0xe0 = none)
    (hven_swp : pl.veneerAt stdoutRefFlushAtom.id 0x124 = none)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hflush : ∀ bufPtr : BitVec 64, bufBytes.length ≤ 1024 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
        (bufWriterFlushBufSpec (stdoutGlobalAddr pl + 0x18#64) 1024#64 bufPtr bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutRefFlushAtom.id) ctx
      (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutRefFlushSpec, StdoutInstanceReady]
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0) (by sep_frame)
  rintro ⟨hx0, href_al, hstr_al, htid_ne0, htls_al⟩
  apply Reaches.assert_pure (φ := 208 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  refine reaches_unpack_stdoutPayloadReady m bufBytes (by sep_frame; exact Entails.rfl)
    fun bufPtr hstd_ne hstd_al hstd_bnd hbuf_ne hbuf_al hbuf_va hbuf_64 hinv => ?_
  have hsp64 := stdio_sp_sub_aligned 64 (by decide) hsp (by omega) (by decide)
  obtain ⟨hstd8_al, hstd12_al, hstd16_al, hstd24_al, hstd24_bnd, _⟩ :=
    stdout_reentrant_fields_align hstd_al hstd_bnd
  have hlen_le : bufBytes.length ≤ 1024 := hinv.1
  have hbuf_1024 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  have hcap_err : (1024#64 : BitVec 64).toNat < syscallErrThreshold.toNat := by decide
  have hfl_call := hflush bufPtr hlen_le hbuf_1024
  have hrb_in : rb = { rb with x0 := selfRefPtr } := by cases rb; dsimp only at hx0; subst hx0; rfl
  sym_stack_alloc 64; (conv => arg 3; dsimp only [stdoutRefCellWriter])
  rw [show regsOwn rb = regsOwn { rb with x0 := selfRefPtr } from congrArg regsOwn hrb_in]
  sym_steps 13; sym_branch hcbz_tid
  · exfalso; exact htid_ne0 (eq_of_beq hcbz_tid)
  · sym_steps 2; sym_branch hbne_owner
    · sym_steps 4; norm_regs; sym_call hcas4
      rcases hcs with ⟨hx19_c, hx20_c, _, _, hx23_c, _, hx25_c, hx26_c, hx27_c, hx28_c, _, hsp_c,
        hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hx0_cas
      have hrb_cas : rb_ret =
          { rb_ret with x0 := 0#64, x19 := stdoutGlobalAddr pl, x20 := 1#64,
                        x23 := tid, sp := rb.sp - 64#64 } := by
        cases rb_ret; dsimp only at hx0_cas hx19_c hx20_c hx23_c hsp_c
        subst hx0_cas hx19_c hx20_c hx23_c hsp_c; rfl
      rw [hrb_cas]; sym_steps 1; sym_branch hbne_cas; sym_steps 3; sym_branch hcbnz_brw
      sym_steps 3; norm_regs
      have hf1 : (stdoutGlobalAddr pl + 24#64).toNat ≤ 18446744073709551591 := by
        change (stdoutGlobalAddr pl + 0x18#64).toNat ≤ 18446744073709551591
        change _ ≤ 2 ^ 64 at hstd24_bnd; omega
      have hf2 : bufPtr.toNat ≤ 18446744073709550592 := by change _ ≤ 2 ^ 64 at hbuf_1024; omega
      have hf3 : 1024 < syscallErrThreshold.toNat := by decide
      sym_call hfl_call
      rcases hcs with ⟨hx19_f, _, _, _, _, _, hx25_f, hx26_f, hx27_f, hx28_f, _, hsp_f,
        hd8_f, hd9_f, hd10_f, hd11_f, hd12_f, hd13_f, hd14_f, hd15_f⟩
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_fl
      have hrb_fl : rb_ret =
          { rb_ret with x0 := 0#64, x19 := stdoutGlobalAddr pl, sp := rb.sp - 64#64 } := by
        cases rb_ret; dsimp only at hx0_fl hx19_f hsp_f; subst hx0_fl hx19_f hsp_f; rfl
      rw [hrb_fl]; sym_steps 6; sym_branch hbeq_rc; sym_steps 4; norm_regs; sym_call hswp4
      rcases hcs with ⟨hx19_s, hx20_s, _, _, _, _, hx25_s, hx26_s, hx27_s, hx28_s, _, hsp_s,
        hd8_s, hd9_s, hd10_s, hd11_s, hd12_s, hd13_s, hd14_s, hd15_s⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
      intro hx0_swp
      have hrb_swp : rb_ret =
          { rb_ret with x0 := 1#64, x19 := stdoutGlobalAddr pl, x20 := 0#64,
                        sp := rb.sp - 64#64 } := by
        cases rb_ret; dsimp only at hx0_swp hx19_s hx20_s hsp_s
        subst hx0_swp hx19_s hx20_s hsp_s; rfl
      rw [hrb_swp]; sym_steps 3; sym_branch hbne_swp; sym_steps 4
      have hd8' := hd8_s.trans (hd8_f.trans hd8_c); have hd9' := hd9_s.trans (hd9_f.trans hd9_c)
      have hd10' := hd10_s.trans (hd10_f.trans hd10_c)
      have hd11' := hd11_s.trans (hd11_f.trans hd11_c)
      have hd12' := hd12_s.trans (hd12_f.trans hd12_c)
      have hd13' := hd13_s.trans (hd13_f.trans hd13_c)
      have hd14' := hd14_s.trans (hd14_f.trans hd14_c)
      have hd15' := hd15_s.trans (hd15_f.trans hd15_c)
      try simp only [stdio_readSlice16_word0, stdio_readSlice16_word8]
      sym_stack_free; sym_ret; refine Entails.trans ?_ (bupd_intro _)
      have hbuf_nil : ptsToUninit bufPtr 1024 = bufWriterStdoutBuf 1024#64 bufPtr [] := by
        dsimp only [bufWriterStdoutBuf]; simp [ptsTo_nil]
      rw [hbuf_nil]
      refine pack_stdoutPayloadReady m bufPtr [] hstd_ne hstd_al hstd_bnd hbuf_ne hbuf_al hbuf_va
        hbuf_64 (Pure.LineWriterBufInv_init 1024)
        (by dsimp only [stdoutRefCellWriter]; simp only [List.length_nil]; sep_frame; exact Entails.rfl) ?_
      sep_cancel
    · exfalso; exact htid_ne0 (bne_eq_false_iff_eq.mp hbne_owner)

#derive_fn_specs sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush"
  from stdout_ref_flush_atom_ok as stdout_ref_flush_sym_ok

/-- Contract for `<Stdout as Write>::flush(stdoutStructPtr)` (`stackNeed = 240`). -/
@[expose] def stdoutFlushSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdoutStructPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = stdoutStructPtr ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames stdoutFlushSpec

theorem stdout_flush_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (stdoutStructPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutFlushAtom pl)
    (hven_ref : pl.veneerAt stdoutFlushAtom.id 0x14 = none)
    (href_fl : ∀ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr stdoutRefFlushSym) ctx
        (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
          .full dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutFlushAtom.id) ctx
      (stdoutFlushSpec pl m stdoutStructPtr tp tid
        dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stdoutFlushSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = stdoutStructPtr ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0) (by sep_frame)
  rintro ⟨hx0, hstr_al, htid_ne0, htls_al⟩
  apply Reaches.assert_pure (φ := 240 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp32 := stdio_sp_sub_aligned 32 (by decide) hsp (by omega) (by decide)
  have hslot8_al := stdout_sp_slot8_align 32 (by decide) (by decide) (by decide) hsp (by omega)
  have hcall := href_fl (rb.sp - 32#64 + 8#64) hslot8_al
  have hrb_in : rb = { rb with x0 := stdoutStructPtr } := by
    cases rb; dsimp only at hx0; subst hx0; rfl
  sym_stack_alloc 32
  rw [show regsOwn rb = regsOwn { rb with x0 := stdoutStructPtr } from congrArg regsOwn hrb_in]
  sym_steps 5; norm_regs; sym_call hcall
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, hsp_c,
    hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_c
  have hrb_c : rb_ret = { rb_ret with x0 := 0#64, sp := rb.sp - 32#64 } := by
    cases rb_ret; dsimp only at hx0_c hsp_c; subst hx0_c hsp_c; rfl
  rw [hrb_c]
  refine stdio_uninit_of_ptsTo_left (addr := rb.sp - 32#64 + 8#64) (n := 8)
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  sym_steps 2; sym_stack_free; sym_ret

#derive_fn_specs sym "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flush"
  from stdout_flush_atom_ok as stdout_flush_sym_ok

end VerifiedLibraries.RustStd

end
