/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWrite

/-!
# `print_to_buffer_if_capture_used` & `<&Stdout as Write>::write_fmt` (`Io.StdoutWriteFmt`)

1. `print_to_buffer_if_capture_used`
   (`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used`):
   when `OUTPUT_CAPTURE_USED = 0#8`, immediately returns `0#64` (`false`).
2. `<&Stdout as Write>::write_fmt`
   (`_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt`):
   acquires the uncontended `ReentrantLock` on `STDOUT` (`tid ≠ 0#64`), runs `core::fmt::write`
   on stack-allocated `Adapter<StdoutLock>`, releases the lock, and returns `0#64` (`Ok(())`).
   Proved both parameterized over `hfmt` (`coreFmtWriteTargetSpec`) and instantiated end-to-end
   for `u64` / `usize` decimal + newline on `StdoutPayloadReady`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

abbrev outputCaptureUsedAtom : ObjDataAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom
abbrev printToBufferIfCaptureUsedAtom : CodeAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom
abbrev printToBufferIfCaptureUsedSym : String := "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used"
abbrev stdoutWriteFmtAtom : CodeAtom := rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom
abbrev stdoutWriteFmtSym : String := "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt"

#derive_abi_frames coreFmtWriteTargetSpec

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  coreFmtWriteTargetSpec_frameX16 coreFmtWriteTargetSpec_frameX30

private theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

private theorem sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-! ## 1. `print_to_buffer_if_capture_used` -/

/-- `BssDataAtomInit` for `OUTPUT_CAPTURE_USED` is definitionally `ptsToU8 ... .full 0#8`. -/
theorem output_capture_used_bss_ptsToU8 (pl : LinkPlacement) :
    BssDataAtomInit outputCaptureUsedAtom pl =
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 := rfl

/-- Contract for `std::io::stdio::print_to_buffer_if_capture_used` when `OUTPUT_CAPTURE_USED = 0#8`. -/
def printToBufferIfCaptureUsedSpec (pl : LinkPlacement) (dqCap : Dfrac) : AbiSpec where
  stackNeed := 96
  pre := fun _ => ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8

#derive_abi_frames printToBufferIfCaptureUsedSpec

/-- Atom-level proof of `print_to_buffer_if_capture_used` (`OUTPUT_CAPTURE_USED = 0#8`). -/
theorem print_to_buffer_if_capture_used_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqCap : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl) :
    AbiCallOk onExit (pl.atomAddr printToBufferIfCaptureUsedAtom.id) ctx
      (printToBufferIfCaptureUsedSpec pl dqCap) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [printToBufferIfCaptureUsedSpec]
  apply Reaches.assert_pure (φ := 96 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp96 := sp_sub_aligned 96 (by decide) hsp hsp_cap (by decide)
  sym_stack_alloc 96; sym_steps 8; sym_branch hcbz; sym_steps 6; sym_stack_free
  simp only [readSlice16_word0, readSlice16_word8]; sym_ret

@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used"]
theorem print_to_buffer_if_capture_used_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqCap : Dfrac)
    (hsym : pl.symAddr printToBufferIfCaptureUsedSym = pl.atomAddr printToBufferIfCaptureUsedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl) :
    AbiCallOk onExit (pl.symAddr printToBufferIfCaptureUsedSym) ctx
      (printToBufferIfCaptureUsedSpec pl dqCap) := by
  rw [hsym]; exact print_to_buffer_if_capture_used_atom_ok dqCap hcode

/-! ## 2. `<&Stdout as Write>::write_fmt` -/

/-- Pure layout and thread-ID invariants for `<&Stdout as Write>::write_fmt`. -/
def StdoutWriteFmtInvs (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64

private theorem stdout_lock_align_facts {s : BitVec 64}
    (hal : s.toNat % 8 = 0) (hbnd : s.toNat + 64 ≤ 2 ^ 64) :
    (s + 8#64).toNat % 4 = 0 ∧ (s + 12#64).toNat % 4 = 0 := by
  let M := 2 ^ 64; have hbM : s.toNat + 64 ≤ M := hbnd
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 56) :
      (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 8 rfl (by decide), ha 12 rfl (by decide)]; omega

private theorem sp_sub128_slots {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hcap : 128 ≤ sp.toNat) :
    (sp - 128#64 + 8#64).toNat % 8 = 0 ∧
    (sp - 128#64 + 16#64).toNat % 8 = 0 ∧
    (sp - 128#64 + 24#64).toNat % 8 = 0 ∧
    (sp - 128#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp - 128#64 + 8#64) + 8#64 = sp - 128#64 + 16#64 := by
  let M := 2 ^ 64; have hspM : sp.toNat < M := sp.isLt
  have hsub : (sp - 128#64).toNat = sp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 128 ≤ sp.toNat; omega))]; rfl
  have ha8 : (sp - 128#64 + 8#64).toNat = sp.toNat - 120 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show sp.toNat - 128 + 8 < M by omega)]; omega
  have ha16 : (sp - 128#64 + 16#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_add, hsub, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (show sp.toNat - 128 + 16 < M by omega)]; omega
  have ha24 : (sp - 128#64 + 24#64).toNat = sp.toNat - 104 := by
    rw [BitVec.toNat_add, hsub, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (show sp.toNat - 128 + 24 < M by omega)]; omega
  refine ⟨by omega, by omega, by omega, show (sp - 128#64 + 8#64).toNat + 16 ≤ M by omega,
    by simp only [BitVec.add_assoc]; rfl⟩

private theorem split_stack_adapter16 (lockPtr a b : BitVec 64) :
    ptsTo lockPtr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 lockPtr .full a ∗ ptsToU64 (lockPtr + 8#64) .full b) := by
  simpa [ptsToU64, length_leBytes64] using ptsTo_append (addr := lockPtr) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp [leBytes64])

/-- Precondition resources for `<&Stdout as Write>::write_fmt` parameterized over `fmtPre`. -/
def stdoutWriteFmtPre (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (fmtPre : SepProp) : SepProp :=
  ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
  tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
  ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre

/-- Postcondition resources for `<&Stdout as Write>::write_fmt` parameterized over `fmtPost`. -/
def stdoutWriteFmtPost (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (fmtPost : SepProp) : SepProp :=
  ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
  tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
  ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost

/-- Parameterized ABI contract for `<&Stdout as Write>::write_fmt`. -/
def stdoutWriteFmtSpec (pl : LinkPlacement)
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 128 + fmtNeed
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ ∗
    stdoutWriteFmtPre pl selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtPre
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    stdoutWriteFmtPost pl selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtPost

#derive_abi_frames stdoutWriteFmtSpec

set_option maxHeartbeats 400000 in
/-- Continuation of `<&Stdout as Write>::write_fmt` at `+0x100` after `bl core::fmt::write`. -/
private theorem stdout_write_fmt_after_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb rb_fw : MachineRegs)
    (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 128 + fmtNeed ≤ rb.sp.toNat)
    (hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid)
    (hr0 : rb_fw.x0.truncate 32 = 0#32) (hsp_fw : rb_fw.sp = rb.sp - 128#64)
    (hx27 : rb_fw.x27 = rb.x27) (hx28 : rb_fw.x28 = rb.x28)
    (hd8 : rb_fw.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rb_fw.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_fw.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rb_fw.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_fw.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rb_fw.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_fw.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rb_fw.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    let sp0 := rb.sp - 128#64
    Reaches onExit (pl.atomAddr stdoutWriteFmtAtom.id + 0x100#64)
      (ctx ∗ regsOwn rb_fw ∗ StackBelow sp0 fmtNeed ∗ ptsToUninit sp0 8 ∗
        ptsToU64 (sp0 + 8#64) .full (stdoutGlobalAddr pl) ∗
        ptsToU64 (sp0 + 16#64) .full (sp0 + 8#64) ∗
        ptsToU64 (sp0 + 24#64) .full 0#64 ∗ ptsToUninit (sp0 + 32#64) 16 ∗
        ptsTo (sp0 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp0 + 64#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp0 + 80#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp0 + 96#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp0 + 112#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (stdoutGlobalAddr pl) .full tid ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 1#32 ∗ fmtPost)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (128 + fmtNeed) ∗
        (⌜rb'.x0 = 0#64⌝ ∗
          stdoutWriteFmtPost pl selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtPost)) := by
  intro sp0
  have hsp128 : sp0.toNat % 16 = 0 := sp_sub_aligned 128 (by decide) hsp (by omega) (by decide)
  obtain ⟨hslot8_al, hslot16_al, hslot24_al, _, _⟩ := sp_sub128_slots hsp (by omega)
  obtain ⟨_, _, _, _, hstd_al, hstd_bnd⟩ := hinvs
  obtain ⟨hstd8_al, hstd12_al⟩ := stdout_lock_align_facts hstd_al hstd_bnd
  have hrb_fw : rb_fw = { rb_fw with sp := sp0 } := by
    cases rb_fw; dsimp only at hsp_fw; subst hsp_fw; rfl
  rw [hrb_fw]; sym_steps 1; sym_branch hcbz_w0
  · sym_branch hcbz_x19; sym_steps 4; sym_branch hbne_rc; sym_steps 3; norm_regs; sym_call hswp4
    rcases hcs with ⟨hx19_s, _, _, _, _, _, _, _, hx27_s, hx28_s, _, hsp_s,
      hd8_s, hd9_s, hd10_s, hd11_s, hd12_s, hd13_s, hd14_s, hd15_s⟩
    simp only [← pure_sepConj_pure]
    apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame); intro hx0_swp
    have hrb_ret : rb_ret = { rb_ret with x0 := 1#64, x19 := 0#64, sp := sp0 } := by
      cases rb_ret; dsimp only at hx0_swp hx19_s hsp_s; subst hx0_swp hx19_s hsp_s; rfl
    rw [hrb_ret]; sym_steps 1; sym_branch hbeq_swp
    refine uninit_of_ptsTo_left (addr := sp0 + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_left (addr := sp0 + 16#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_left (addr := sp0 + 24#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    sym_steps 7; dsimp only [sp0]; simp only [BitVec.sub_add_cancel, hx27, hx28]; sym_stack_free
    dsimp only [stdoutWriteFmtPost]
    have hd8' := hd8_s.trans hd8; have hd9' := hd9_s.trans hd9
    have hd10' := hd10_s.trans hd10; have hd11' := hd11_s.trans hd11
    have hd12' := hd12_s.trans hd12; have hd13' := hd13_s.trans hd13
    have hd14' := hd14_s.trans hd14; have hd15' := hd15_s.trans hd15
    sym_ret
  · exfalso; rw [hr0] at hcbz_w0; cases hcbz_w0

set_option maxHeartbeats 400000 in
/-- Atom-level proof of `<&Stdout as Write>::write_fmt` parameterized over `hfmt`. -/
theorem stdout_write_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteFmtAtom.id) ctx
      (stdoutWriteFmtSpec pl selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre]
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, href_al, hstr_al, htid_ne0, htls_al, hstd_al, hstd_bnd⟩
  apply Reaches.assert_pure (φ := 128 + fmtNeed ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp128 := sp_sub_aligned 128 (by decide) hsp (by omega) (by decide)
  obtain ⟨hstd8_al, hstd12_al⟩ := stdout_lock_align_facts hstd_al hstd_bnd
  obtain ⟨hslot8_al, hslot16_al, hslot24_al, _, hslot_add⟩ := sp_sub128_slots hsp (by omega)
  have hfmt_call := hfmt (rb.sp - 128#64 + 16#64) (rb.sp - 128#64 + 8#64)
    hslot_add.symm hslot16_al hslot8_al
  have hrb_in : rb = { rb with x0 := selfRefPtr, x1 := templatePtr, x2 := argsPtr } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  (conv => arg 3; rw [hrb_in]); sym_stack_alloc 128; sym_steps 17; sym_branch hcbz_tid
  · exfalso; exact htid_ne0 (eq_of_beq hcbz_tid)
  · sym_steps 2; sym_branch hbne_owner
    · sym_steps 4; norm_regs
      sym_call hcas4
      rcases hcs with ⟨hx19_c, hx20_c, hx21_c, _, _, hx24_c, hx25_c, _, hx27_c, hx28_c, _, hsp_c,
        hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame); intro hx0_cas
      have hrb_cas : rb_ret = { rb_ret with
          x0 := 0#64, x19 := argsPtr, x20 := templatePtr, x21 := 1#64,
          x24 := stdoutGlobalAddr pl, x25 := tid, sp := rb.sp - 128#64 } := by
        cases rb_ret; dsimp only at hx0_cas hx19_c hx20_c hx21_c hx24_c hx25_c hsp_c
        subst hx0_cas hx19_c hx20_c hx21_c hx24_c hx25_c hsp_c; rfl
      rw [hrb_cas]; sym_steps 1; sym_branch hbne_cas; sym_steps 9
      simp only [split_stack_adapter16 (rb.sp - 128#64 + 8#64), hslot_add]
      norm_regs
      sym_call hfmt_call
      rcases hcs with ⟨hx19_f, hx20_f, hx21_f, hx22_f, hx23_f, hx24_f, hx25_f, hx26_f, hx27_f, hx28_f, hx29_f, hsp_f,
        hd8_f, hd9_f, hd10_f, hd11_f, hd12_f, hd13_f, hd14_f, hd15_f⟩
      apply Reaches.assert_pure (φ := rb_ret.x0.truncate 32 = 0#32) (by sep_frame); intro hr0_fw
      have hrb_fw : rb_ret = { rb_ret with
          x19 := argsPtr, x20 := templatePtr,
          x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64),
          x22 := rb.x22, x23 := rb.x23,
          x24 := stdoutGlobalAddr pl, x25 := tid, x26 := tp,
          x27 := rb.x27, x28 := rb.x28,
          x29 := rb.sp - 128#64 + 48#64, sp := rb.sp - 128#64 } := by
        cases rb_ret
        dsimp only at hx19_f hx20_f hx21_f hx22_f hx23_f hx24_f hx25_f hx26_f hx27_f hx28_f hx29_f hsp_f
        subst hx19_f hx20_f hx21_f hx22_f hx23_f hx24_f hx25_f hx26_f hx27_f hx28_f hx29_f hsp_f
        rfl
      refine Reaches.mono_pre ?_ (stdout_write_fmt_after_call rb rb_ret
        selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPost
        hcode hswp4 hven_swp hsp hsp_cap
        ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, hstd_bnd⟩ hr0_fw hsp_f
        hx27_f hx28_f
        (hd8_f.trans hd8_c) (hd9_f.trans hd9_c) (hd10_f.trans hd10_c) (hd11_f.trans hd11_c)
        (hd12_f.trans hd12_c) (hd13_f.trans hd13_c) (hd14_f.trans hd14_c) (hd15_f.trans hd15_c))
      have hcas_val : (if (0#32 == BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
          then BitVec.truncate 32 1#64 else 0#32) = 1#32 := rfl
      have htr1 : BitVec.truncate 32 1#64 = 1#32 := rfl
      have h24_u64 : ptsTo (rb.sp - 128#64 + 24#64) .full (leBytes64 0#64) =
          ptsToU64 (rb.sp - 128#64 + 24#64) .full 0#64 := rfl
      have h80 : rb.sp - 128#64 + 64#64 + 16#64 = rb.sp - 128#64 + 80#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h96 : rb.sp - 128#64 + 80#64 + 16#64 = rb.sp - 128#64 + 96#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h112 : rb.sp - 128#64 + 96#64 + 16#64 = rb.sp - 128#64 + 112#64 := by
        simp only [BitVec.add_assoc]; rfl
      rw [← hrb_fw, Nat.add_sub_cancel_left, hcas_val, htr1, h24_u64, h80, h96, h112]
      sep_cancel
    · exfalso; exact htid_ne0 (bne_eq_false_iff_eq.mp hbne_owner)

@[fn_spec "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt"]
theorem stdout_write_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hsym : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
      (stdoutWriteFmtSpec pl selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost) := by
  rw [hsym]; exact stdout_write_fmt_atom_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
    dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost
    hcode hcas4 hswp4 hven_cas hven_fw hven_swp hfmt

/-! ## 3. End-to-End `u64` / `usize` Instantiation on `StdoutPayloadReady` -/

/-- Pure invariants for `<&Stdout as Write>::write_fmt` specialized to `u64`/`usize` + `"\n"`. -/
def StdoutWriteFmtU64Invs (pl : LinkPlacement)
    (selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid : BitVec 64)
    (bufBytes : List (BitVec 8)) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
  templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufBytes.length + 21 < Pure.STDOUT_BUF_CAP

/-- ABI contract for `<&Stdout as Write>::write_fmt` instantiated on `StdoutPayloadReady`
    for `u64` / `usize` decimal + newline formatting (`stackNeed = 576`). -/
def stdoutWriteFmtU64Spec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 576
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtU64Invs pl selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid bufBytes⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    StdoutPayloadReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    StdoutPayloadReady pl m [] ∗
    stdoutStream (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))

#derive_abi_frames stdoutWriteFmtU64Spec

/-- Unpack `StdoutPayloadReady pl m bufBytes` exposing `stdoutRefCellWriter`. -/
theorem stdoutPayloadReady_to_refCell {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) :
    StdoutPayloadReady pl m bufBytes ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
        Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady, stdoutRefCellWriter]
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩; simp only [sepExists_sepConj_right]
  apply sepExists_mono; intro bufPtr; simp only [← sepConj_assoc]
  refine Entails.trans (by sep_cancel : _ ⊢
    ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧ Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
    bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
    bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP) ?_
  apply pure_sepConj_elim_left; rintro ⟨b1, b2, b3, b4, b5⟩
  have hp : ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ = (emp : SepProp) := by
    simp [h1, h2, h3, b1, b2, b3, b4, b5]
  rw [hp]; sep_cancel

/-- Repack `StdoutPayloadReady pl m bufBytes` from `stdoutRefCellWriter`. -/
theorem stdoutPayloadReady_of_refCell {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bufBytes : List (BitVec 8))
    (h1 : stdoutGlobalAddr pl ≠ 0#64) (h2 : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (h3 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) (b1 : bufPtr ≠ 0#64) (b2 : bufPtr.toNat % 16 = 0)
    (b3 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT)
    (b4 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64)
    (b5 : Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes) :
    (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP) ⊢ StdoutPayloadReady pl m bufBytes := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady, stdoutRefCellWriter]
  simp only [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hp1 : ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ = (emp : SepProp) := by simp [h1, h2, h3]
  have hp2 : ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ = (emp : SepProp) := by
    simp [b1, b2, b3, b4, b5]
  rw [hp1, hp2]; sep_cancel

/-- Helper to unpack `StdoutPayloadReady pl m bufBytes` at the head of a `Reaches` goal. -/
theorem reaches_unpack_stdoutPayloadReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ StdoutPayloadReady pl m bufBytes ∗ R)
    (hk : ∀ bufPtr : BitVec 64,
      stdoutGlobalAddr pl ≠ 0#64 → (stdoutGlobalAddr pl).toNat % 8 = 0 →
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 → bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 →
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT →
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes →
      Reaches onExit pc
        (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
          ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
          ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
          ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (stdoutPayloadReady_to_refCell pl m bufBytes))
        (Entails.of_eq (sepExists_sepConj_left _ R))))
    (Reaches.exists_left fun bufPtr => ?_)
  refine Reaches.mono_pre (by simp only [sepConj_assoc]; exact Entails.rfl)
    (Reaches.pure_left fun hpure => ?_)
  rcases hpure with ⟨h1, h2, h3, b1, b2, b3, b4, b5⟩
  exact Reaches.mono_pre (by sep_cancel) (hk bufPtr h1 h2 h3 b1 b2 b3 b4 b5)

/-- End-to-end `<&Stdout as Write>::write_fmt` contract instantiated for `u64` / `usize` + `"\n"`
    on `StdoutPayloadReady`. -/
theorem stdout_write_fmt_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
      (stdoutWriteFmtU64Spec pl m selfRefPtr stdoutStructPtr templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v tp tid dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutWriteFmtU64Spec]
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtU64Invs pl selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid bufBytes)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, href_al, hstr_al, htpl_bnd, hargs_al, hval_al, htid_ne0, htls_al, hfit⟩
  refine reaches_unpack_stdoutPayloadReady m bufBytes (by sep_frame; exact Entails.rfl) ?_
  intro bufPtr hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
  let fmtPre : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ stdoutStream outBytes
  let fmtPost : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
    stdoutStream (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))
  have hgen := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
    dqRef dqStd dqTp dqTid dqLse lseFlag 448 fmtPre fmtPost
    hsym hcode hcas4 hswp4 hven_cas hven_fw hven_swp
    (fun adapterPtr lockPtr _ had_al hlk_al => by
      have hbnds : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
        ⟨had_al, hlk_al, hstd_al, by omega, by simpa [Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
      have hcore := core_fmt_write_u64_stdout_ok templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v adapterPtr .full lockPtr .full (stdoutGlobalAddr pl) 1024#64 bufPtr
        bufBytes outBytes (by simpa [Pure.STDOUT_BUF_CAP] using hbuf_inv) hfmt_fn_eq hdeps
      refine AbiCallOk.conseq ?_ ?_ ?_
        (AbiCallOk.frame (ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr Pure.STDOUT_BUF_CAP) hcore)
      · exact Nat.le_refl _
      · intro _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre, stdoutAdapterRecv, fmtPre]
        have hp : ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
            StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr ∧
            bufBytes.length + 21 < (1024#64 : BitVec 64).toNat⌝ = (emp : SepProp) := by
          have hfit1024 : bufBytes.length + 21 < 1024 := hfit
          simp [htpl_bnd, hargs_al, hval_al, hbnds, hfit1024]
        rw [hp]; sep_cancel
      · intro _ _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, stdoutAdapterRecv, fmtPost]
        sep_cancel)
  have hrun := hgen rb 576 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
  · dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre, fmtPre]
    have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
      ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, by omega⟩
    have hp : ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
        StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ = (emp : SepProp) := by
      simp [hx0, hx1, hx2, hinvs]
    rw [hp]; sep_cancel
  · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
    dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPost, fmtPost]
    apply sepConj_mono_right; apply sepConj_mono_right
    apply sepConj_mono_right; apply sepConj_mono_right
    have hpack := stdoutPayloadReady_of_refCell pl m bufPtr []
      hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64
      (Pure.LineWriterBufInv_init _)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
        stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
        ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
        m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpack) ?_
    sep_cancel

end VerifiedLibraries.RustStd

end
