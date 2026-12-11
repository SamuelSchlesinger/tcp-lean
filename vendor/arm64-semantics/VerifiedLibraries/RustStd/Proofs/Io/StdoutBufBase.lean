/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
import VerifiedLibraries.RustStd.Proofs.Io.StdinBuf

/-!
# Buffered `Stdout` Core Entry Points (`VerifiedLibraries.RustStd.Proofs.Io.StdoutBufBase`)

Verifies the lower-level buffered standard-output entry points over `m : MallocngIface onExit pl`:
1. `std::io::stdio::stdout()` — both the already-initialized fast path (`stdoutReadySpec`) and
   first-initialization cold path (`stdoutFirstInitSpec`).
2. `BufWriter<StdoutRaw>::write_all_cold` from an empty buffer (`bufWriterWriteAllColdEmptySpec`).
3. Unbounded `<StdoutLock as Write>::write_all` starting from an empty `LineWriter` buffer
   (`stdoutLockWriteAllFromEmptySpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memrchrSpec_frameX16 memrchrSpec_frameX30
  unixStdoutWriteAllSpec_frameX16 unixStdoutWriteAllSpec_frameX30
  bufWriterFlushBufSpec_frameX16 bufWriterFlushBufSpec_frameX30

abbrev stdoutSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"

abbrev stdoutAtom : CodeAtom :=
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom

abbrev stdoutWriteAllColdSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"

abbrev stdoutWriteAllColdAtom : CodeAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom

abbrev stdoutFlushBufAtom : CodeAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom

abbrev unixStdoutWriteAllAtom : CodeAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom

theorem stdout_sp_slot8_align {sp : BitVec 64} (n : Nat) (hn16 : n % 16 = 0) (_hn_ge : 16 ≤ n)
    (hn_lt : n < 2 ^ 64) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n + 8#64).toNat % 8 = 0 := by
  have hspM : sp.toNat < 2 ^ 64 := sp.isLt
  have hno : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_lt
  have hsub : (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]
  have ha8 : (sp - BitVec.ofNat 64 n + 8#64).toNat = sp.toNat - n + 8 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem stdout_reentrant_fields_align {s : BitVec 64}
    (hal : s.toNat % 8 = 0) (hbnd : s.toNat + 64 ≤ 2 ^ 48) :
    (s + 8#64).toNat % 4 = 0 ∧ (s + 12#64).toNat % 4 = 0 ∧ (s + 0x10#64).toNat % 8 = 0 ∧
    (s + 0x18#64).toNat % 8 = 0 ∧ (s + 0x18#64).toNat + 25 ≤ 2 ^ 64 ∧ s.toNat + 56 ≤ 2 ^ 64 := by
  have hbM : s.toNat + 64 ≤ 2 ^ 64 := Nat.le_trans hbnd (by decide)
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 56) :
      (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  have h8 := ha 8 rfl (by decide); have h12 := ha 12 rfl (by decide)
  have h16 := ha 16 rfl (by decide); have h24 := ha 24 rfl (by decide)
  exact ⟨by omega, by omega, by change (s + BitVec.ofNat 64 16).toNat % 8 = 0; omega,
    by change (s + BitVec.ofNat 64 24).toNat % 8 = 0; omega,
    by change (s + BitVec.ofNat 64 24).toNat + 25 ≤ 2 ^ 64; omega, by omega⟩

/-! ## 1. `std::io::stdio::stdout()` (Ready & First Initialization) -/

/-- Contract for `std::io::stdio::stdout()` when `STDOUT` is already initialized
    (`StdoutInstanceReady pl m bufBytes`). -/
@[expose] def stdoutReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun _ => StdoutInstanceReady pl m bufBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = stdoutGlobalAddr pl⌝ ∗ StdoutInstanceReady pl m bufBytes

#derive_abi_frames stdoutReadySpec

theorem stdout_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdoutAtom.id) ctx (stdoutReadySpec pl m bufBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdoutReadySpec, StdoutInstanceReady, StdoutPayloadReady]
  apply Reaches.assert_pure
    (φ := stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by sep_frame)
  rintro ⟨hbase_ne, hbase_al, hbase_bnd⟩
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  have hbase_bnd' : (stdoutGlobalAddr pl).toNat ≤ 281474976710592 := by
    have : (2 : Nat) ^ 48 = 281474976710656 := rfl; omega
  sym_steps 1; rw [resolve_stdoutGlobal56 pl]; sym_steps
  sym_ret

#derive_fn_specs sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"
  from stdout_ready_atom_ok as stdout_ready_sym_ok

/-- Contract for `std::io::stdio::stdout()` on first initialization
    (`RWDataAtomInit stdoutGlobalAtom pl`). -/
@[expose] def stdoutFirstInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdoutGlobalAddr pl ≠ 0#64 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = stdoutGlobalAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)

#derive_abi_frames stdoutFirstInitSpec

theorem stdout_first_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutAtom pl)
    (hven_init : pl.veneerAt stdoutAtom.id 0x24 = none)
    (hinit : AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdoutAtom.id) ctx
      (stdoutFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  have hinit_x16 := stdoutInitializeIncompleteSpec_frameX16 pl m dqLse lseFlag
    physAvail slotsAvail allocStackNeed
  have hinit_x30 := stdoutInitializeIncompleteSpec_frameX30 pl m dqLse lseFlag
    physAvail slotsAvail allocStackNeed
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [stdoutFirstInitSpec]
  let φ_in : Prop := stdoutGlobalAddr pl ≠ 0#64 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail
  refine Reaches.mono_pre (P' := ⌜φ_in⌝ ∗ ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutPayloadZero pl ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
        ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗ m.Heap physAvail slotsAvail))
    (by
      have hsplit := stdoutGlobal_rwInit_split pl; dsimp only at hsplit
      let R_rest : SepProp := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗ ⌜φ_in⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ m.Heap physAvail slotsAvail
      have hperm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
          (⌜φ_in⌝ ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail)) =
          (RWDataAtomInit stdoutGlobalAtom pl ∗ R_rest) := by dsimp only [R_rest]; sep_perm
      rw [hperm]; refine Entails.trans (sepConj_mono_left R_rest hsplit) ?_
      dsimp only [R_rest]; sep_cancel) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hphys, hslots⟩ =>
    Reaches.pure_left fun ⟨hbase_al, hbase_bnd⟩ => ?_
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  have hbase_bnd' : (stdoutGlobalAddr pl).toNat ≤ 281474976710592 := by
    have : (2 : Nat) ^ 48 = 281474976710656 := rfl; omega
  sym_stack_alloc 16; rw [show 192 + allocStackNeed - 16 = 176 + allocStackNeed by omega]
  sym_steps 1; rw [resolve_stdoutGlobal56 pl]; sym_steps; sym_call hinit
  have hcs_init := ‹CalleeSavedPreserved _ rb_ret›
  have hrb_init : rb_ret = { rb_ret with sp := rb.sp - 16#64 } := by
    cases rb_ret; cases hcs_init; subst_vars; rfl
  conv => arg 3; rw [hrb_init]
  sym_steps; sym_stack_free
  rw [show 176 + allocStackNeed + 16 = 192 + allocStackNeed by omega]
  sym_ret

#derive_fn_specs sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"
  from stdout_first_init_atom_ok as stdout_first_init_sym_ok

/-! ## 2. `BufWriter<StdoutRaw>::write_all_cold` -/

/-- Contract for `BufWriter<StdoutRaw>::write_all_cold` from an empty buffer (`bufLen = 0`)
    when `cap.toNat ≤ bs.length < syscallErrThreshold.toNat`. -/
@[expose] def bufWriterWriteAllColdEmptySpec (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
      cap.toNat ≤ bs.length ∧ bs.length < syscallErrThreshold.toNat ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
    ptsTo strPtr dq bs ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
    ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)

#derive_abi_frames bufWriterWriteAllColdEmptySpec

attribute [local simp] bufWriterWriteAllColdEmptySpec_frameX16 bufWriterWriteAllColdEmptySpec_frameX30

private theorem write_all_cold_at_54 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 192 ≤ rb.sp.toNat)
    (hge : cap.toNat ≤ bs.length) (herr : bs.length < syscallErrThreshold.toNat)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hx1 : rb1.x1 = strPtr) (hx8 : rb1.x8 = cap) (hx19 : rb1.x19 = bwPtr)
    (hx20 : rb1.x20 = BitVec.ofNat 64 bs.length) (hsp1 : rb1.sp = rb.sp - 48#64)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllColdAtom pl)
    (hven_uw : pl.veneerAt stdoutWriteAllColdAtom.id 0x98 = none)
    (hhuw : AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
      (unixStdoutWriteAllSpec strPtr dq bs outBytes))
    (hcs1 : CalleeSavedPreserved
      { rb with x19 := bwPtr, x20 := BitVec.ofNat 64 bs.length,
                x21 := rb1.x21, x29 := rb1.x29, sp := rb.sp - 48#64 } rb1) :
    Reaches onExit (pl.atomAddr stdoutWriteAllColdAtom.id + BitVec.ofNat 64 84)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) 144 ∗
        ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 48#64) + 16#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 48#64) + 24#64) 8 ∗
        ptsTo ((rb.sp - 48#64) + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 192 ∗ (⌜rb'.x0 = 0#64⌝ ∗ bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
          ptsToUninit bufPtr cap.toNat ∗ ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs))) := by
  have hsp48 := stdio_sp_sub_aligned 48 (by decide) hsp (by omega) (by decide)
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx1 hx8 hx19 hx20 hsp1
  cases hx1.symm; cases hx8.symm; cases hx19.symm; cases hx20.symm; cases hsp1.symm
  conv => arg 3; dsimp only [bufWriterStdoutFields]
  sym_steps 1; sym_branch hhs
  · sym_steps; sym_call hhuw
    rcases hcs with ⟨hx19_u, hx20_u, _, hx22_u, hx23_u, hx24_u, hx25_u, hx26_u, hx27_u, hx28_u, _,
      hsp_u, hd8_u, hd9_u, hd10_u, hd11_u, hd12_u, hd13_u, hd14_u, hd15_u⟩
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_u
    have hrb_u : rb_ret = { rb_ret with x0 := 0#64, x19 := bwPtr, sp := rb.sp - 48#64 } := by
      cases rb_ret; dsimp only at hx0_u hx19_u hsp_u; subst hx0_u hx19_u hsp_u; rfl
    rw [hrb_u]; sym_branch hcbz_u; sym_steps; sym_stack_free
    have hx22' := hx22_u.trans hcs1.x22_eq; have hx23' := hx23_u.trans hcs1.x23_eq
    have hx24' := hx24_u.trans hcs1.x24_eq; have hx25' := hx25_u.trans hcs1.x25_eq
    have hx26' := hx26_u.trans hcs1.x26_eq; have hx27' := hx27_u.trans hcs1.x27_eq
    have hx28' := hx28_u.trans hcs1.x28_eq
    have hd8' := hd8_u.trans hcs1.d8_eq; have hd9' := hd9_u.trans hcs1.d9_eq
    have hd10' := hd10_u.trans hcs1.d10_eq; have hd11' := hd11_u.trans hcs1.d11_eq
    have hd12' := hd12_u.trans hcs1.d12_eq; have hd13' := hd13_u.trans hcs1.d13_eq
    have hd14' := hd14_u.trans hcs1.d14_eq; have hd15' := hd15_u.trans hcs1.d15_eq
    dsimp only [bufWriterStdoutFields]; sym_ret
  · exfalso
    have hbs_len : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_false_iff_not, BitVec.le_def, hbs_len] at hhs; omega

private theorem write_all_cold_fallthrough {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 192 ≤ rb.sp.toNat)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hbw_al : bwPtr.toNat % 8 = 0) (hbw_bnd : bwPtr.toNat + 25 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + cap.toNat ≤ 2 ^ 64)
    (hge : cap.toNat ≤ bs.length) (herr : bs.length < syscallErrThreshold.toNat)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hx1 : rb1.x1 = strPtr) (hx19 : rb1.x19 = bwPtr)
    (hx20 : rb1.x20 = BitVec.ofNat 64 bs.length) (hsp1 : rb1.sp = rb.sp - 48#64)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllColdAtom pl)
    (hven_fl : pl.veneerAt stdoutWriteAllColdAtom.id 0x34 = none)
    (hven_uw : pl.veneerAt stdoutWriteAllColdAtom.id 0x98 = none)
    (hflush : AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
      (bufWriterFlushBufSpec bwPtr cap bufPtr [] outBytes))
    (huw : AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
      (unixStdoutWriteAllSpec strPtr dq bs outBytes))
    (hcs1 : CalleeSavedPreserved
      { rb with x19 := bwPtr, x20 := BitVec.ofNat 64 bs.length,
                x21 := rb1.x21, x29 := rb1.x29, sp := rb.sp - 48#64 } rb1) :
    Reaches onExit (pl.atomAddr stdoutWriteAllColdAtom.id + BitVec.ofNat 64 44)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) 144 ∗
        ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 48#64) + 16#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 48#64) + 24#64) 8 ∗
        ptsTo ((rb.sp - 48#64) + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 192 ∗ (⌜rb'.x0 = 0#64⌝ ∗ bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
          ptsToUninit bufPtr cap.toNat ∗ ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs))) := by
  have hsp48 := stdio_sp_sub_aligned 48 (by decide) hsp (by omega) (by decide)
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx1 hx19 hx20 hsp1
  cases hx1.symm; cases hx19.symm; cases hx20.symm; cases hsp1.symm
  conv => arg 3; dsimp only [bufWriterStdoutFields]
  sym_steps 2
  have hbuf_nil : ptsToUninit bufPtr cap.toNat = bufWriterStdoutBuf cap bufPtr [] := by
    dsimp only [bufWriterStdoutBuf]; simp [ptsTo_nil]
  conv => arg 3; rw [hbuf_nil]
  have hflush' : AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
      { stackNeed := 144, post := (bufWriterFlushBufSpec bwPtr cap bufPtr [] outBytes).post,
        pre := fun r => ⌜r.x0 = bwPtr⌝ ∗ ptsToU64 bwPtr .full cap ∗
          ptsToU64 (bwPtr + 8#64) .full bufPtr ∗ ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
          ptsToU8 (bwPtr + 24#64) .full 0#8 ∗ bufWriterStdoutBuf cap bufPtr [] ∗
          stdoutStream outBytes } := by
    refine AbiCallOk.conseq (spec := bufWriterFlushBufSpec bwPtr cap bufPtr [] outBytes)
      (Nat.le_refl 144) (fun _ => ?_) (fun _ _ => Entails.rfl) hflush
    dsimp only [bufWriterFlushBufSpec, bufWriterStdoutFields]; simp only [List.length_nil]
    exact pure_sepConj_elim_left fun h0 =>
      pure_sepConj_intro_left ⟨h0, hbw_al, hbw_bnd, Nat.zero_le _, hbuf_bnd, hcap_err⟩ (by sep_cancel)
  sym_call hflush'; have hcs_f := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_f
  conv => arg 3; simp only [hx0_f]
  sym_branch hcbz_f
  conv => arg 3; dsimp only [bufWriterStdoutFields]; simp only [List.append_nil]
  sym_steps 2
  refine Reaches.mono_pre ?_ (write_all_cold_at_54 bwPtr cap bufPtr strPtr dq bs outBytes rb ?_
    hsp hsp_cap hge herr hstr_bnd ?_ ?_ ?_ ?_ ?_ hcode hven_uw huw ?_)
  · dsimp only [bufWriterStdoutFields]; sep_frame; exact sepConj_elim_right _ _
  all_goals try exact rfl
  exact
    { x22_eq := hcs1.x22_eq, x23_eq := hcs1.x23_eq, x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq,
      x26_eq := hcs1.x26_eq, x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq,
      d8_eq := hcs_f.d8_eq.trans hcs1.d8_eq, d9_eq := hcs_f.d9_eq.trans hcs1.d9_eq,
      d10_eq := hcs_f.d10_eq.trans hcs1.d10_eq, d11_eq := hcs_f.d11_eq.trans hcs1.d11_eq,
      d12_eq := hcs_f.d12_eq.trans hcs1.d12_eq, d13_eq := hcs_f.d13_eq.trans hcs1.d13_eq,
      d14_eq := hcs_f.d14_eq.trans hcs1.d14_eq, d15_eq := hcs_f.d15_eq.trans hcs1.d15_eq }

theorem buf_writer_write_all_cold_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllColdAtom pl)
    (hven_fl : pl.veneerAt stdoutWriteAllColdAtom.id 0x34 = none)
    (hven_uw : pl.veneerAt stdoutWriteAllColdAtom.id 0x98 = none)
    (hflush : AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
      (bufWriterFlushBufSpec bwPtr cap bufPtr [] outBytes))
    (huw : AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
      (unixStdoutWriteAllSpec strPtr dq bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteAllColdAtom.id) ctx
      (bufWriterWriteAllColdEmptySpec bwPtr cap bufPtr strPtr dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bufWriterWriteAllColdEmptySpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = bwPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧ cap.toNat ≤ bs.length ∧
      bs.length < syscallErrThreshold.toNat ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hbw_al, hbw_bnd, hge, herr, hstr_bnd, hbuf_bnd⟩
  apply Reaches.assert_pure (φ := 192 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp48 := stdio_sp_sub_aligned 48 (by decide) hsp (by omega) (by decide)
  have hbw10_al : (bwPtr + 0x10#64).toNat % 8 = 0 := by
    have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; simp only [h2_64] at hbw_bnd
    have h16 : (bwPtr + 0x10#64).toNat = bwPtr.toNat + 16 := by
      rw [BitVec.toNat_add, show (0x10#64 : BitVec 64).toNat = 16 from rfl]
      exact Nat.mod_eq_of_lt (by change bwPtr.toNat + 16 < 18446744073709551616; omega)
    rw [h16]; omega
  have hrb_in : rb = { rb with x0 := bwPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  have hsp24 : rb.sp - 48#64 + 16#64 + 8#64 = rb.sp - 48#64 + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  conv => arg 3; dsimp only [bufWriterStdoutFields]
  sym_stack_alloc 48
  rw [show regsOwn rb = regsOwn { rb with x0 := bwPtr, x1 := strPtr, x2 := BitVec.ofNat 64 bs.length } from congrArg regsOwn hrb_in]
  sym_steps 10; sym_branch hls
  · refine Reaches.mono_pre ?_ (write_all_cold_at_54 bwPtr cap bufPtr strPtr dq bs outBytes rb ?_
      hsp hsp_cap hge herr hstr_bnd ?_ ?_ ?_ ?_ ?_ hcode hven_uw huw ?_)
    · dsimp only [bufWriterStdoutFields]; rw [hsp24]; sep_frame; exact sepConj_elim_right _ _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact {}
  · refine Reaches.mono_pre ?_ (write_all_cold_fallthrough bwPtr cap bufPtr strPtr dq bs outBytes
      rb ?_ hsp hsp_cap hcap_err hbw_al hbw_bnd hbuf_bnd hge herr hstr_bnd ?_ ?_ ?_ ?_
      hcode hven_fl hven_uw hflush huw ?_)
    · dsimp only [bufWriterStdoutFields]; rw [hsp24]; sep_frame; exact sepConj_elim_right _ _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact {}

#derive_fn_specs sym "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"
  from buf_writer_write_all_cold_empty_atom_ok as buf_writer_write_all_cold_empty_sym_ok

/-! ## 3. Unbounded `<StdoutLock as Write>::write_all` (From Empty Buffer) -/

/-- Unbounded `<StdoutLock as Write>::write_all` contract starting from an empty `LineWriter`
    buffer (`cap = 1024`), handling arbitrary slice lengths `< syscallErrThreshold`. -/
@[expose] def stdoutLockWriteAllFromEmptySpec (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr 1024#64 bufPtr [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)),
      ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
      stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutLockWriteAllFromEmptySpec

attribute [local simp]
  stdoutLockWriteAllFromEmptySpec_frameX16 stdoutLockWriteAllFromEmptySpec_frameX30

private theorem lock_write_all_epilogue_14c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (reentrantPtr bufPtr : BitVec 64)
    (bs outBytes flushed bufAfter : List (BitVec 8)) (P_lock P_str : SepProp)
    (hfb : flushed ++ bufAfter = bs) (hinv : Pure.LineWriterBufInv 1024 bufAfter)
    (rb rb2 : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (_hr10 : (reentrantPtr + 0x10#64).toNat % 8 = 0)
    (hx0 : rb2.x0 = 0#64) (hx22 : rb2.x22 = reentrantPtr) (hsp2 : rb2.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hcs2 : CalleeSavedPreserved
      { rb with x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
                x22 := reentrantPtr, x23 := rb2.x23, x29 := rb2.x29, sp := rb.sp - 64#64 } rb2) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 332)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 64#64) 192 ∗ stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufAfter.length) ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) ∗
        P_lock ∗ P_str)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 256 ∗ (⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ P_str ∗
          ∃ₛ (fl ba : List (BitVec 8)), ⌜fl ++ ba = bs ∧ Pure.LineWriterBufInv 1024 ba⌝ ∗
            stdoutRefCellWriter reentrantPtr 1024#64 bufPtr ba ∗ stdoutStream (outBytes ++ fl))) := by
  have hsp64 := stdio_sp_sub_aligned 64 (by decide) hsp hsp_bound (by decide)
  dsimp only [stdoutLockStackSaved]
  cases rb2; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd2
  cases simd2; dsimp only at hx0 hx22 hsp2; cases hx0.symm; cases hx22.symm; cases hsp2.symm
  sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_intro _); sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ bufAfter)
  dsimp only [stdoutRefCellWriter, bufWriterStdoutFields]
  simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_cancel

private theorem lock_write_all_at_178 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (reentrantPtr bufPtr strPtr sPtr : BitVec 64) (dq : Dfrac)
    (bs pre s outBytes : List (BitVec 8)) (hbs : pre ++ s = bs)
    (P_lock P_pre : SepProp) (hmerge_str : ptsTo strPtr dq bs = (P_pre ∗ ptsTo sPtr dq s))
    (rb rb1 : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (hr10 : (reentrantPtr + 0x10#64).toNat % 8 = 0) (hr18 : (reentrantPtr + 0x18#64).toNat % 8 = 0)
    (hr18_bnd : (reentrantPtr + 0x18#64).toNat + 25 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + 1024 ≤ 2 ^ 64) (hs_bnd : sPtr.toNat + s.length ≤ 2 ^ 64)
    (hs_ge : 1024 ≤ s.length) (hs_err : s.length < syscallErrThreshold.toNat)
    (hx19 : rb1.x19 = BitVec.ofNat 64 s.length) (hx20 : rb1.x20 = sPtr)
    (hx22 : rb1.x22 = reentrantPtr) (hsp1 : rb1.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_cold : pl.veneerAt lockWriteAllAtom.id 0x184 = none)
    (hcold : AbiCallOk onExit (pl.symAddr stdoutWriteAllColdSym) ctx
      (bufWriterWriteAllColdEmptySpec (reentrantPtr + 0x18#64) 1024#64 bufPtr sPtr dq s
        (outBytes ++ pre)))
    (hcs1 : CalleeSavedPreserved
      { rb with x19 := BitVec.ofNat 64 s.length, x20 := sPtr,
                x21 := rb1.x21, x22 := reentrantPtr, x23 := rb1.x23,
                x29 := rb1.x29, sp := rb.sp - 64#64 } rb1) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 376)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 64#64) 192 ∗ stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full 0#64 ∗ ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ pre) ∗
        P_lock ∗ P_pre)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 256 ∗ (⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ ptsTo strPtr dq bs ∗
          ∃ₛ (fl ba : List (BitVec 8)), ⌜fl ++ ba = bs ∧ Pure.LineWriterBufInv 1024 ba⌝ ∗
            stdoutRefCellWriter reentrantPtr 1024#64 bufPtr ba ∗ stdoutStream (outBytes ++ fl))) := by
  have hsp64 := stdio_sp_sub_aligned 64 (by decide) hsp hsp_bound (by decide)
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx19 hx20 hx22 hsp1
  cases hx19.symm; cases hx20.symm; cases hx22.symm; cases hsp1.symm
  have hflds : ∀ R : SepProp,
      ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        (ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        (ptsToU64 (reentrantPtr + 0x28#64) .full 0#64 ∗
        (ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗ R))) =
      (bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗ R) := by
    intro R; dsimp only [bufWriterStdoutFields]
    simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30, sepConj_assoc]
  conv => arg 3; simp only [sepConj_assoc, hflds]
  sym_steps 3
  have hcold' : AbiCallOk onExit (pl.symAddr stdoutWriteAllColdSym) ctx
      { stackNeed := 192,
        post := (bufWriterWriteAllColdEmptySpec (reentrantPtr + 0x18#64) 1024#64 bufPtr sPtr dq s
          (outBytes ++ pre)).post,
        pre := fun r =>
          ⌜r.x0 = reentrantPtr + 0x18#64 ∧ r.x1 = sPtr ∧ r.x2 = BitVec.ofNat 64 s.length⌝ ∗
          bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
          ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ pre) } := by
    refine AbiCallOk.conseq
      (spec := bufWriterWriteAllColdEmptySpec (reentrantPtr + 0x18#64) 1024#64 bufPtr sPtr dq s
        (outBytes ++ pre))
      (Nat.le_refl 192) (fun _ => ?_) (fun _ _ => Entails.rfl) hcold
    exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
      pure_sepConj_intro_left ⟨h0, h1, h2, hr18, hr18_bnd, hs_ge, hs_err, hs_bnd, hbuf_bnd⟩
        Entails.rfl
  sym_call hcold'
  rcases hcs with ⟨_, _, _, hx22_c, _, hx24_c, hx25_c, hx26_c, hx27_c, hx28_c, _, hsp_c,
    hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_c
  sym_steps 1
  refine Reaches.mono_pre ?hpre_epc (lock_write_all_epilogue_14c reentrantPtr bufPtr bs outBytes bs []
    P_lock (ptsTo strPtr dq bs) (List.append_nil bs) (Pure.LineWriterBufInv_init 1024)
    rb ?rb_epc hsp hsp_bound hr10 ?hx0_epc ?hx22_epc ?hsp_epc hcode ?hcs_epc)
  case hpre_epc =>
    dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
    simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30, List.append_assoc, hbs,
      List.length_nil, BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj, hmerge_str]
    sep_cancel; exact sepConj_elim_right _ _
  case hx0_epc => exact hx0_c
  case hx22_epc => rfl
  case hsp_epc => rfl
  case hcs_epc =>
    exact
      { x22_eq := rfl, sp_eq := rfl, x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq,
        x26_eq := hcs1.x26_eq, x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq,
        d8_eq := hd8_c.trans hcs1.d8_eq, d9_eq := hd9_c.trans hcs1.d9_eq,
        d10_eq := hd10_c.trans hcs1.d10_eq, d11_eq := hd11_c.trans hcs1.d11_eq,
        d12_eq := hd12_c.trans hcs1.d12_eq, d13_eq := hd13_c.trans hcs1.d13_eq,
        d14_eq := hd14_c.trans hcs1.d14_eq, d15_eq := hd15_c.trans hcs1.d15_eq }

set_option maxHeartbeats 400000 in
theorem stdout_lock_write_all_from_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hven_cold : pl.veneerAt lockWriteAllAtom.id 0x184 = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ s : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (huwrite : ∀ s : List (BitVec 8),
      AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes))
    (hcold : ∀ (sPtr : BitVec 64) (s pre : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr stdoutWriteAllColdSym) ctx
        (bufWriterWriteAllColdEmptySpec (reentrantPtr + 0x18#64) 1024#64 bufPtr sPtr dq s
          (outBytes ++ pre))) :
    AbiCallOk onExit (pl.atomAddr lockWriteAllAtom.id) ctx
      (stdoutLockWriteAllFromEmptySpec lockPtr ldq reentrantPtr bufPtr strPtr dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutLockWriteAllFromEmptySpec]
  conv => arg 3; dsimp only [stdoutRefCellWriter, bufWriterStdoutFields, bufWriterStdoutBuf]
  have h0_bv : BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 := rfl
  have h1024_bv : (1024#64 : BitVec 64).toNat = 1024 := rfl
  conv => arg 3; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30,
    h0_bv, h1024_bv, List.length_nil, BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj]
  apply Reaches.assert_pure
    (φ := rb.x0 = lockPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hlock_align, hr_align, hr_bound, hbuf_bound, hstr_bound, hbs_err⟩
  apply Reaches.assert_pure (φ := 256 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp_bound : 64 ≤ rb.sp.toNat := by omega
  subst hx0 hx1
  obtain ⟨hr10, hr18, hr20, hr28, hbw_bound⟩ := stdout_reentrant_align_bounds hr_align hr_bound
  have hbs_u64 : bs.length < 2 ^ 64 := by
    have : syscallErrThreshold.toNat < 2 ^ 64 := (by decide); omega
  have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [h2_64] at hr_bound hbuf_bound hstr_bound
  have hsp64 := stdio_sp_sub_aligned 64 (by decide) hsp hsp_bound (by decide)
  sym_stack_alloc 64; sym_steps; simp only [stdout_sl_off_24, stdout_sl_off_48b]; rw [hx2]
  sym_call hmemrchr; have hcs_mr := hcs
  simp only [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) =
    Pure.NEWLINE_BYTE from rfl]
  cases hfind : Pure.findLastByte bs Pure.NEWLINE_BYTE with
  | none =>
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_mr
    sym_steps; sym_branch hne_one
    · sym_steps; sym_branch hhs
      · have hs_ge : 1024 ≤ bs.length := by
          simp only [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hbs_u64] at hhs
          exact hhs
        refine Reaches.mono_pre ?hpre_178a (lock_write_all_at_178 reentrantPtr bufPtr rb.x1 rb.x1 dq
          bs [] bs outBytes rfl (ptsToU64 rb.x0 ldq reentrantPtr) emp (emp_sepConj _).symm
          rb ?rb_178a hsp hsp_bound hr10 hr18 hbw_bound hbuf_bound hstr_bound hs_ge hbs_err
          ?hx19_a ?hx20_a ?hx22_a ?hsp_a hcode hven_cold (hcold rb.x1 bs []) ?hcs_a)
        case hpre_178a =>
          dsimp only [stdoutLockStackSaved]; rw [List.append_nil]; sep_cancel
          exact sepConj_elim_right _ _
        case hx19_a => rfl
        case hx20_a => rfl
        case hx22_a => rfl
        case hsp_a => rfl
        case hcs_a =>
          exact
            { x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs_mr.d8_eq, d9_eq := hcs_mr.d9_eq, d10_eq := hcs_mr.d10_eq,
              d11_eq := hcs_mr.d11_eq, d12_eq := hcs_mr.d12_eq, d13_eq := hcs_mr.d13_eq,
              d14_eq := hcs_mr.d14_eq, d15_eq := hcs_mr.d15_eq }
      · have hs_lt : bs.length < 1024 := by
          simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hbs_u64] at hhs
          omega
        sym_steps
        have huninit_split : ptsToUninit bufPtr 1024 =
            (ptsToUninit bufPtr bs.length ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (1024 - bs.length)) := by
          conv => lhs; rw [show 1024 = bs.length + (1024 - bs.length) by omega]
          exact ptsToUninit_add (by omega)
        conv => arg 3; rw [huninit_split]
        have hdst_end : bufPtr.toNat + bs.length ≤ 2 ^ 64 := by omega
        have hmc := hmemcpy bs; sym_call hmc; have hcs_mc := hcs; sym_steps 4
        have hinv_bs : Pure.LineWriterBufInv 1024 bs :=
          ⟨by omega, fun b hb => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
            exact Pure.findLastByte_none_props hfind j hj⟩
        refine Reaches.mono_pre ?hpre_epa (lock_write_all_epilogue_14c reentrantPtr bufPtr bs
          outBytes [] bs (ptsToU64 rb.x0 ldq reentrantPtr) (ptsTo rb.x1 dq bs) rfl hinv_bs
          rb ?rb_epa hsp hsp_bound hr10 ?hx8_epa ?hx22_epa ?hsp_epa hcode ?hcs_epa)
        case hpre_epa =>
          dsimp only [stdoutLockStackSaved, bufWriterStdoutBuf]; simp only [List.append_nil]
          sep_cancel; exact sepConj_elim_right _ _
        case hx8_epa => rfl
        case hx22_epa => rfl
        case hsp_epa => rfl
        case hcs_epa =>
          exact
            { x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs_mc.d8_eq.trans hcs_mr.d8_eq, d9_eq := hcs_mc.d9_eq.trans hcs_mr.d9_eq,
              d10_eq := hcs_mc.d10_eq.trans hcs_mr.d10_eq,
              d11_eq := hcs_mc.d11_eq.trans hcs_mr.d11_eq,
              d12_eq := hcs_mc.d12_eq.trans hcs_mr.d12_eq,
              d13_eq := hcs_mc.d13_eq.trans hcs_mr.d13_eq,
              d14_eq := hcs_mc.d14_eq.trans hcs_mr.d14_eq,
              d15_eq := hcs_mc.d15_eq.trans hcs_mr.d15_eq }
    · exfalso; rw [hx0_mr] at hne_one; simp at hne_one
  | some idx =>
    obtain ⟨hidx_lt, _, _⟩ := Pure.findLastByte_some_props hfind
    apply Reaches.assert_pure (φ := rb_ret.x0 = 1#64 ∧ rb_ret.x1 = BitVec.ofNat 64 idx)
      (by sep_frame)
    rintro ⟨hx0_mr, hx1_mr⟩
    let pre := bs.take (idx + 1); let suf := bs.drop (idx + 1)
    have hpre_len : pre.length = idx + 1 := by rw [List.length_take]; omega
    have hsuf_len : suf.length = bs.length - (idx + 1) := by rw [List.length_drop]
    have hbs_split : bs = pre ++ suf := (List.take_append_drop (idx + 1) bs).symm
    have hidx1_bv : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 pre.length := by
      rw [hpre_len]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsuf_bv : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pre.length =
        BitVec.ofNat 64 suf.length := by
      rw [hpre_len, hsuf_len]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    sym_steps; sym_branch hne_one
    · exfalso; rw [hx0_mr] at hne_one; simp at hne_one
    · sym_steps; rw [hx1_mr, hidx1_bv]; sym_branch hblo
      · exfalso; rw [hpre_len] at hblo
        simp only [decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbs_u64] at hblo
        have := Nat.mod_eq_of_lt (a := idx + 1) (b := 2 ^ 64) (by omega); omega
      · rw [hsuf_bv]
        have hstr_split : ptsTo rb.x1 dq bs =
            (ptsTo rb.x1 dq pre ∗ ptsTo (rb.x1 + BitVec.ofNat 64 pre.length) dq suf) := by
          (conv => lhs; rw [hbs_split]); exact ptsTo_append (by rw [hpre_len, hsuf_len]; omega)
        (conv => arg 3; rw [hstr_split]); sym_steps
        have hpre_bnd : rb.x1.toNat + pre.length ≤ 18446744073709551616 := by omega
        have hpre_err : pre.length < syscallErrThreshold.toNat := by omega
        have huw := huwrite pre; sym_call huw; have hcs_uw := hcs
        apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_uw
        sym_branch hcbz_uw
        · sym_steps; sym_branch hhs_s
          · have hs_ge : 1024 ≤ suf.length := by
              have hsuf_u64 : suf.length < 2 ^ 64 := by omega
              simp only [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hsuf_u64] at hhs_s
              exact hhs_s
            have hs_bnd : (rb.x1 + BitVec.ofNat 64 pre.length).toNat + suf.length ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            have hs_err : suf.length < syscallErrThreshold.toNat := by omega
            refine Reaches.mono_pre ?hpre_178b (lock_write_all_at_178 reentrantPtr bufPtr rb.x1
              (rb.x1 + BitVec.ofNat 64 pre.length) dq bs pre suf outBytes hbs_split.symm
              (ptsToU64 rb.x0 ldq reentrantPtr) (ptsTo rb.x1 dq pre) hstr_split
              rb ?rb_178b hsp hsp_bound hr10 hr18 hbw_bound hbuf_bound hs_bnd hs_ge hs_err
              ?hx19_b ?hx20_b ?hx22_b ?hsp_b hcode hven_cold
              (hcold (rb.x1 + BitVec.ofNat 64 pre.length) suf pre) ?hcs_b)
            case hpre_178b =>
              dsimp only [stdoutLockStackSaved]; sep_cancel; exact sepConj_elim_right _ _
            case hx19_b => rfl
            case hx20_b => rfl
            case hx22_b => rfl
            case hsp_b => rfl
            case hcs_b =>
              exact
                { x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
                  d8_eq := hcs_uw.d8_eq.trans hcs_mr.d8_eq,
                  d9_eq := hcs_uw.d9_eq.trans hcs_mr.d9_eq,
                  d10_eq := hcs_uw.d10_eq.trans hcs_mr.d10_eq,
                  d11_eq := hcs_uw.d11_eq.trans hcs_mr.d11_eq,
                  d12_eq := hcs_uw.d12_eq.trans hcs_mr.d12_eq,
                  d13_eq := hcs_uw.d13_eq.trans hcs_mr.d13_eq,
                  d14_eq := hcs_uw.d14_eq.trans hcs_mr.d14_eq,
                  d15_eq := hcs_uw.d15_eq.trans hcs_mr.d15_eq }
          · have hs_lt : suf.length < 1024 := by
              have hsuf_u64 : suf.length < 2 ^ 64 := by omega
              simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hsuf_u64] at hhs_s
              omega
            sym_steps
            have huninit_split : ptsToUninit bufPtr 1024 =
                (ptsToUninit bufPtr suf.length ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 suf.length) (1024 - suf.length)) := by
              conv => lhs; rw [show 1024 = suf.length + (1024 - suf.length) by omega]
              exact ptsToUninit_add (by omega)
            conv => arg 3; rw [huninit_split]
            have hdst_end : bufPtr.toNat + suf.length ≤ 2 ^ 64 := by omega
            have hsrc_end : (rb.x1 + BitVec.ofNat 64 pre.length).toNat + suf.length ≤ 2 ^ 64 := by
              by_cases hs0 : suf.length = 0
              · have := (rb.x1 + BitVec.ofNat 64 pre.length).isLt; omega
              · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
            have hmc := hmemcpy suf; sym_call hmc; have hcs_mc := hcs; sym_steps 3
            have hinv_suf : Pure.LineWriterBufInv 1024 suf := ⟨by omega, fun b hb => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb; rw [hsuf_len] at hj
              rw [List.getElem_drop]
              exact (Pure.findLastByte_some_props hfind).2.2 (idx + 1 + j) (by omega) (by omega)⟩
            refine Reaches.mono_pre ?hpre_epb (lock_write_all_epilogue_14c reentrantPtr bufPtr bs
              outBytes pre suf (ptsToU64 rb.x0 ldq reentrantPtr) (ptsTo rb.x1 dq bs)
              hbs_split.symm hinv_suf rb ?rb_epb hsp hsp_bound hr10 ?hx8_epb ?hx22_epb ?hsp_epb
              hcode ?hcs_epb)
            case hpre_epb =>
              rw [hstr_split]; dsimp only [stdoutLockStackSaved, bufWriterStdoutBuf]
              sep_cancel; exact sepConj_elim_right _ _
            case hx8_epb => rfl
            case hx22_epb => rfl
            case hsp_epb => rfl
            case hcs_epb =>
              exact
                { x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
                  d8_eq := hcs_mc.d8_eq.trans (hcs_uw.d8_eq.trans hcs_mr.d8_eq),
                  d9_eq := hcs_mc.d9_eq.trans (hcs_uw.d9_eq.trans hcs_mr.d9_eq),
                  d10_eq := hcs_mc.d10_eq.trans (hcs_uw.d10_eq.trans hcs_mr.d10_eq),
                  d11_eq := hcs_mc.d11_eq.trans (hcs_uw.d11_eq.trans hcs_mr.d11_eq),
                  d12_eq := hcs_mc.d12_eq.trans (hcs_uw.d12_eq.trans hcs_mr.d12_eq),
                  d13_eq := hcs_mc.d13_eq.trans (hcs_uw.d13_eq.trans hcs_mr.d13_eq),
                  d14_eq := hcs_mc.d14_eq.trans (hcs_uw.d14_eq.trans hcs_mr.d14_eq),
                  d15_eq := hcs_mc.d15_eq.trans (hcs_uw.d15_eq.trans hcs_mr.d15_eq) }
        · exfalso; rw [hx0_uw] at hcbz_uw; simp at hcbz_uw

#derive_fn_specs sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"
  from stdout_lock_write_all_from_empty_atom_ok as stdout_lock_write_all_from_empty_sym_ok

end VerifiedLibraries.RustStd

end
