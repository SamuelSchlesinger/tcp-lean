/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `StdoutLock::write_all` Contract & Join-Point Lemmas (`Io.StdoutLockBase`)

Defines the `RefCell<LineWriter<StdoutRaw>>` memory predicate (`stdoutRefCellWriter`),
the `<StdoutLock as Write>::write_all` contract (`stdoutLockWriteAllSpec`), and the
shared CFG join-point lemmas (`+0x50`, `+0xbc`, `+0x114`, and epilogue `+0x144`)
used by `Io.StdoutLock`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## `RefCell<LineWriter<StdoutRaw>>` Layout & `<StdoutLock as Write>::write_all` Spec -/

/-- Unborrowed `RefCell<LineWriter<StdoutRaw>>` inside `ReentrantLock` at `reentrantPtr`
    (`[+0x10] = 0#64` borrow count, `[+0x18..+0x31)` `LineWriter` fields, plus heap buffer). -/
def stdoutRefCellWriter (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes : List (BitVec 8)) : SepProp :=
  ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
  bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
  bufWriterStdoutBuf cap bufPtr bufBytes

abbrev stdoutLockWriteAllSym : String :=
  "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"

abbrev memrchrSym : String := "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"
abbrev flushBufSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"
abbrev unixStdoutWriteAllSym : String :=
  "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_"

/-- Contract for `<StdoutLock as Write>::write_all(lockPtr, strPtr, bs.length)`:
    updates `(outBytes, bufBytes)` according to `Pure.lineWriterStep outBytes bufBytes bs`
    and returns `x0 = 0#64` (`Ok(())`). -/
def stdoutLockWriteAllSpec (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes bs
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

#derive_abi_frames stdoutLockWriteAllSpec

abbrev lockWriteAllAtom :=
  rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom

theorem stdout_reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left hk

theorem stdout_sl_off_24 (s : BitVec 64) : s + 16#64 + 8#64 = s + 24#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_sl_off_32 (s : BitVec 64) : s + 24#64 + 8#64 = s + 32#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_sl_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_sl_off_48b (s : BitVec 64) : s + 24#64 + 24#64 = s + 48#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_rl_off_20 (r : BitVec 64) : r + 0x18#64 + 0x8#64 = r + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_rl_off_28 (r : BitVec 64) : r + 0x18#64 + 0x10#64 = r + 0x28#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_rl_off_30 (r : BitVec 64) : r + 0x18#64 + 0x18#64 = r + 0x30#64 := by
  rw [BitVec.add_assoc]; rfl

theorem stdout_reentrant_align_bounds {r : BitVec 64}
    (halign : r.toNat % 8 = 0) (hbound : r.toNat + 56 ≤ 2 ^ 64) :
    (r + 0x10#64).toNat % 8 = 0 ∧
    (r + 0x18#64).toNat % 8 = 0 ∧
    (r + 0x20#64).toNat % 8 = 0 ∧
    (r + 0x28#64).toNat % 8 = 0 ∧
    (r + 0x18#64).toNat + 25 ≤ 2 ^ 64 := by
  have h10 : (r + 0x10#64).toNat = r.toNat + 16 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 16 < 2 ^ 64; omega)]; rfl
  have h18 : (r + 0x18#64).toNat = r.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 24 < 2 ^ 64; omega)]; rfl
  have h20 : (r + 0x20#64).toNat = r.toNat + 32 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 32 < 2 ^ 64; omega)]; rfl
  have h28 : (r + 0x28#64).toNat = r.toNat + 40 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 40 < 2 ^ 64; omega)]; rfl
  omega

def stdoutLockStackSaved (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 64#64 + 16#64) .full (leBytes64 rb.x23) ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-! ## CFG Join-Point Lemmas (`+0x144`, `+0xbc`, `+0x114`, `+0x50`) -/

theorem stdout_lock_write_all_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reentrantPtr cap bufPtr oldLenWord : BitVec 64)
    (newBuf outFinal : List (BitVec 8)) (P_lock P_str : SepProp)
    (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (_hr10_align : (reentrantPtr + 0x10#64).toNat % 8 = 0)
    (_hr28_align : (reentrantPtr + 0x28#64).toNat % 8 = 0)
    (hx8 : rb2.x8 = BitVec.ofNat 64 newBuf.length)
    (hx22 : rb2.x22 = reentrantPtr) (hsp2 : rb2.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hcs2 : CalleeSavedPreserved
      { rb with
          x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
          x22 := reentrantPtr, x23 := rb2.x23, x29 := rb2.x29, sp := rb.sp - 64#64 } rb2) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 324)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 64#64) 144 ∗
        stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full oldLenWord ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr newBuf ∗
        stdoutStream outFinal ∗ P_lock ∗ P_str)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 208 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ P_str ∗
            stdoutRefCellWriter reentrantPtr cap bufPtr newBuf ∗
            stdoutStream outFinal) := by
  dsimp only [stdoutLockStackSaved, stdoutRefCellWriter, bufWriterStdoutFields]
  simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
  cases rb2; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd2
  cases simd2; dsimp only at hx8 hx22 hsp2; cases hx8.symm; cases hx22.symm; cases hsp2.symm
  sym_steps
  sym_stack_free
  sym_ret

theorem stdout_lock_write_all_at_bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) (P_lock : SepProp)
    (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (haligns : (reentrantPtr + 0x10#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x18#64).toNat % 8 = 0 ∧
      (reentrantPtr + 0x20#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x28#64).toNat % 8 = 0)
    (hbuf_bound : bufPtr.toNat + cap.toNat ≤ 2 ^ 64)
    (hstr_bound : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hfit : bufBytes.length + bs.length < cap.toNat)
    (hx19 : rb1.x19 = BitVec.ofNat 64 bs.length)
    (hx20 : rb1.x20 = strPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 bufBytes.length)
    (hx22 : rb1.x22 = reentrantPtr)
    (hsp1 : rb1.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mc : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hcs1 : CalleeSavedPreserved
      { rb with
          x19 := BitVec.ofNat 64 bs.length, x20 := strPtr,
          x21 := BitVec.ofNat 64 bufBytes.length, x22 := reentrantPtr,
          x23 := rb1.x23, x29 := rb1.x29, sp := rb.sp - 64#64 } rb1) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 188)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 64#64) 144 ∗
        stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ P_lock)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 208 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ ptsTo strPtr dq bs ∗
            stdoutRefCellWriter reentrantPtr cap bufPtr (bufBytes ++ bs) ∗
            stdoutStream outBytes) := by
  obtain ⟨hr10, hr18, hr20, hr28⟩ := haligns
  have hcap_u64 : cap.toNat < 2 ^ 64 := cap.isLt
  have hsp64 : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0; omega
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx19 hx20 hx21 hx22 hsp1
  cases hx19.symm; cases hx20.symm; cases hx21.symm; cases hx22.symm; cases hsp1.symm
  conv => arg 3; dsimp only [bufWriterStdoutBuf]
  sym_steps
  sym_branch hhs
  · exfalso
    have hbuflen : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbslen : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsub : (cap - BitVec.ofNat 64 bufBytes.length).toNat = cap.toNat - bufBytes.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbuflen]; omega), hbuflen]
    simp only [decide_eq_true_iff, BitVec.le_def, hsub, hbslen] at hhs
    omega
  · sym_steps
    have huninit_split :
        ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) bs.length ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 bs.length)
            (cap.toNat - (bufBytes.length + bs.length))) := by
      have heq : cap.toNat - bufBytes.length =
          bs.length + (cap.toNat - (bufBytes.length + bs.length)) := by omega
      conv => lhs; rw [heq]
      exact ptsToUninit_add (by omega)
    rw [huninit_split]
    have hdst_end : (bufPtr + BitVec.ofNat 64 bufBytes.length).toNat + bs.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hbs_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym_call hmemcpy
    have hcs_mc := hcs
    sym_steps 2
    have hadd_bv :
        BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (bufBytes.length + bs.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine Reaches.mono_pre ?hpre_ep (stdout_lock_write_all_epilogue
      reentrantPtr cap bufPtr (BitVec.ofNat 64 bufBytes.length)
      (bufBytes ++ bs) outBytes P_lock (ptsTo strPtr dq bs)
      rb ?rb_ep hsp hsp_bound hr10 hr28 ?hx8_ep ?hx22_ep ?hsp_ep hcode ?hcs_ep)
    case hpre_ep =>
      have hmerge_buf :
          ptsTo bufPtr .full (bufBytes ++ bs) =
          (ptsTo bufPtr .full bufBytes ∗
            ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full bs) :=
        ptsTo_append (by omega)
      dsimp only [bufWriterStdoutBuf]
      rw [hmerge_buf, List.length_append, ← hadd_bv, ← BitVec.add_assoc]
      sep_cancel; exact sepConj_elim_right _ _
    case hx8_ep => rw [List.length_append, ← hadd_bv]
    case hx22_ep => rfl
    case hsp_ep => rfl
    case hcs_ep =>
      exact {
        x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
        x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
        d8_eq := hcs_mc.d8_eq.trans hcs1.d8_eq, d9_eq := hcs_mc.d9_eq.trans hcs1.d9_eq
        d10_eq := hcs_mc.d10_eq.trans hcs1.d10_eq, d11_eq := hcs_mc.d11_eq.trans hcs1.d11_eq
        d12_eq := hcs_mc.d12_eq.trans hcs1.d12_eq, d13_eq := hcs_mc.d13_eq.trans hcs1.d13_eq
        d14_eq := hcs_mc.d14_eq.trans hcs1.d14_eq, d15_eq := hcs_mc.d15_eq.trans hcs1.d15_eq }

theorem stdout_lock_write_all_at_114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs pre suf outFlushed : List (BitVec 8)) (hbs : bs = pre ++ suf) (P_lock : SepProp)
    (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (haligns : (reentrantPtr + 0x10#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x18#64).toNat % 8 = 0 ∧
      (reentrantPtr + 0x20#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x28#64).toNat % 8 = 0)
    (hbuf_bound : bufPtr.toNat + cap.toNat ≤ 2 ^ 64)
    (hstr_bound : strPtr.toNat + (pre.length + suf.length) ≤ 2 ^ 64)
    (hsuf_fit : suf.length < cap.toNat)
    (hx19 : rb1.x19 = BitVec.ofNat 64 suf.length)
    (hx20 : rb1.x20 = strPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 pre.length)
    (hx22 : rb1.x22 = reentrantPtr)
    (hsp1 : rb1.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mc : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq suf))
    (hcs1 : CalleeSavedPreserved
      { rb with
          x19 := BitVec.ofNat 64 suf.length, x20 := strPtr,
          x21 := BitVec.ofNat 64 pre.length, x22 := reentrantPtr,
          x23 := rb1.x23, x29 := rb1.x29, sp := rb.sp - 64#64 } rb1) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 276)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 64#64) 144 ∗
        stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full 0#64 ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq pre ∗
        ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗
        stdoutStream outFlushed ∗ P_lock)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 208 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ ptsTo strPtr dq bs ∗
            stdoutRefCellWriter reentrantPtr cap bufPtr suf ∗
            stdoutStream outFlushed) := by
  obtain ⟨hr10, hr18, hr20, hr28⟩ := haligns
  have hcap_u64 : cap.toNat < 2 ^ 64 := cap.isLt
  have hsp64 : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0; omega
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx19 hx20 hx21 hx22 hsp1
  cases hx19.symm; cases hx20.symm; cases hx21.symm; cases hx22.symm; cases hsp1.symm
  sym_steps
  sym_branch hhs
  · exfalso
    have hsuf_toNat : (BitVec.ofNat 64 suf.length).toNat = suf.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_true_iff, BitVec.le_def, hsuf_toNat] at hhs
    omega
  · sym_steps
    have huninit_split :
        ptsToUninit bufPtr cap.toNat =
        (ptsToUninit bufPtr suf.length ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 suf.length) (cap.toNat - suf.length)) := by
      have heq : cap.toNat = suf.length + (cap.toNat - suf.length) := by omega
      conv => lhs; rw [heq]
      exact ptsToUninit_add (by omega)
    rw [huninit_split]
    have hdst_end : bufPtr.toNat + suf.length ≤ 2 ^ 64 := by omega
    have hsrc_end : (strPtr + BitVec.ofNat 64 pre.length).toNat + suf.length ≤ 2 ^ 64 := by
      by_cases hsuf0 : suf.length = 0
      · have := (strPtr + BitVec.ofNat 64 pre.length).isLt; omega
      · have hpre_lt : pre.length < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_lt,
          Nat.mod_eq_of_lt (by omega)]
        omega
    sym_call hmemcpy
    have hcs_mc := hcs
    sym_steps 1
    refine Reaches.mono_pre ?hpre_ep (stdout_lock_write_all_epilogue
      reentrantPtr cap bufPtr 0#64 suf outFlushed
      P_lock (ptsTo strPtr dq bs)
      rb ?rb_ep hsp hsp_bound hr10 hr28 ?hx8_ep ?hx22_ep ?hsp_ep hcode ?hcs_ep)
    case hpre_ep =>
      rw [hbs, ptsTo_append (by omega)]
      dsimp only [bufWriterStdoutBuf]
      sep_cancel; exact sepConj_elim_right _ _
    case hx8_ep => rfl
    case hx22_ep => rfl
    case hsp_ep => rfl
    case hcs_ep =>
      exact {
        x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
        x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
        d8_eq := hcs_mc.d8_eq.trans hcs1.d8_eq, d9_eq := hcs_mc.d9_eq.trans hcs1.d9_eq
        d10_eq := hcs_mc.d10_eq.trans hcs1.d10_eq, d11_eq := hcs_mc.d11_eq.trans hcs1.d11_eq
        d12_eq := hcs_mc.d12_eq.trans hcs1.d12_eq, d13_eq := hcs_mc.d13_eq.trans hcs1.d13_eq
        d14_eq := hcs_mc.d14_eq.trans hcs1.d14_eq, d15_eq := hcs_mc.d15_eq.trans hcs1.d15_eq }

theorem stdout_lock_write_all_at_50 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs pre suf bufBytes outBytes : List (BitVec 8)) (hbs : bs = pre ++ suf) (P_lock : SepProp)
    (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (haligns : (reentrantPtr + 0x10#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x18#64).toNat % 8 = 0 ∧
      (reentrantPtr + 0x20#64).toNat % 8 = 0 ∧ (reentrantPtr + 0x28#64).toNat % 8 = 0 ∧
      (reentrantPtr + 0x18#64).toNat + 25 ≤ 2 ^ 64)
    (hbuf_bound : bufPtr.toNat + cap.toNat ≤ 2 ^ 64)
    (hstr_bound : strPtr.toNat + (pre.length + suf.length) ≤ 2 ^ 64)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hfit : bufBytes.length + (pre.length + suf.length) < cap.toNat)
    (hx19 : rb1.x19 = BitVec.ofNat 64 suf.length)
    (hx20 : rb1.x20 = strPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 pre.length)
    (hx22 : rb1.x22 = reentrantPtr)
    (hx23 : rb1.x23 = BitVec.ofNat 64 bufBytes.length)
    (hsp1 : rb1.sp = rb.sp - 64#64)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none)
    (hven_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemcpy : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (hflush : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) ctx
        (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes))
    (huwrite : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes))
    (hcs1 : CalleeSavedPreserved
      { rb with
          x19 := BitVec.ofNat 64 suf.length, x20 := strPtr,
          x21 := BitVec.ofNat 64 pre.length, x22 := reentrantPtr,
          x23 := BitVec.ofNat 64 bufBytes.length, x29 := rb1.x29, sp := rb.sp - 64#64 } rb1) :
    Reaches onExit (pl.atomAddr lockWriteAllAtom.id + BitVec.ofNat 64 80)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 64#64) 144 ∗
        stdoutLockStackSaved rb ∗
        ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗
        ptsTo strPtr dq pre ∗
        ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗
        stdoutStream outBytes ∗ P_lock)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 208 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ P_lock ∗ ptsTo strPtr dq bs ∗
            stdoutRefCellWriter reentrantPtr cap bufPtr suf ∗
            stdoutStream (outBytes ++ (bufBytes ++ pre))) := by
  obtain ⟨hr10, hr18, hr20, hr28, hr18_end⟩ := haligns
  have hcap_u64 : cap.toNat < 2 ^ 64 := cap.isLt
  have hbuf_u64 : bufBytes.length < 2 ^ 64 := by omega
  have hsp64 : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0; omega
  cases rb1; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd1
  cases simd1; dsimp only at hx19 hx20 hx21 hx22 hx23 hsp1
  cases hx19.symm; cases hx20.symm; cases hx21.symm; cases hx22.symm; cases hx23.symm; cases hsp1.symm
  sym_branch hcbz_buf
  · -- `bufBytes = []`: direct `unix::Stdout::write_all` on `pre`
    have hnil : bufBytes = [] := by
      have hz := congrArg BitVec.toNat (eq_of_beq hcbz_buf)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf_u64] at hz
      exact List.eq_nil_of_length_eq_zero (by simpa using hz)
    subst hnil
    simp only [List.nil_append, List.length_nil]
    conv => arg 3; dsimp only [bufWriterStdoutBuf]
    have h0_bv : BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 := rfl
    conv => arg 3; simp only [h0_bv, List.length_nil, BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj]
    sym_steps
    have hpre_bound : strPtr.toNat + pre.length ≤ 2 ^ 64 := by omega
    have hpre_err : pre.length < syscallErrThreshold.toNat := by omega
    have huw := huwrite pre
    sym_call huw
    have hcs_uw := hcs
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_uw
    sym_branch hcbz_uw
    · refine Reaches.mono_pre ?hpre_114a (stdout_lock_write_all_at_114
        reentrantPtr cap bufPtr strPtr dq bs pre suf (outBytes ++ pre) hbs P_lock
        rb ?rb_114a hsp hsp_bound ⟨hr10, hr18, hr20, hr28⟩ hbuf_bound
        (by omega) (by omega) ?hx19_a ?hx20_a ?hx21_a ?hx22_a ?hsp_a
        hcode hven_mc3 (hmemcpy suf) ?hcs_a)
      case hpre_114a => dsimp only [stdoutLockStackSaved]; sep_cancel; exact sepConj_elim_right _ _
      case hx19_a => rfl
      case hx20_a => rfl
      case hx21_a => rfl
      case hx22_a => rfl
      case hsp_a => rfl
      case hcs_a =>
        exact {
          x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
          x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
          d8_eq := hcs_uw.d8_eq.trans hcs1.d8_eq, d9_eq := hcs_uw.d9_eq.trans hcs1.d9_eq
          d10_eq := hcs_uw.d10_eq.trans hcs1.d10_eq, d11_eq := hcs_uw.d11_eq.trans hcs1.d11_eq
          d12_eq := hcs_uw.d12_eq.trans hcs1.d12_eq, d13_eq := hcs_uw.d13_eq.trans hcs1.d13_eq
          d14_eq := hcs_uw.d14_eq.trans hcs1.d14_eq, d15_eq := hcs_uw.d15_eq.trans hcs1.d15_eq }
    · exfalso; rw [hx0_uw] at hcbz_uw; simp at hcbz_uw
  · -- `0 < bufBytes.length`: `memcpy(pre)` + `flush_buf(bufBytes ++ pre)` -> `+0x114`
    conv => arg 3; dsimp only [bufWriterStdoutBuf]
    sym_steps
    sym_branch hhs_pre
    · exfalso
      have hbuflen : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf_u64]
      have hprelen : (BitVec.ofNat 64 pre.length).toNat = pre.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsub : (cap - BitVec.ofNat 64 bufBytes.length).toNat =
          cap.toNat - bufBytes.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbuflen]; omega), hbuflen]
      simp only [decide_eq_true_iff, BitVec.le_def, hsub, hprelen] at hhs_pre
      omega
    · sym_steps
      have huninit_pre :
          ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) pre.length ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 pre.length)
              (cap.toNat - (bufBytes.length + pre.length))) := by
        have heq : cap.toNat - bufBytes.length =
            pre.length + (cap.toNat - (bufBytes.length + pre.length)) := by omega
        conv => lhs; rw [heq]
        exact ptsToUninit_add (by omega)
      rw [huninit_pre]
      have hdst_pre : (bufPtr + BitVec.ofNat 64 bufBytes.length).toNat + pre.length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf_u64,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hsrc_pre : strPtr.toNat + pre.length ≤ 2 ^ 64 := by omega
      have hmc_pre := hmemcpy pre
      sym_call hmc_pre
      have hcs_mc1 := hcs
      sym_steps 3
      have hadd_pre :
          BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 pre.length =
          BitVec.ofNat 64 (bufBytes.length + pre.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbuf_u64, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbuf_add :
          bufPtr + BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 pre.length =
          bufPtr + BitVec.ofNat 64 (bufBytes.length + pre.length) := by
        rw [BitVec.add_assoc, hadd_pre]
      rw [hbuf_add, hadd_pre]
      have hpre_fl_len : bufBytes.length + pre.length ≤ cap.toNat := by omega
      have hfl : AbiCallOk onExit
          (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
          ctx
          { stackNeed := 144
            pre := fun rb_f =>
              ⌜rb_f.x0 = reentrantPtr + 0x18#64⌝ ∗
              ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
              ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
              ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 (bufBytes.length + pre.length)) ∗
              ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
              ptsTo bufPtr .full bufBytes ∗
              ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full pre ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + pre.length))
                (cap.toNat - (bufBytes.length + pre.length)) ∗
              stdoutStream outBytes
            post := fun _ rb_f' =>
              ⌜rb_f'.x0 = 0#64⌝ ∗
              ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
              ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
              ptsToU64 (reentrantPtr + 0x28#64) .full 0#64 ∗
              ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
              ptsToUninit bufPtr cap.toNat ∗
              stdoutStream (outBytes ++ (bufBytes ++ pre)) } := by
        refine AbiCallOk.conseq
          (spec := bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr (bufBytes ++ pre) outBytes)
          (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) (hflush (bufBytes ++ pre))
        · dsimp only [bufWriterFlushBufSpec, bufWriterStdoutFields, bufWriterStdoutBuf]
          simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
          rw [ptsTo_append (by omega), List.length_append]
          apply pure_sepConj_elim_left; intro hx0_f
          refine pure_sepConj_intro_left ⟨hx0_f, hr18, hr18_end, hpre_fl_len, hbuf_bound, hcap_err⟩ ?_
          sep_cancel
        · dsimp only [bufWriterFlushBufSpec, bufWriterStdoutFields]
          simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
          sep_cancel
      sym_call hfl
      have hcs_fl := hcs
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hx0_fl
      sym_branch hcbnz_fl
      · exfalso; rw [hx0_fl] at hcbnz_fl; simp at hcbnz_fl
      · sym_steps 1
        refine Reaches.mono_pre ?hpre_114b (stdout_lock_write_all_at_114
          reentrantPtr cap bufPtr strPtr dq bs pre suf (outBytes ++ (bufBytes ++ pre)) hbs P_lock
          rb ?rb_114b hsp hsp_bound ⟨hr10, hr18, hr20, hr28⟩ hbuf_bound
          (by omega) (by omega) ?hx19_b ?hx20_b ?hx21_b ?hx22_b ?hsp_b
          hcode hven_mc3 (hmemcpy suf) ?hcs_b)
        case hpre_114b =>
          dsimp only [stdoutLockStackSaved]
          sep_cancel; exact sepConj_elim_right _ _
        case hx19_b => rfl
        case hx20_b => rfl
        case hx21_b => rfl
        case hx22_b => rfl
        case hsp_b => rfl
        case hcs_b =>
          exact {
            x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
            x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
            d8_eq := hcs_fl.d8_eq.trans (hcs_mc1.d8_eq.trans hcs1.d8_eq)
            d9_eq := hcs_fl.d9_eq.trans (hcs_mc1.d9_eq.trans hcs1.d9_eq)
            d10_eq := hcs_fl.d10_eq.trans (hcs_mc1.d10_eq.trans hcs1.d10_eq)
            d11_eq := hcs_fl.d11_eq.trans (hcs_mc1.d11_eq.trans hcs1.d11_eq)
            d12_eq := hcs_fl.d12_eq.trans (hcs_mc1.d12_eq.trans hcs1.d12_eq)
            d13_eq := hcs_fl.d13_eq.trans (hcs_mc1.d13_eq.trans hcs1.d13_eq)
            d14_eq := hcs_fl.d14_eq.trans (hcs_mc1.d14_eq.trans hcs1.d14_eq)
            d15_eq := hcs_fl.d15_eq.trans (hcs_mc1.d15_eq.trans hcs1.d15_eq) }

end VerifiedLibraries.RustStd

end
