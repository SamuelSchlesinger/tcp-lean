/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Read
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import VerifiedLibraries.Musl.Generated.WriteDecomp
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet

/-!
# Musl `write` Proof & `MuslStdioIface` Packaging (`VerifiedLibraries.Musl.Proofs.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes` using ProofLib V2 (`ProofLib.VDec.V2` + `CallSpec` +
`ProofLib.IPM`), composing `syscall_cp_write_sym_ok` (`bl __syscall_cp`) and
`syscall_ret_sym_fast_ok` (`b __syscall_ret` tail-call), and packages `read_sym_ok` and
`write_sym_ok` into the existential `MuslStdioIface` interface (`muslStdioCtx`, `muslStdioIface`).
-/

public section

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 VerifiedLibraries.Musl.Generated.WriteDecomp

-- Work around `WriteDecomp` inferring 0 args for `__syscall_cp` (whose `x0` is set via `movz w0`).
private def writeBlk0 : FnMachBlock :=
  { muslWrite_blk_0 with
    insts := muslWrite_blk_0.insts.map fun mi =>
      match mi.reloc with
      | .call26 0 t 0 1 d a => { mi with reloc := .call26 0 t 4 1 d a }
      | _ => mi }

private def writeMachCFG : FnMachCFG :=
  { muslWriteMachCFG with
    symSigs := [(.sym "__syscall_cp" false, 4, 1), (.sym "__syscall_ret" false, 1, 1)],
    blocks := [writeBlk0] }

private def writeIR0 : BasicBlock :=
  { muslWrite_ir_0 with
    ops := muslWrite_ir_0.ops.dropLast ++
      [.pure .zext32to64 [11], .call 0 [0, 4, 13, 15] 1] }

private def writeIR : IRFn :=
  { muslWriteIR with blocks := [writeIR0] }

private theorem write_decompiled :
    checkFnDecompiled writeAtom writeMachCFG muslWriteHints writeIR = true := by
  decide +kernel

private abbrev writePost (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (buf ret : BitVec 64) : SepProp :=
  let n := min bs.length MAX_RW_COUNT
  ⌜ret = BitVec.ofNat 64 n⌝ ∗
  ptsTo buf dq bs ∗
  stdoutStream (outBytes ++ bs.take n)

private abbrev muslStdoutWriteCallSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : CallSpec :=
  .fn3 16
    (pre := fun fd buf cnt =>
      ⌜fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧ cnt < Pure.syscallErrThreshold ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗
      stdoutStream outBytes)
    (post := fun _ buf _ ret => writePost dq bs outBytes buf ret)

private def sccpWriteCallSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : CallSpec :=
  .fn4 0
    (pre := fun nr fd buf cnt =>
      ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗
      stdoutStream outBytes)
    (post := fun _ _ buf _ ret => writePost dq bs outBytes buf ret)

private def syscallRetOkCallSpec : CallSpec :=
  .fn1 0
    (pre := fun r => ⌜r < Pure.syscallErrThreshold⌝)
    (post := fun r ret => ⌜ret = r⌝)

private theorem clamped_len_lt_syscallErrThreshold {len : Nat} {cnt : BitVec 64}
    (hlen : cnt.toNat = len) (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (min len MAX_RW_COUNT) < Pure.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Pure.syscallErrThreshold.isLt; omega)]
  omega

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  have hctx :
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
      (CodeAtomLoaded writeAtom pl ∗
        FnSpecAt onExit (pl.symAddr "__syscall_cp") (sccpWriteCallSpec dq bs outBytes) ∗
        FnSpecAt onExit (pl.symAddr "__syscall_ret") syscallRetOkCallSpec) :=
    sepConj_mono_right _ (by
      rw [← sepConj_assoc]
      exact sepConj_mono
        (fnSpecAt_of_abiCallOk
          (syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
        (fnSpecAt_of_abiCallOk (syscall_ret_sym_fast_ok hsym_ret)))
  refine abiCallOk_of_fnSpecAt (spec := muslStdoutWriteCallSpec dq bs outBytes)
    (Entails.trans hctx ?_)
  refine liftFn_sound_decompiled writeAtom writeMachCFG muslWriteHints writeIR
    (muslStdoutWriteCallSpec dq bs outBytes)
    (hcode := sepConj_elim_left _ _)
    (hven := Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [muslWrite_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption))
    (hdec := write_decompiled)
    (hchkSpec := by dsimp only [muslStdoutWriteCallSpec, CallSpec.fn3]; decide) ?_
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hfd, hlen, hcnt, hzero⟩
  wp_steps
  wp_call (sccpWriteCallSpec dq bs outBytes)
  iSplitR []
  · dsimp only [sccpWriteCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iFrame
    iPureIntro
    refine ⟨rfl, ?_, hlen, hzero⟩
    rw [evalBitfield_w64_sbfm_sxtw, hfd]; rfl
  dsimp only [sccpWriteCallSpec, writePost, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iIntros %r0 [%hr0 [hbuf hstdout]]
  wp_tail_call syscallRetOkCallSpec
  dsimp only [writeIR, muslWriteIR, syscallRetOkCallSpec, CallSpec.fn1,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iSplitL []
  · iPureIntro
    rw [hr0]
    exact clamped_len_lt_syscallErrThreshold hlen hcnt
  iSplitL []
  · iPureIntro
  iIntros %retVals %hretEq
  iModIntro
  iFrame
  iPureIntro
  exact hretEq.trans hr0

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.symAddr "write")
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact write_atom_ok onExit pl dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

/-! ## Existential `MuslStdioIface` Instance (`muslStdioCtx`, `muslStdioIface`) -/

/-- Combined persistent code-atom footprint for musl's `read` and `write` standard-stream wrappers. -/
@[expose] def muslStdioCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentMuslStdioCtx (pl : LinkPlacement) : SepPersistent (muslStdioCtx pl) := by
  unfold muslStdioCtx
  infer_instance

/-- Existential `MuslStdioIface` packaging `read_sym_ok` and `write_sym_ok` behind `muslStdioCtx pl`. -/
@[expose] def muslStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by rfl)
    (hsym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by rfl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by rfl)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by rfl)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by rfl)
    (hven_read_cp : pl.veneerAt readAtom.id 0x24 = none := by rfl)
    (hven_read_ret : pl.veneerAt readAtom.id 0x2c = none := by rfl)
    (hven_write_cp : pl.veneerAt writeAtom.id 0x24 = none := by rfl)
    (hven_write_ret : pl.veneerAt writeAtom.id 0x2c = none := by rfl) :
    MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write") where
  Ctx := muslStdioCtx pl
  read_ok := fun rem =>
    AbiCallOk.mono_ctx (sepConj_mono_right _ (sepConj_elim_right _ _))
      (read_sym_ok rem hsym_read hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_read_cp hven_read_ret)
  write_ok := fun dq bs outBytes =>
    AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (write_sym_ok dq bs outBytes hsym_write hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_write_cp hven_write_ret)

end VerifiedLibraries.Musl
end
