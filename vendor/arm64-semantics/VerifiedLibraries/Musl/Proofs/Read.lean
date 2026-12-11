/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import VerifiedLibraries.Musl.Generated.ReadDecomp
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet

/-!
# Musl `read` Proof (`VerifiedLibraries.Musl.Proofs.Read`)

Verifies `readAtom` (`read(0, buf, count)` on standard input) against `muslStdinReadSpec rem`
using ProofLib V2 (`ProofLib.VDec.V2` + `CallSpec` + `ProofLib.IPM`), composing
`syscall_cp_read_sym_ok` (`bl __syscall_cp`) and `syscall_ret_sym_fast_ok`
(`b __syscall_ret` tail-call).
-/

public section

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 VerifiedLibraries.Musl.Generated.ReadDecomp

-- Work around `ReadDecomp` inferring 0 args for `__syscall_cp` (whose `x0` is set via `movz w0`).
private def readBlk0 : FnMachBlock :=
  { muslRead_blk_0 with
    insts := muslRead_blk_0.insts.map fun mi =>
      match mi.reloc with
      | .call26 0 t 0 1 d a => { mi with reloc := .call26 0 t 4 1 d a }
      | _ => mi }

private def readMachCFG : FnMachCFG :=
  { muslReadMachCFG with
    symSigs := [(.sym "__syscall_cp" false, 4, 1), (.sym "__syscall_ret" false, 1, 1)],
    blocks := [readBlk0] }

private def readIR0 : BasicBlock :=
  { muslRead_ir_0 with
    ops := muslRead_ir_0.ops.dropLast ++
      [.pure .zext32to64 [11], .call 0 [0, 4, 13, 15] 1] }

private def readIR : IRFn :=
  { muslReadIR with blocks := [readIR0] }

private theorem read_decompiled :
    checkFnDecompiled readAtom readMachCFG muslReadHints readIR = true := by
  decide +kernel

private abbrev readPost (rem : List (BitVec 8)) (buf cnt ret : BitVec 64) : SepProp :=
  let n := min cnt.toNat MAX_RW_COUNT
  let chunk := rem.take n
  ⌜ret = BitVec.ofNat 64 chunk.length⌝ ∗
  ptsTo buf .full chunk ∗
  ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
  stdinStream (rem.drop n)

private abbrev muslStdinReadCallSpec (rem : List (BitVec 8)) : CallSpec :=
  .fn3 16
    (pre := fun fd buf cnt =>
      ⌜fd.truncate 32 = 0#32 ∧ cnt < Pure.syscallErrThreshold ∧
        (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsToUninit buf cnt.toNat ∗
      stdinStream rem)
    (post := fun _ buf cnt ret => readPost rem buf cnt ret)

private def sccpReadCallSpec (rem : List (BitVec 8)) : CallSpec :=
  .fn4 0
    (pre := fun nr fd buf cnt =>
      ⌜nr = 63#64 ∧ fd.truncate 32 = 0#32 ∧ (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsToUninit buf cnt.toNat ∗
      stdinStream rem)
    (post := fun _ _ buf cnt ret => readPost rem buf cnt ret)

private def syscallRetOkCallSpec : CallSpec :=
  .fn1 0
    (pre := fun r => ⌜r < Pure.syscallErrThreshold⌝)
    (post := fun r ret => ⌜ret = r⌝)

private theorem take_clamped_len_lt_syscallErrThreshold (rem : List (BitVec 8)) {cnt : BitVec 64}
    (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (rem.take (min cnt.toNat MAX_RW_COUNT)).length < Pure.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [List.length_take, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Pure.syscallErrThreshold.isLt; omega)]
  omega

/-- `readAtom` satisfies `muslStdinReadSpec rem`. -/
theorem read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  have hctx :
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
      (CodeAtomLoaded readAtom pl ∗
        FnSpecAt onExit (pl.symAddr "__syscall_cp") (sccpReadCallSpec rem) ∗
        FnSpecAt onExit (pl.symAddr "__syscall_ret") syscallRetOkCallSpec) :=
    sepConj_mono_right _ (by
      rw [← sepConj_assoc]
      exact sepConj_mono
        (fnSpecAt_of_abiCallOk (syscall_cp_read_sym_ok rem hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
        (fnSpecAt_of_abiCallOk (syscall_ret_sym_fast_ok hsym_ret)))
  refine abiCallOk_of_fnSpecAt (spec := muslStdinReadCallSpec rem) (Entails.trans hctx ?_)
  refine liftFn_sound_decompiled readAtom readMachCFG muslReadHints readIR
    (muslStdinReadCallSpec rem)
    (hcode := sepConj_elim_left _ _)
    (hven := Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [muslRead_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption))
    (hdec := read_decompiled)
    (hchkSpec := by dsimp only [muslStdinReadCallSpec, CallSpec.fn3]; decide) ?_
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hfd, hcnt, hzero⟩
  wp_steps
  wp_call (sccpReadCallSpec rem)
  iSplitR []
  · dsimp only [sccpReadCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iFrame
    iPureIntro
    refine ⟨rfl, ?_, hzero⟩
    rw [evalBitfield_w64_sbfm_sxtw, hfd]; rfl
  dsimp only [sccpReadCallSpec, readPost, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iIntros %r0 [%hr0 [hbuf [huninit hstdin]]]
  wp_tail_call syscallRetOkCallSpec
  dsimp only [readIR, muslReadIR, syscallRetOkCallSpec, CallSpec.fn1,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iSplitL []
  · iPureIntro
    rw [hr0]
    exact take_clamped_len_lt_syscallErrThreshold rem hcnt
  iSplitL []
  · iPureIntro
  iIntros %retVals %hretEq
  iModIntro
  iFrame
  iPureIntro
  exact hretEq.trans hr0

@[fn_spec "read"]
theorem read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.symAddr "read")
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  rw [hsym]
  exact read_atom_ok onExit pl rem hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end VerifiedLibraries.Musl
end
