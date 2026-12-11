/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Musl.Proofs.SyscallCp
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Hybrid `FrcCli` `read` & `write` Proofs (`VerifiedLibraries.FrcCli.Proofs.ReadWrite`)

Verifies Zig-compiled `readAtom` and `writeAtom` (`12` instructions each, `16`-byte frame) tail-calling
Rust `libc.a`'s `syscall_retAtom` (`MuslRust.syscallRetOkSpec`, `stackNeed = 32`) using ProofLib V2
(`ProofLib.VDec.V2` + `CallSpec` + `ProofLib.IPM`), yielding `frcStdinReadSpec` and `frcStdoutWriteSpec`
(`stackNeed = 48 = 16 + 32`) packaged into existential `FrcStdioIface onExit pl`.
-/

public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Standard-Stream `read` & `write` Contracts (`stackNeed = 48`) -/

/-- Contract for `read(0, buf, count)` on `stdinStream rem` (`stackNeed = 48 = 16 + 32`),
    clamped to `MAX_RW_COUNT` per Linux `sys_read`. -/
@[expose] def frcStdinReadSpec (rem : List (BitVec 8)) (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2 < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x1 rb.x2.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

#derive_abi_frames frcStdinReadSpec

/-- Contract for `write(1, buf, count)` on `stdoutStream outBytes` (`stackNeed = 48 = 16 + 32`),
    clamped to `MAX_RW_COUNT` per Linux `sys_write`. -/
@[expose] def frcStdoutWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧
      rb.x2 < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames frcStdoutWriteSpec

/-! ## 2. `readAtom` & `writeAtom` Proofs Parameterized over `syscallRetOkSpec` -/

open AtomSep.ABI.V2
open AtomSep.IPM
open VDec.IR
open VDec.Lift
open VDec.V2

private def syscallRwBlk0 (nr : BitVec 16) : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .str .X64 (.gpr 30#5) (.PreIndex (.sp) (-16#64)) },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) nr 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "__syscall_cp" false) 4 1 },
      { inst := .ldr .W64 .X64 false (.gpr 30#5) (.PostIndex (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 1 (.sym "__syscall_ret" false) 1 } }

private def syscallRwMachCFG (nr : BitVec 16) : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "__syscall_cp" false, 4, 1), (.sym "__syscall_ret" false, 1, 1)],
    blocks := [syscallRwBlk0 nr] }

private def syscallRwHints : FnHints :=
  { layout := {
      frameSize := 16,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .pad 8 8] },
    blockIns := [
      { spOff := 0,
        symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
          (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
          (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
          (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
          (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
          (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)],
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)],
        hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def syscallRwIR (nr : BitVec 32) : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [{
      params := [.i64, .i64, .i64],
      ops := [
        .pure (.sbfm64 0 31) [2],
        .pure (.const64 0x0#64) [],
        .pure .or64 [0, 2],
        .pure (.const64 0x0#64) [],
        .pure .or64 [0, 5],
        .pure (.const32 nr) [],
        .pure (.const64 0x0#64) [],
        .pure (.const64 0x0#64) [],
        .pure .or64 [1, 0],
        .pure (.const64 0x0#64) [],
        .pure (.const64 0x0#64) [],
        .pure .or64 [1, 0],
        .pure (.const64 0x0#64) [],
        .pure .or64 [0, 12],
        .pure (.const64 0x0#64) [],
        .pure (.const64 0x0#64) [],
        .pure .or64 [1, 0],
        .pure .zext32to64 [11],
        .call 0 [0, 4, 13, 15] 1
      ],
      term := .tailCall 1 [0] }] }

private theorem readAtom_decompiled :
    checkFnDecompiled readAtom (syscallRwMachCFG 0x3f#16) syscallRwHints (syscallRwIR 0x3f#32) =
      true := by
  decide +kernel

private theorem writeAtom_decompiled :
    checkFnDecompiled writeAtom (syscallRwMachCFG 0x40#16) syscallRwHints (syscallRwIR 0x40#32) =
      true := by
  decide +kernel

private abbrev syscallRwCallSpec (fd32 : BitVec 32) (preP : BitVec 64 → BitVec 64 → Prop)
    (preS : BitVec 64 → BitVec 64 → SepProp) (retV : BitVec 64 → BitVec 64)
    (postS : BitVec 64 → BitVec 64 → SepProp) : CallSpec :=
  .fn3 (stackNeed := 48)
    (pre := fun fd buf cnt => ⌜fd.truncate 32 = fd32 ∧ preP buf cnt⌝ ∗ preS buf cnt)
    (post := fun _ buf cnt ret => ⌜ret = retV cnt⌝ ∗ postS buf cnt)

private def sccpRwCallSpec (nr : BitVec 64) (fd32 : BitVec 32)
    (preP : BitVec 64 → BitVec 64 → Prop) (preS : BitVec 64 → BitVec 64 → SepProp)
    (retV : BitVec 64 → BitVec 64) (postS : BitVec 64 → BitVec 64 → SepProp) : CallSpec :=
  .fn4 (stackNeed := 0)
    (pre := fun nr' fd buf cnt => ⌜nr' = nr ∧ fd.truncate 32 = fd32 ∧ preP buf cnt⌝ ∗ preS buf cnt)
    (post := fun _ _ buf cnt ret => ⌜ret = retV cnt⌝ ∗ postS buf cnt)

private def syscallRetOkCallSpec : CallSpec :=
  .fn1 (stackNeed := 32)
    (pre := fun r => ⌜r < VerifiedLibraries.MuslRust.syscallErrThreshold⌝)
    (post := fun r ret => ⌜ret = r⌝)

private theorem ofNat_le_lt_syscallErrThreshold {k : Nat} {cnt : BitVec 64}
    (hle : k ≤ cnt.toNat) (hcnt : cnt < VerifiedLibraries.MuslRust.syscallErrThreshold) :
    BitVec.ofNat 64 k < VerifiedLibraries.MuslRust.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := VerifiedLibraries.MuslRust.syscallErrThreshold.isLt; omega)]
  omega

private theorem syscallRw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (nr : BitVec 16) (fd32 : BitVec 32)
    (preWrap preSccp : BitVec 64 → BitVec 64 → Prop)
    (preS postS : BitVec 64 → BitVec 64 → SepProp) (retV : BitVec 64 → BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : atom.relocs =
      [{ offset := 0x24, kind := .call26, target := .sym "__syscall_cp" false, addend := 0 },
       { offset := 0x2c, kind := .jump26, target := .sym "__syscall_ret" false, addend := 0 }])
    (hdec : checkFnDecompiled atom (syscallRwMachCFG nr) syscallRwHints
      (syscallRwIR (nr.zeroExtend 32)) = true)
    (hchk : checkFnCallSpec (syscallRwMachCFG nr) syscallRwHints
      (syscallRwIR (nr.zeroExtend 32)) (.c 3 1 48 .sysv) = true)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpRwCallSpec (nr.zeroExtend 64) fd32 preSccp preS retV postS).toAbiSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec)
    (hven_cp : pl.veneerAt atom.id 0x24 = none)
    (hven_ret : pl.veneerAt atom.id 0x2c = none)
    (himp : ∀ buf cnt, preWrap buf cnt → preSccp buf cnt)
    (hlt : ∀ buf cnt, preWrap buf cnt → retV cnt < VerifiedLibraries.MuslRust.syscallErrThreshold) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (syscallRwCallSpec fd32 preWrap preS retV postS).toAbiSpec := by
  have hven : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [hrel] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption
  refine liftFn_abiCallOk_decompiled atom (syscallRwMachCFG nr) syscallRwHints
    (syscallRwIR (nr.zeroExtend 32)) (syscallRwCallSpec fd32 preWrap preS retV postS)
    hcode (Entails.trans (affine_elim _) hven) hdec ?_
    (hnoGot := rfl) (hentry0 := rfl) (hstrong := rfl) (hchkSpec := hchk)
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hfd, hwrap⟩
  iDestruct (fnSpecAt_of_abiCallOk
    (spec := sccpRwCallSpec (nr.zeroExtend 64) fd32 preSccp preS retV postS) hcp) as #hCp
  iDestruct (fnSpecAt_of_abiCallOk (spec := syscallRetOkCallSpec) hret) as #hRet
  wp_steps
  simp only [syscallRwMachCFG]
  wp_call (sccpRwCallSpec (nr.zeroExtend 64) fd32 preSccp preS retV postS)
  dsimp only [sccpRwCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iSplitR []
  · iFrame
    iPureIntro
    refine ⟨by bv_omega, ?_, himp a1 a2 hwrap⟩
    rw [evalBitfield_w64_sbfm_sxtw, hfd]
    ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega
  iIntros r0 [%hr0 hPost]
  wp_tail_call syscallRetOkCallSpec
  dsimp only [syscallRwIR, syscallRetOkCallSpec, CallSpec.fn1, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64]
  iSplitL []
  · iPureIntro
    rw [hr0]
    exact hlt a1 a2 hwrap
  iSplitL []
  · iPureIntro
  iIntros %retVals %hretEq
  iModIntro
  iFrame
  iPureIntro
  exact hretEq.trans hr0

/-- `readAtom` satisfies `frcStdinReadSpec rem 48` given `syscall_cp` and `MuslRust.syscallRetOkSpec`. -/
theorem frc_read_atom_ok_of_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rem : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded readAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (VerifiedLibraries.Musl.sccpReadSpec rem))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id) ctx (frcStdinReadSpec rem 48) :=
  syscallRw_atom_ok readAtom 0x3f#16 0#32
    (fun buf cnt => cnt < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT))
    (fun buf cnt => cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)
    (fun buf cnt => ptsToUninit buf cnt.toNat ∗ stdinStream rem)
    (fun buf cnt =>
      let n := min cnt.toNat MAX_RW_COUNT
      let chunk := rem.take n
      ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
      stdinStream (rem.drop n))
    (fun cnt => BitVec.ofNat 64 (rem.take (min cnt.toNat MAX_RW_COUNT)).length)
    hcode rfl readAtom_decompiled (by decide) hcp hret hven_cp hven_ret
    (fun _ _ h => h.2)
    (fun _ _ h => ofNat_le_lt_syscallErrThreshold (by rw [List.length_take]; omega) h.1)

/-- `writeAtom` satisfies `frcStdoutWriteSpec dq bs outBytes 48` given `syscall_cp` and
    `MuslRust.syscallRetOkSpec`. -/
theorem frc_write_atom_ok_of_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (VerifiedLibraries.Musl.sccpWriteSpec dq bs outBytes))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id) ctx (frcStdoutWriteSpec dq bs outBytes 48) :=
  syscallRw_atom_ok writeAtom 0x40#16 1#32
    (fun buf cnt => cnt.toNat = bs.length ∧
      cnt < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (bs = [] → buf.toNat ≤ USER_VA_LIMIT))
    (fun buf cnt => cnt.toNat = bs.length ∧ (bs = [] → buf.toNat ≤ USER_VA_LIMIT))
    (fun buf _ => ptsTo buf dq bs ∗ stdoutStream outBytes)
    (fun buf _ => ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take (min bs.length MAX_RW_COUNT)))
    (fun _ => BitVec.ofNat 64 (min bs.length MAX_RW_COUNT))
    hcode rfl writeAtom_decompiled (by decide) hcp hret hven_cp hven_ret
    (fun _ _ h => ⟨h.1, h.2.2⟩)
    (fun _ _ h => ofNat_le_lt_syscallErrThreshold (by omega) h.2.1)

/-! ## 3. `FrcStdioPlacement`, `FrcStdioCtx`, `@[fn_spec]`, & `FrcStdioIface` -/

/-- Pure symbol-resolution, weak-binding, and veneer-absence side conditions for `read` and `write`
    in `libfrc_cli_runtime.a`. Every field defaults to `by decide`. -/
structure FrcStdioPlacement (pl : LinkPlacement) : Prop where
  sym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  ven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x24 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x2c = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x24 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x2c = none := by decide

/-- Persistent loaded-code context for `FrcCli`'s `read` and `write` wrappers. -/
@[expose] def FrcStdioCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentFrcStdioCtx (pl : LinkPlacement) :
    SepPersistent (FrcStdioCtx pl) := by
  unfold FrcStdioCtx
  infer_instance

private theorem stdioCtx_entails_cp (pl : LinkPlacement) :
    FrcStdioCtx pl ⊢
      CodeAtomLoaded VerifiedLibraries.Musl.syscall_cpAtom pl ∗
      CodeAtomLoaded VerifiedLibraries.Musl.syscall_cp_cAtom pl := by
  have h1 : syscall_cpAtom = VerifiedLibraries.Musl.syscall_cpAtom := rfl
  have h2 : syscall_cp_cAtom = VerifiedLibraries.Musl.syscall_cp_cAtom := rfl
  unfold FrcStdioCtx
  rw [h1, h2]
  iStart
  iFrame

private theorem stdioCtx_entails_ret (pl : LinkPlacement) :
    FrcStdioCtx pl ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl := by
  have h : syscall_retAtom = VerifiedLibraries.MuslRust.syscall_retAtom := rfl
  unfold FrcStdioCtx
  rw [h]
  iStart
  iFrame

@[fn_spec "read"]
theorem frc_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8)) (hpl : FrcStdioPlacement pl) :
    AbiCallOk onExit (pl.symAddr "read") (FrcStdioCtx pl) (frcStdinReadSpec rem 48) := by
  rw [hpl.sym_read]
  refine frc_read_atom_ok_of_ret rem
    (by unfold FrcStdioCtx; iStart; iFrame)
    (AbiCallOk.mono_ctx (stdioCtx_entails_cp pl)
      (VerifiedLibraries.Musl.syscall_cp_read_sym_ok rem
        hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.ven_cp_c))
    (AbiCallOk.mono_ctx (stdioCtx_entails_ret pl)
      (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hpl.sym_ret))
    hpl.ven_read_cp hpl.ven_read_ret

@[fn_spec "write"]
theorem frc_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) (hpl : FrcStdioPlacement pl) :
    AbiCallOk onExit (pl.symAddr "write") (FrcStdioCtx pl)
      (frcStdoutWriteSpec dq bs outBytes 48) := by
  rw [hpl.sym_write]
  refine frc_write_atom_ok_of_ret dq bs outBytes
    (by unfold FrcStdioCtx; iStart; iFrame)
    (AbiCallOk.mono_ctx (stdioCtx_entails_cp pl)
      (VerifiedLibraries.Musl.syscall_cp_write_sym_ok dq bs outBytes
        hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.ven_cp_c))
    (AbiCallOk.mono_ctx (stdioCtx_entails_ret pl)
      (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hpl.sym_ret))
    hpl.ven_write_cp hpl.ven_write_ret

/-- Existential standard-stream I/O interface consumed by `frc_read_all`, `frc_write_all`, and `main`. -/
structure FrcStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  readStackNeed : Nat := 48
  writeStackNeed : Nat := 48
  readStackNeed_le : readStackNeed ≤ 256
  writeStackNeed_le : writeStackNeed ≤ 256
  read_ok : ∀ rem : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "read") Ctx (frcStdinReadSpec rem readStackNeed)
  write_ok : ∀ (dq : Dfrac) (bs outBytes : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "write") Ctx (frcStdoutWriteSpec dq bs outBytes writeStackNeed)

attribute [instance] FrcStdioIface.isPers

/-- Instantiate `FrcStdioIface onExit pl` (`readStackNeed = 48`, `writeStackNeed = 48`). -/
@[expose] def frcStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) : FrcStdioIface onExit pl where
  Ctx := FrcStdioCtx pl
  readStackNeed := 48
  writeStackNeed := 48
  readStackNeed_le := by decide
  writeStackNeed_le := by decide
  read_ok rem := frc_read_sym_ok rem hpl
  write_ok dq bs outBytes := frc_write_sym_ok dq bs outBytes hpl

@[simp] theorem frcStdioIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).Ctx = FrcStdioCtx pl := rfl

@[simp] theorem frcStdioIface_readStackNeed (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).readStackNeed = 48 := rfl

@[simp] theorem frcStdioIface_writeStackNeed (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).writeStackNeed = 48 := rfl

end VerifiedLibraries.FrcCli

end
