/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.ExitFini
public import VerifiedLibraries.MuslRust.Proofs.Startup.StdioExit
public import VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit

/-!
# MuslRust `exit` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.Exit`)

Verifies GCC-compiled `exit_exitAtom` (`exit(status)`: 32-byte frame, `bl __funcs_on_exit`,
`bl __libc_exit_fini` [1-entry `.fini_array` + `_fini`], `bl __stdio_exit` [untouched stdio
shutdown], `mov w0, w19`, `bl _Exit` [`SYS_exit_group`]), providing:
- `MuslRustExitPlacement`: `by decide`-defaulted symbol, veneer, and `.fini_array` placement bundle,
- `exit_reaches`: direct `Reaches` theorem for arbitrary continuations `post`, and
- `@[fn_spec "exit"] exit_sym_ok`: non-returning `AbiCallOk` contract (`exitRustSpec`,
  `post := fun _ _ => ⌜False⌝`) consumed by `libc_start_main_stage2`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Pure symbol-resolution, veneer-absence, and 1-entry `.fini_array` bounds for `exit` and its
    teardown callees on `pl : LinkPlacement`. Every field defaults to `by decide`. -/
structure MuslRustExitPlacement (pl : LinkPlacement) : Prop where
  exit_sym : pl.symAddr "exit" = pl.atomAddr exit_exitAtom.id := by decide
  funcs_sym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id := by decide
  ndef_funcs : pl.undefWeak "__funcs_on_exit" = false := by decide
  ven_funcs : pl.veneerAt exit_exitAtom.id 0x10 = none := by decide
  exit_fini_sym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id := by decide
  ndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false := by decide
  ven_exit_fini : pl.veneerAt exit_exitAtom.id 0x14 = none := by decide
  fini_sym : pl.symAddr "_fini" = pl.atomAddr finiAtom.id := by decide
  fall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64 := by decide
  ndef_fini : pl.undefWeak "_fini" = false := by decide
  ven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none := by decide
  fini_array_end :
    pl.symAddr "__fini_array_end" = pl.symAddr "__fini_array_start" + 8#64 := by decide
  fini_array_bound : (pl.symAddr "__fini_array_start").toNat + 8 < 2 ^ 64 := by decide
  stdio_exit_sym : pl.symAddr "__stdio_exit" = pl.atomAddr stdio_exitAtom.id := by decide
  ndef_stdio_exit : pl.undefWeak "__stdio_exit" = false := by decide
  ven_stdio_exit : pl.veneerAt exit_exitAtom.id 0x18 = none := by decide
  ofl_lock_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id := by decide
  ven_ofl_lock : pl.veneerAt stdio_exitAtom.id 0x0c = none := by decide
  ven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none := by decide
  ndef_stdin : pl.undefWeak "__stdin_used" = false := by decide
  ven_close_stdin : pl.veneerAt stdio_exitAtom.id 0x30 = none := by decide
  ndef_stdout : pl.undefWeak "__stdout_used" = false := by decide
  ven_close_stdout : pl.veneerAt stdio_exitAtom.id 0x3c = none := by decide
  ndef_stderr : pl.undefWeak "__stderr_used" = false := by decide
  ven_close_stderr : pl.veneerAt stdio_exitAtom.id 0x50 = none := by decide
  under_exit_sym : pl.symAddr "_Exit" = pl.atomAddr exitAtom.id := by decide
  ven_under_exit : pl.veneerAt exit_exitAtom.id 0x20 = none := by decide

/-- Persistent code, GOT, `.fini_array`, and `libc.need_locks` context required by `exit`. -/
def exitRustCtx (pl : LinkPlacement) (fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  libcExitFiniRustCtx pl (pl.symAddr "__fini_array_start") fnFini0 ∗
  stdioExitRustCtx pl

instance instSepPersistentExitRustCtx (pl : LinkPlacement) (fnFini0 : BitVec 64) :
    SepPersistent (exitRustCtx pl fnFini0) := by
  unfold exitRustCtx; infer_instance

/-- Non-returning AAPCS64 contract for `exit(status)` (`stackNeed := 32 + max (32 + sFini) 48`). -/
def exitRustSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sFini : Nat) (QFini0 : SepProp)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8))
    (outBytes errBytes : List (BitVec 8))
    (dqFs : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 32 + Nat.max (32 + sFini) 48
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    QFini0 ∗
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames exitRustSpec

private theorem exit_reaches_exact {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  have hcode_self : ctx ⊢ CodeAtomLoaded exit_exitAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hcode_funcs : ctx ⊢ CodeAtomLoaded funcs_on_exitAtom pl :=
    Entails.trans hr1 (sepConj_elim_left _ _)
  have hr2 := Entails.trans hr1 (sepConj_elim_right _ _)
  have hcode_uexit : ctx ⊢ CodeAtomLoaded exitAtom pl :=
    Entails.trans hr2 (sepConj_elim_left _ _)
  have hr3 := Entails.trans hr2 (sepConj_elim_right _ _)
  have hfini_ctx : ctx ⊢ libcExitFiniRustCtx pl (pl.symAddr "__fini_array_start") fnFini0 :=
    Entails.trans hr3 (sepConj_elim_left _ _)
  have hstdio_ctx : ctx ⊢ stdioExitRustCtx pl :=
    Entails.trans hr3 (sepConj_elim_right _ _)
  have hcall_fini := libc_exit_fini_sym_ok hpl.exit_fini_sym hfini_ctx
    hpl.fini_sym hpl.fall_fini hpl.ndef_fini hpl.ven_fini rfl hpl.fini_array_end
    hpl.fini_array_bound hs0 hx30_0 hfn0 hpre0 hpost0
  have hcall_stdio := stdio_exit_sym_ok
    (dqOfl := dqOfl) (dqStdin := dqStdin) (dqStdout := dqStdout)
    (dqStderr := dqStderr) (dqFile := dqFile)
    hpl.stdio_exit_sym hstdio_ctx
    hpl.ofl_lock_sym hpl.ven_ofl_lock hpl.ven_lock
    hpl.ndef_stdin hpl.ven_close_stdin hpl.ndef_stdout hpl.ven_close_stdout
    hpl.ndef_stderr hpl.ven_close_stderr hf_ne huntouched hlock
  have _ := hpl.ven_funcs
  have _ := hpl.ndef_funcs
  have _ := hpl.ven_exit_fini
  have _ := hpl.ndef_exit_fini
  have _ := hpl.ven_stdio_exit
  have _ := hpl.ndef_stdio_exit
  have _ := hpl.ven_under_exit
  have hdup : ctx ⊢
      ctx ∗ CodeAtomLoaded exit_exitAtom pl ∗
      CodeAtomLoaded funcs_on_exitAtom pl ∗
      CodeAtomLoaded exitAtom pl := by
    have hsub : ctx ⊢
        CodeAtomLoaded exit_exitAtom pl ∗
        CodeAtomLoaded funcs_on_exitAtom pl ∗
        CodeAtomLoaded exitAtom pl := by
      conv => lhs; rw [pers_dup ctx]
      refine Entails.trans (sepConj_mono hcode_self ?_) Entails.rfl
      conv => lhs; rw [pers_dup ctx]
      exact sepConj_mono hcode_funcs hcode_uexit
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hsub
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_stack_alloc 32
  sym_steps
  sym_call (funcs_on_exit_sym_ok hpl.funcs_sym)
  sym_call hcall_fini
  sym_call hcall_stdio
  sym_steps
  have hexit0 : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)).truncate 32).signExtend 64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs } := by
    simpa using hexit
  sym_call (under_exit_sym_ok outBytes errBytes dqFs entries hpl.under_exit_sym)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?hpre (Reaches.pure_left False.elim)
  case hpre => sep_cancel

/-- `exit_exitAtom` (`exit`) runs `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, and
    `_Exit`, terminating with exit code `(rb.x0.truncate 32).signExtend 64`. -/
theorem exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 32 + Nat.max (32 + sFini) 48 ≤ cap)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  have hlift :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗
        ((⌜cap ≤ rb.sp.toNat⌝ ∗
            ptsToUninit (rb.sp - BitVec.ofNat 64 cap) (cap - (32 + Nat.max (32 + sFini) 48))) ∗ R)) := by
    rw [stackBelow_split_bottom hcap]
    sep_perm
  refine Reaches.mono_pre hlift ?_
  exact exit_reaches_exact hpl hctx hsp hs0 hx30_0 hfn0 hpre0 hpost0 hf_ne huntouched hlock hexit

/-- `exit_exitAtom` satisfies the non-returning `exitRustSpec`. -/
theorem exit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr exit_exitAtom.id) ctx
      (exitRustSpec onExit pl sFini QFini0 dqOfl dqStdin dqStdout dqStderr dqFile
        fPtr fileBs outBytes errBytes dqFs entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [exitRustSpec]
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
          QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ emp)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  exact exit_reaches hpl hctx hsp (Nat.le_refl _) hs0 hx30_0 hfn0 hpre0 hpost0
    hf_ne huntouched hlock hexit

@[fn_spec "exit"]
theorem exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "exit") ctx
      (exitRustSpec onExit pl sFini QFini0 dqOfl dqStdin dqStdout dqStderr dqFile
        fPtr fileBs outBytes errBytes dqFs entries) := by
  rw [hpl.exit_sym]
  exact exit_atom_ok hpl hctx hs0 hx30_0 hfn0 hpre0 hpost0 hf_ne huntouched hlock

end VerifiedLibraries.MuslRust

end
