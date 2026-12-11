/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.InitDummy
public import VerifiedLibraries.Musl.Proofs.ExitFini
public import VerifiedLibraries.Musl.Proofs.UnderExit

/-!
# Musl `exit` Proof (`VerifiedLibraries.Musl.Proofs.Exit`)

Verifies `exitAtom` (`exit(status)`: `stp x30, x19, [sp, #-0x10]!; mov w19, w0;
bl __funcs_on_exit; bl __libc_exit_fini; bl __stdio_exit; mov w0, w19; bl _Exit`) with
`stackNeed := 48` (`16`-byte frame + `32` bytes for `__libc_exit_fini`), establishing both:
- `exit_reaches`: direct `Reaches` theorem for arbitrary continuations `post`, and
- `@[fn_spec "exit"] exit_sym_ok`: non-returning `AbiCallOk` contract (`exitSpec`,
  `post := fun _ _ => ⌜False⌝`) so callers such as `libc_start_main_stage2` (`bl exit`) can invoke
  `sym_call` directly.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code and GOT context required by `exitAtom` and its callees
    (`__funcs_on_exit`, `__libc_exit_fini`, `_fini`, `__stdio_exit`, `_Exit`). -/
def exitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  libcExitFiniCtx pl

instance instSepPersistentExitCtx (pl : LinkPlacement) :
    SepPersistent (exitCtx pl) := by
  unfold exitCtx
  infer_instance

theorem exitCtx_code_exit (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded exitAtom pl :=
  sepConj_elim_left _ _

theorem exitCtx_code_under_exit (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded exit_exitAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem exitCtx_fini_ctx (pl : LinkPlacement) :
    exitCtx pl ⊢ libcExitFiniCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

theorem exitCtx_code_funcs (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded funcs_on_exitAtom pl :=
  Entails.trans (exitCtx_fini_ctx pl)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))

/-- Non-returning AAPCS64 contract for `exit(status)`: requires `48` bytes of downward stack space
    (`16` for `exit`'s frame + `32` for `__libc_exit_fini`), consumes the output streams and
    filesystem state together with the pure `onExit` obligation for `(rb.x0.truncate 32).signExtend 64`,
    and establishes `post := fun _ _ => ⌜False⌝`. -/
def exitSpec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dq entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames exitSpec

private theorem exit_reaches_exact {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hcode_exit : ctx ⊢ CodeAtomLoaded exitAtom pl)
    (hcode_funcs : ctx ⊢ CodeAtomLoaded funcs_on_exitAtom pl)
    (hctx_fini : ctx ⊢ libcExitFiniCtx pl)
    (hcode_under : ctx ⊢ CodeAtomLoaded exit_exitAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗ R)
      post := by
  sym_stack_alloc 16
  sym_steps
  sym_call (funcs_on_exit_sym_ok hfuncs)
  sym_call (libc_exit_fini_sym_ok hexit_fini hfini hndef_fini hven_fini hempty)
  sym_call (stdio_exit_sym_ok hstdio)
  sym_steps
  have hexit0 : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)).truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs } := by
    simpa using hexit
  sym_call (under_exit_sym_ok outBytes errBytes dq entries hunder_exit)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
  exact Reaches.pure_left False.elim

/-- `exitAtom` (`exit`) runs `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, and `_Exit`,
    terminating via `SYS_exit_group` with exit code `(rb.x0.truncate 32).signExtend 64` and
    establishing `Reaches` for any `post`. -/
theorem exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ exitCtx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 48 ≤ cap)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗ R)
      post := by
  have hlift :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗
        ((⌜cap ≤ rb.sp.toNat⌝ ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) (cap - 48)) ∗ R)) := by
    rw [stackBelow_split_bottom hcap]
    sep_perm
  refine Reaches.mono_pre hlift ?_
  exact exit_reaches_exact
    (Entails.trans hctx (exitCtx_code_exit pl))
    (Entails.trans hctx (exitCtx_code_funcs pl))
    (Entails.trans hctx (exitCtx_fini_ctx pl))
    (Entails.trans hctx (exitCtx_code_under_exit pl))
    hsp hfuncs hndef_funcs hven_funcs
    hexit_fini hndef_exit_fini hven_exit_fini hfini hndef_fini hven_fini hempty
    hstdio hndef_stdio hven_stdio hunder_exit hven_under_exit hexit

/-- `exitAtom` satisfies the non-returning `exitSpec` (`stackNeed := 48`). -/
theorem exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr exitAtom.id)
      (exitCtx pl)
      (exitSpec onExit outBytes errBytes dq entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [exitSpec]
  have hperm :
      (exitCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (exitCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗ emp)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  exact exit_reaches Entails.rfl hsp (Nat.le_refl 48)
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit hexit

@[fn_spec "exit"]
theorem exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "exit")
      (exitCtx pl)
      (exitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact exit_atom_ok onExit pl outBytes errBytes dq entries
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit

end VerifiedLibraries.Musl

end
