/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Abort

/-!
# Rust `libpanic_abort` & `std::process::abort` Termination Chain (`PanicAbort`)

Verifies the `rustc 1.98.1` `aarch64-unknown-linux-musl` panic/abort wrapper chain (`D1.A`):
- `abort_internal` (`rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom`, `12` B, `+16` B stack -> `bl abort`),
- `std::process::abort` (`@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std7process5abort"]`, `12` B, `+16` B stack -> `bl abort_internal`),
- `__rust_abort` (`@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort"]`, `12` B, `+16` B stack -> `bl std::process::abort`),
- `__rust_start_panic` (`@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic"]` in `panic_abort`, `12` B, `+16` B stack -> `bl __rust_abort`),
- `rust_panic` (`@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc10rust_panic"]`, `64` B, `+48` B stack -> `bl __rust_start_panic`).

Exports both dependency-parameterized `divergeSpec` lemmas (parameterized over any non-returning
`abort` contract) and concrete `.Signaled 6#7` (`exitCode = 134#64, signal = some 6`) contracts
composed with `MuslRust`'s `abort()` / `raise(SIGABRT)` chain.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

abbrev abortInternalAtom : CodeAtom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom

abbrev stdProcessAbortAtom : CodeAtom :=
  rNvNtCsiKaSbYLw9fL_3std7process5abortAtom

abbrev rustAbortAtom : CodeAtom :=
  rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom

abbrev rustStartPanicAtom : CodeAtom :=
  rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom

abbrev rustPanicAtom : CodeAtom :=
  rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom

/-- Non-returning `AbiSpec` (`post := fun _ _ => ⌜False⌝`) with register-independent precondition `P`. -/
def divergeSpec (stackNeed : Nat) (P : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun _ => P
  post := fun _ _ => ⌜False⌝

#derive_abi_frames divergeSpec

/-- Spatial + pure precondition shared by `abortSpec` and the `RustStd` abort/panic chain. -/
def sigabrtAbortPre (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : SepProp :=
  ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧
    (mask &&& SIGABRT_BIT) = 0#64 ∧
    (∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
  tpidrOwn .discarded tp ∗
  ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
  sigActionsOwn acts ∗
  sigMaskOwn mask ∗
  sigPendingOwn 0#64 ∗
  stdoutStream outBytes ∗
  stderrStream errBytes ∗
  fsEntries dqFs entries

theorem abortSpec_eq_divergeSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries =
      divergeSpec 256 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  rfl

/-- AAPCS64 contract for `std::sys::pal::unix::abort_internal` (`stackNeed := 272`). -/
def abortInternalSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec :=
  divergeSpec 272 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-- AAPCS64 contract for `std::process::abort` (`stackNeed := 288`). -/
def stdProcessAbortSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec :=
  divergeSpec 288 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-- AAPCS64 contract for `__rustc::__rust_abort` (`stackNeed := 304`). -/
def rustAbortSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec :=
  divergeSpec 304 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-- AAPCS64 contract for `__rustc::__rust_start_panic` (`libpanic_abort`, `stackNeed := 320`). -/
def rustStartPanicSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec :=
  divergeSpec 320 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-- AAPCS64 contract for `__rustc::rust_panic` (`stackNeed := 368`). -/
def rustPanicSpec (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : AbiSpec :=
  divergeSpec 368 (sigabrtAbortPre onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-! ## 1. Dependency-Parameterized Proofs (`*_ok_of_callee`) -/

theorem abort_internal_ok_of_abort (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (s : Nat) (P : SepProp)
    (hven : pl.veneerAt abortInternalAtom.id 0x08 = none)
    (habort : AbiCallOk onExit (pl.symAddr "abort") calleeCtx (divergeSpec s P)) :
    AbiCallOk onExit (pl.atomAddr abortInternalAtom.id)
      (CodeAtomLoaded abortInternalAtom pl ∗ calleeCtx)
      (divergeSpec (16 + s) P) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 16
  sym_steps 2
  norm_regs
  have hcall : AbiCallOk onExit (pl.symAddr "abort")
      (CodeAtomLoaded abortInternalAtom pl ∗ calleeCtx) (divergeSpec s P) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) habort
  sym_call hcall
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

theorem std_process_abort_ok_of_internal (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (s : Nat) (P : SepProp)
    (hven : pl.veneerAt stdProcessAbortAtom.id 0x08 = none)
    (hint : AbiCallOk onExit (pl.atomAddr abortInternalAtom.id) calleeCtx (divergeSpec s P)) :
    AbiCallOk onExit (pl.atomAddr stdProcessAbortAtom.id)
      (CodeAtomLoaded stdProcessAbortAtom pl ∗ calleeCtx)
      (divergeSpec (16 + s) P) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 16
  sym_steps 2
  norm_regs
  have hcall : AbiCallOk onExit
      (pl.callTarget stdProcessAbortAtom.id 0x08 (.atom abortInternalAtom.id 0))
      (CodeAtomLoaded stdProcessAbortAtom pl ∗ calleeCtx) (divergeSpec s P) := by
    rw [show pl.callTarget stdProcessAbortAtom.id 0x08 (.atom abortInternalAtom.id 0) =
        pl.atomAddr abortInternalAtom.id by
      simp [LinkPlacement.callTarget, LinkPlacement.targetBase, hven]]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) hint
  sym_call hcall
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

theorem rust_abort_ok_of_process_abort (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (s : Nat) (P : SepProp)
    (hven : pl.veneerAt rustAbortAtom.id 0x08 = none)
    (hproc : AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort")
      calleeCtx (divergeSpec s P)) :
    AbiCallOk onExit (pl.atomAddr rustAbortAtom.id)
      (CodeAtomLoaded rustAbortAtom pl ∗ calleeCtx)
      (divergeSpec (16 + s) P) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 16
  sym_steps 2
  norm_regs
  have hcall : AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort")
      (CodeAtomLoaded rustAbortAtom pl ∗ calleeCtx) (divergeSpec s P) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) hproc
  sym_call hcall
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

theorem rust_start_panic_ok_of_rust_abort (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (s : Nat) (P : SepProp)
    (hven : pl.veneerAt rustStartPanicAtom.id 0x08 = none)
    (hrust : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort")
      calleeCtx (divergeSpec s P)) :
    AbiCallOk onExit (pl.atomAddr rustStartPanicAtom.id)
      (CodeAtomLoaded rustStartPanicAtom pl ∗ calleeCtx)
      (divergeSpec (16 + s) P) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 16
  sym_steps 2
  norm_regs
  have hcall : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort")
      (CodeAtomLoaded rustStartPanicAtom pl ∗ calleeCtx) (divergeSpec s P) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) hrust
  sym_call hcall
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

theorem rust_panic_ok_of_start_panic (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (s : Nat) (P : SepProp)
    (hven : pl.veneerAt rustPanicAtom.id 0x0c = none)
    (hstart : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic")
      calleeCtx (divergeSpec s P)) :
    AbiCallOk onExit (pl.atomAddr rustPanicAtom.id)
      (CodeAtomLoaded rustPanicAtom pl ∗ calleeCtx)
      (divergeSpec (48 + s) P) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 48
  sym_steps 3
  norm_regs
  have hcall : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic")
      (CodeAtomLoaded rustPanicAtom pl ∗ calleeCtx) (divergeSpec s P) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) hstart
  sym_call hcall
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

/-! ## 2. Additive Placement & Context Bundles (`MuslRust` + `RustStd` `.Signaled 6#7` Chain) -/

/-- Additive placement bundle for `RustStd`'s `abort_internal` / `std::process::abort` /
    `__rust_abort` / `__rust_start_panic` / `rust_panic` chain composed with `MuslRustAbortPlacement`.
    Every field defaults to `by decide` so concrete linked ELF images discharge it via `{}`. -/
structure RustStdPanicAbortLinked (pl : LinkPlacement) : Prop extends MuslRustAbortPlacement pl where
  sym_process_abort :
    pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort" =
      pl.atomAddr stdProcessAbortAtom.id := by decide
  sym_rust_abort :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort" =
      pl.atomAddr rustAbortAtom.id := by decide
  sym_start_panic :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic" =
      pl.atomAddr rustStartPanicAtom.id := by decide
  sym_rust_panic :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc10rust_panic" =
      pl.atomAddr rustPanicAtom.id := by decide
  ven_abort_internal : pl.veneerAt abortInternalAtom.id 0x08 = none := by decide
  ven_process_abort : pl.veneerAt stdProcessAbortAtom.id 0x08 = none := by decide
  ven_rust_abort : pl.veneerAt rustAbortAtom.id 0x08 = none := by decide
  ven_start_panic : pl.veneerAt rustStartPanicAtom.id 0x08 = none := by decide
  ven_rust_panic : pl.veneerAt rustPanicAtom.id 0x0c = none := by decide

/-- Persistent code/rodata context for `abort_internal` + `MuslRustAbortCtx`. -/
abbrev abortInternalCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded abortInternalAtom pl ∗ MuslRustAbortCtx pl

instance instSepPersistentAbortInternalCodeCtx (pl : LinkPlacement) :
    SepPersistent (abortInternalCodeCtx pl) := by
  unfold abortInternalCodeCtx; infer_instance

/-- Persistent code/rodata context for `std::process::abort` through musl `abort()`. -/
abbrev stdProcessAbortCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdProcessAbortAtom pl ∗ abortInternalCodeCtx pl

instance instSepPersistentStdProcessAbortCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdProcessAbortCodeCtx pl) := by
  unfold stdProcessAbortCodeCtx; infer_instance

/-- Persistent code/rodata context for `__rust_abort` through musl `abort()`. -/
abbrev rustAbortCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustAbortAtom pl ∗ stdProcessAbortCodeCtx pl

instance instSepPersistentRustAbortCodeCtx (pl : LinkPlacement) :
    SepPersistent (rustAbortCodeCtx pl) := by
  unfold rustAbortCodeCtx; infer_instance

/-- Persistent code/rodata context for `__rust_start_panic` through musl `abort()`. -/
abbrev rustStartPanicCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustStartPanicAtom pl ∗ rustAbortCodeCtx pl

instance instSepPersistentRustStartPanicCodeCtx (pl : LinkPlacement) :
    SepPersistent (rustStartPanicCodeCtx pl) := by
  unfold rustStartPanicCodeCtx; infer_instance

/-- Full persistent code/rodata context for `rust_panic` through musl `abort()`. -/
abbrev RustStdPanicAbortCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustPanicAtom pl ∗ rustStartPanicCodeCtx pl

instance instSepPersistentRustStdPanicAbortCtx (pl : LinkPlacement) :
    SepPersistent (RustStdPanicAbortCtx pl) := by
  unfold RustStdPanicAbortCtx; infer_instance

theorem abort_internal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hlk : RustStdPanicAbortLinked pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr abortInternalAtom.id)
      (abortInternalCodeCtx pl)
      (abortInternalSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  have habort := muslRust_abort_ok (onExit := onExit) hlk.toMuslRustAbortPlacement Entails.rfl
    tp dqTid dqFs acts mask outBytes errBytes entries
  rw [abortSpec_eq_divergeSpec] at habort
  exact abort_internal_ok_of_abort onExit pl (MuslRustAbortCtx pl) 256 _ hlk.ven_abort_internal habort

@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std7process5abort"]
theorem std_process_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hlk : RustStdPanicAbortLinked pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort")
      (stdProcessAbortCodeCtx pl)
      (stdProcessAbortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hlk.sym_process_abort]
  exact std_process_abort_ok_of_internal onExit pl (abortInternalCodeCtx pl) 272 _
    hlk.ven_process_abort
    (abort_internal_atom_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort"]
theorem rust_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hlk : RustStdPanicAbortLinked pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort")
      (rustAbortCodeCtx pl)
      (rustAbortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hlk.sym_rust_abort]
  exact rust_abort_ok_of_process_abort onExit pl (stdProcessAbortCodeCtx pl) 288 _
    hlk.ven_rust_abort
    (std_process_abort_sym_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic"]
theorem rust_start_panic_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hlk : RustStdPanicAbortLinked pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic")
      (rustStartPanicCodeCtx pl)
      (rustStartPanicSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hlk.sym_start_panic]
  exact rust_start_panic_ok_of_rust_abort onExit pl (rustAbortCodeCtx pl) 304 _
    hlk.ven_start_panic
    (rust_abort_sym_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc10rust_panic"]
theorem rust_panic_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hlk : RustStdPanicAbortLinked pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc10rust_panic")
      (RustStdPanicAbortCtx pl)
      (rustPanicSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hlk.sym_rust_panic]
  exact rust_panic_ok_of_start_panic onExit pl (rustStartPanicCodeCtx pl) 320 _
    hlk.ven_rust_panic
    (rust_start_panic_sym_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

/-- Context-monotonicity helper for `rust_panic` under any `appCtx ⊢ RustStdPanicAbortCtx pl`. -/
theorem rust_panic_ok_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {appCtx : SepProp} (hlk : RustStdPanicAbortLinked pl)
    (hctx : appCtx ⊢ RustStdPanicAbortCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc10rust_panic")
      appCtx
      (rustPanicSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (rust_panic_sym_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

/-- Context-monotonicity helper for `std::process::abort` under any
    `appCtx ⊢ stdProcessAbortCodeCtx pl`. -/
theorem std_process_abort_ok_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {appCtx : SepProp} (hlk : RustStdPanicAbortLinked pl)
    (hctx : appCtx ⊢ stdProcessAbortCodeCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort")
      appCtx
      (stdProcessAbortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (std_process_abort_sym_ok hlk tp dqTid dqFs acts mask outBytes errBytes entries)

end VerifiedLibraries.RustStd
end
