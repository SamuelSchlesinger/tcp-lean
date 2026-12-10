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

/-!
# MuslRust Stdio Shutdown Proofs (`VerifiedLibraries.MuslRust.Proofs.Startup.StdioExit`)

Verifies GCC-compiled musl stdio shutdown routines used by `exit`:
1. `__ofl_lock` (`ofl_lockAtom`): acquires `ofl_lock` via single-threaded `__lock` (`lockNoopSpec`)
   and returns `ofl_head` (`pl.atomAddr ofl_headAtom.id`).
2. `close_file` (`close_fileAtom`):
   - `closeFileNullSpec` (`f == NULL` fast return in 2 instructions, `stackNeed := 0`),
   - `closeFileUntouchedSpec` (`f != NULL` with `lock < 0`, `wpos == wbase`, `rpos == rend`,
     as satisfied by an untouched `__stderr_FILE`, `stackNeed := 32`).
3. `__stdio_exit` / `__stdio_exit_needed` (`stdio_exitAtom`): locks empty `ofl_head == NULL`,
   closes null `*__stdin_used` and `*__stdout_used`, restores its 32-byte frame, and tail-calls
   `close_file` on untouched `*__stderr_used` (`stackNeed := 48`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `__ofl_lock` (`ofl_lockAtom`) -/

/-- Persistent context for `__ofl_lock`: code atom plus persistent `libc.need_locks == 0` byte. -/
def oflLockRustCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ofl_lockAtom pl ∗ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]

instance instSepPersistentOflLockRustCtx (pl : LinkPlacement) :
    SepPersistent (oflLockRustCtx pl) := by unfold oflLockRustCtx; infer_instance

/-- Extract `ptsTo (libcAddr + 3#64) .discarded [0#8]` from `LibcPostInitCtx libcAddr auxvPtr`. -/
theorem libcPostInitCtx_need_locks_zero {libcAddr auxvPtr : BitVec 64} {secureByte : BitVec 8} :
    LibcPostInitCtx libcAddr auxvPtr secureByte ⊢ ptsTo (libcAddr + 3#64) .discarded [0#8] := by
  unfold LibcPostInitCtx
  refine Entails.trans (sepConj_elim_left _ _) ?_
  have hsub := ptsTo_discarded_subslice (base := libcAddr + 2#64)
    (bs := [secureByte, 0#8]) (off := 1) (len := 1) (by simp) (by simp)
  have haddr : (libcAddr + 2#64) + BitVec.ofNat 64 1 = libcAddr + 3#64 := by
    rw [BitVec.add_assoc]; rfl
  simpa [haddr] using hsub

/-- AAPCS64 contract for `__ofl_lock`: returns `&ofl_head` in `x0` (`stackNeed := 16`). -/
def oflLockRustSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = pl.atomAddr ofl_headAtom.id⌝

#derive_abi_frames oflLockRustSpec

theorem ofl_lock_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ oflLockRustCtx pl) (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr ofl_lockAtom.id) ctx (oflLockRustSpec pl) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [oflLockRustSpec]
  have hdup : ctx ⊢ ctx ∗ CodeAtomLoaded ofl_lockAtom pl ∗
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] := by
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hctx
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_stack_alloc 16; sym_steps; sym_call hlock; sym_steps; sym_stack_free; sym_ret

@[fn_spec "__ofl_lock"]
theorem ofl_lock_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hsym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hctx : ctx ⊢ oflLockRustCtx pl) (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx (oflLockRustSpec pl) := by
  rw [hsym]; exact ofl_lock_atom_ok hctx hven_lock hlock

/-! ## 2. `close_file` (`close_fileAtom`): Null & Untouched `FILE` Contracts -/

private theorem reaches_extract_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ ⌜φ⌝ ∗ Q) (hcont : φ → Reaches onExit pc Q post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hsplit <|
    Reaches.assert_pure (sepConj_elim_left _ _) fun hφ =>
      Reaches.mono_pre (sepConj_elim_right _ _) (hcont hφ)

/-- Null-pointer contract for `close_file(NULL)`: immediate 2-instruction return (`stackNeed := 0`). -/
def closeFileNullSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ _ => emp

#derive_abi_frames closeFileNullSpec

theorem close_file_null_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl) :
    AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx closeFileNullSpec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [closeFileNullSpec]
  have hdup : ctx ⊢ ctx ∗ CodeAtomLoaded close_fileAtom pl := by
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hcode
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  apply reaches_extract_pure (φ := rb.x0 = 0#64)
    (Q := (ctx ∗ CodeAtomLoaded close_fileAtom pl) ∗ regsOwn rb ∗ StackBelow rb.sp 0)
    (by sep_cancel)
  intro hx0; sym_branch hbr
  · sym_ret
  · exfalso; simp [hx0] at hbr

/-- Byte-slice invariant for an untouched musl `FILE` struct (such as initial `__stderr_FILE`). -/
def UntouchedFileBytes (fileBs : List (BitVec 8)) : Prop :=
  fileBs.length = 232 ∧
  AtomSep.Pure.readSlice fileBs 0x08 16 = List.replicate 16 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x28 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x38 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x8c 4 = [0xff#8, 0xff#8, 0xff#8, 0xff#8]

/-- Contract for `close_file(fPtr)` on a non-null untouched `FILE` (`stackNeed := 32`). -/
def closeFileUntouchedSpec (fPtr : BitVec 64) (dq : Dfrac) (fileBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = fPtr⌝ ∗ ptsTo fPtr dq fileBs
  post := fun _ _ => ptsTo fPtr dq fileBs

#derive_abi_frames closeFileUntouchedSpec

theorem close_file_untouched_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs) :
    AbiCallOk onExit (pl.atomAddr close_fileAtom.id)
      ctx (closeFileUntouchedSpec fPtr dq fileBs) := by
  rcases huntouched with ⟨_hlen, hr08, hr28, hr38, hr8c⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [closeFileUntouchedSpec]
  have hdup : ctx ⊢ ctx ∗ CodeAtomLoaded close_fileAtom pl := by
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hcode
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  apply reaches_extract_pure (φ := rb.x0 = fPtr)
    (Q := (ctx ∗ CodeAtomLoaded close_fileAtom pl) ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
      ptsTo fPtr dq fileBs)
    (by sep_cancel)
  intro hx0; sym_branch hcbz
  · exfalso; rw [hx0] at hcbz; exact hf_ne (beq_iff_eq.mp hcbz)
  · sym_stack_alloc 32; rw [hx0]
    sym_steps 5; rw [hr8c]; sym_branch _htbz
    sym_steps 3; rw [hr28, hr38]; sym_branch _hbeq_w
    sym_steps 2; rw [hr08]; sym_branch _hbeq_r
    sym_steps; sym_stack_free; sym_ret

@[fn_spec "close_file"]
theorem close_file_untouched_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "close_file" = pl.atomAddr close_fileAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs) :
    AbiCallOk onExit (pl.symAddr "close_file")
      ctx (closeFileUntouchedSpec fPtr dq fileBs) := by
  rw [hsym]; exact close_file_untouched_atom_ok hcode hf_ne huntouched

/-! ## 3. `__stdio_exit` / `__stdio_exit_needed` (`stdio_exitAtom`) -/

/-- Persistent context for `__stdio_exit` (`stdio_exitAtom`, `ofl_lockAtom`, `close_fileAtom`,
    and persistent `libc.need_locks == 0`). -/
def stdioExitRustCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  oflLockRustCtx pl

instance instSepPersistentStdioExitRustCtx (pl : LinkPlacement) :
    SepPersistent (stdioExitRustCtx pl) := by
  unfold stdioExitRustCtx
  infer_instance

/-- Writable/read-only stdio globals consumed and preserved by `__stdio_exit` when no files were
    opened beyond untouched `stderr`: empty `ofl_head`, null `__stdin_used` / `__stdout_used`,
    and `__stderr_used` pointing to an untouched `FILE` at `fPtr`. -/
def StdioExitUntouchedGlobals (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
  ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
  ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
  ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
  ptsTo fPtr dqFile fileBs

/-- AAPCS64 contract for `__stdio_exit` / `__stdio_exit_needed` (`stackNeed := 48`). -/
def stdioExitRustSpec (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs
  post := fun _ _ =>
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs

#derive_abi_frames stdioExitRustSpec

theorem stdio_exit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (_hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (_hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (_hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr stdio_exitAtom.id) ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdioExitRustSpec, StdioExitUntouchedGlobals]
  have hcode_self : ctx ⊢ CodeAtomLoaded stdio_exitAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hcode_cf : ctx ⊢ CodeAtomLoaded close_fileAtom pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hofl_ctx : ctx ⊢ oflLockRustCtx pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hofl_call : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx (oflLockRustSpec pl) :=
    ofl_lock_sym_ok hofl_sym hofl_ctx hven_lock hlock
  have hcf_null : AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx closeFileNullSpec :=
    close_file_null_atom_ok hcode_cf
  have hcf_untouched : AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx
      (closeFileUntouchedSpec fPtr dqFile fileBs) :=
    close_file_untouched_atom_ok hcode_cf hf_ne huntouched
  have hdup : ctx ⊢ ctx ∗ CodeAtomLoaded stdio_exitAtom pl := by
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hcode_self
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_stack_alloc 32
  sym_steps
  sym_call hofl_call
  apply reaches_extract_pure
    (φ := rb_ret.x0 = pl.atomAddr ofl_headAtom.id)
    (Q := (ctx ∗ CodeAtomLoaded stdio_exitAtom pl) ∗
      regsOwn
        { rb_ret with
          x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
          x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
          x27 := rb.x27, x28 := rb.x28, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } ∗
      StackBelow (rb.sp - 32#64) 16 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
      ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
      ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
      ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
      ptsTo fPtr dqFile fileBs)
    (by sep_cancel)
  intro hx0_ofl
  rw [hx0_ofl]
  sym_steps 2
  sym_branch _hcbz_ofl
  sym_steps 2
  sym_call hcf_null
  sym_steps 2
  sym_call hcf_null
  sym_steps 4
  sym_stack_free
  sym_call hcf_untouched

@[fn_spec "__stdio_exit"]
theorem stdio_exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr stdio_exitAtom.id)
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  rw [hsym]
  exact stdio_exit_atom_ok hctx hofl_sym hven_ofl hven_lock
    hndef_stdin hven_c1 hndef_stdout hven_c2 hndef_stderr hven_c3 hf_ne huntouched hlock

@[fn_spec "__stdio_exit_needed"]
theorem stdio_exit_needed_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "__stdio_exit_needed" = pl.atomAddr stdio_exitAtom.id)
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit_needed") ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  rw [hsym]
  exact stdio_exit_atom_ok hctx hofl_sym hven_ofl hven_lock
    hndef_stdin hven_c1 hndef_stdout hven_c2 hndef_stderr hven_c3 hf_ne huntouched hlock

/-! ## 4. Unpacking Initial `stderr` Data Atoms (`RWDataAtomInit` → `UntouchedFileBytes`) -/

private def disjointFromAbs64Relocs (atom : ObjDataAtom) (off len : Nat) : Bool :=
  atom.relocs.all fun r => r.kind == .abs64 && decide (off + len ≤ r.offset ∨ r.offset + 8 ≤ off)

private theorem headD_drop_getD (bs : List (BitVec 8)) (cur : Nat) :
    (bs.drop cur).headD 0#8 = bs.getD cur 0#8 := by
  cases h : bs.drop cur with
  | nil =>
    have hge : bs.length ≤ cur := List.drop_eq_nil_iff.mp h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
  | cons x xs =>
    have hlt : cur < bs.length := Classical.byContradiction fun hge => by
      rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at h; cases h
    rw [List.drop_eq_getElem_cons hlt] at h
    injection h with hx _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ← hx]; rfl

private theorem dataAtomRealizesBytes_abs64_byte {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off < r.offset ∨ r.offset + 8 ≤ off)) = true) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      slice.getD off 0#8 = atom.bytes.getD off 0#8
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    cases hrel : relocSiteAt atom.relocs cur with
    | none =>
      rw [hrel] at hloop; dsimp only at hloop
      rw [headD_drop_getD, headD_drop_getD, ← List.drop_add_one_eq_tail_drop,
        ← List.drop_add_one_eq_tail_drop, Bool.and_eq_true, beq_iff_eq] at hloop
      by_cases heq : off = cur
      · subst heq; exact hloop.1
      · exact dataAtomRealizesBytes_abs64_byte hall hdisj fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
    | some r =>
      rw [hrel] at hloop; dsimp only at hloop
      have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
        unfold relocSiteAt at hrel
        exact ⟨List.mem_of_find?_eq_some hrel,
          beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
      have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
      have hd : off < r.offset ∨ r.offset + 8 ≤ off :=
        of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
      rw [hk] at hloop; dsimp only at hloop
      rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
      exact dataAtomRealizesBytes_abs64_byte hall hdisj fuel (cur + 8)
        (by omega) (by omega) hlt hloop.2

private theorem readSlice_eq_of_disjointAbs64 {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hlen_raw : atom.bytes.length = atom.size)
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true) :
    ∀ (len off : Nat), off + len ≤ atom.size → disjointFromAbs64Relocs atom off len = true →
      AtomSep.Pure.readSlice slice off len = AtomSep.Pure.readSlice atom.bytes off len
  | 0, _, _, _ => by simp [AtomSep.Pure.readSlice]
  | k + 1, off, hbnd, hdisj => by
    have hslen := (dataAtomRealizesSlice_bounds hreal).1
    have hbyte_disj : atom.relocs.all (fun r => decide (off < r.offset ∨ r.offset + 8 ≤ off)) = true := by
      rw [List.all_eq_true]; intro r hr
      have hd := List.all_eq_true.mp hdisj r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢; omega
    have hnext_disj : disjointFromAbs64Relocs atom (off + 1) k = true := by
      unfold disjointFromAbs64Relocs at hdisj ⊢; rw [List.all_eq_true]; intro r hr
      have hd := List.all_eq_true.mp hdisj r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢; exact ⟨hd.1, by omega⟩
    unfold dataAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, and_assoc] at hreal
    have hb := dataAtomRealizesBytes_abs64_byte hall hbyte_disj atom.size 0
      (by omega) (by omega) (by omega) (by simpa only [List.drop_zero] using hreal.2.2.2)
    have hslt : off < slice.length := by omega
    have halt : off < atom.bytes.length := by omega
    unfold AtomSep.Pure.readSlice
    rw [List.drop_eq_getElem_cons hslt, List.drop_eq_getElem_cons halt,
      List.take_succ_cons, List.take_succ_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem halt] at hb
    simp only [Option.getD_some] at hb; rw [hb]; congr 1
    exact readSlice_eq_of_disjointAbs64
      (by unfold dataAtomRealizesSlice; simp only [Bool.and_eq_true, and_assoc]; exact hreal)
      hlen_raw hall k (off + 1) (by omega) hnext_disj

/-- Unpack `RWDataAtomInit stderr_stderr_usedAtom pl` into
    `ptsToU64 (pl.atomAddr stderr_stderr_usedAtom.id) .full (pl.symAddr "__stderr_FILE")`. -/
theorem rwDataAtomInit_stderr_used_eq (pl : LinkPlacement) :
    RWDataAtomInit stderr_stderr_usedAtom pl ⊢
      ptsToU64 (pl.atomAddr stderr_stderr_usedAtom.id) .full (pl.symAddr "__stderr_FILE") := by
  unfold RWDataAtomInit ptsToU64; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hlen : slice.length = 8 := (dataAtomRealizesSlice_bounds hreal).1
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hb := hreal.2.2.2
  dsimp [dataAtomRealizesBytes, stderr_stderr_usedAtom, relocSiteAt, List.find?] at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  have hres : pl.resolveTarget (.sym "__stderr_FILE" false) 0 = pl.symAddr "__stderr_FILE" := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [htake, hres] at hb; rw [hb.1.2]; exact Entails.rfl

/-- Unpack `RWDataAtomInit stderr_FILEAtom pl` into an untouched 232-byte `FILE` buffer. -/
theorem rwDataAtomInit_stderr_file_untouched (pl : LinkPlacement) :
    RWDataAtomInit stderr_FILEAtom pl ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        ptsTo (pl.atomAddr stderr_FILEAtom.id) .full fileBs := by
  unfold RWDataAtomInit
  apply sepExists_mono
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hlen : slice.length = 232 := (dataAtomRealizesSlice_bounds hreal).1
  have hraw : stderr_FILEAtom.bytes.length = stderr_FILEAtom.size := rfl
  have hall : stderr_FILEAtom.relocs.all (fun r => r.kind == .abs64) = true := by decide
  have hr08 : AtomSep.Pure.readSlice slice 0x08 16 = List.replicate 16 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 16 0x08 (by decide) (by decide)]; rfl
  have hr28 : AtomSep.Pure.readSlice slice 0x28 8 = List.replicate 8 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 8 0x28 (by decide) (by decide)]; rfl
  have hr38 : AtomSep.Pure.readSlice slice 0x38 8 = List.replicate 8 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 8 0x38 (by decide) (by decide)]; rfl
  have hr8c : AtomSep.Pure.readSlice slice 0x8c 4 = [0xff#8, 0xff#8, 0xff#8, 0xff#8] := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 4 0x8c (by decide) (by decide)]; rfl
  exact pure_sepConj_intro_left ⟨hlen, hr08, hr28, hr38, hr8c⟩ Entails.rfl

end VerifiedLibraries.MuslRust

end
