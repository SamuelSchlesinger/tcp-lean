/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Canonical `__rust_begin_short_backtrace` Contract & Proof (`VerifiedLibraries.RustStd.Proofs.Rt.ShortBacktrace`)

Verifies the canonical 20-byte, relocation-free AArch64 body emitted by `rustc` for any
monomorphized `std::sys::backtrace::__rust_begin_short_backtrace::<fn() -> T, T>`:
```text
  0x00: stp x29, x30, [sp, #-16]!
  0x04: mov x29, sp
  0x08: blr x0
  0x0c: ldp x29, x30, [sp], #16
  0x10: ret
```
Exports:
- `shortBacktraceBytes` — canonical 20-byte machine-code sequence,
- `exitCodeFnSpec` & `shortBacktraceExitCodeSpec` — relational `fn() -> ExitCode` (`u8` in `w0`)
  contracts,
- `shortBacktraceFnSpec` & `shortBacktraceSpec` — general return-value (`x0 : BitVec 64`)
  contracts,
- `shortBacktrace_abi_ok` & `shortBacktrace_exitCode_abi_ok` — generic proofs discharged for any
  `atom : CodeAtom` whose `atom.bytes = shortBacktraceBytes`, `atom.relocs = []`, and
  `Nat.max atom.align 4 % 4 = 0`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Canonical 20-Byte Machine Code & ABI Contracts -/

/-- Canonical 20-byte `__rust_begin_short_backtrace` body
    (`stp x29, x30, [sp, #-16]!; mov x29, sp; blr x0; ldp x29, x30, [sp], #16; ret`). -/
@[expose] def shortBacktraceBytes : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8,
   0xfd#8, 0x03#8, 0x00#8, 0x91#8,
   0x00#8, 0x00#8, 0x3f#8, 0xd6#8,
   0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

/-- Relational AAPCS64 contract for a zero-argument callback returning a value in `x0`. -/
@[expose] def shortBacktraceFnSpec (fnStack : Nat) (fnPre : SepProp)
    (fnPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := fnStack
  pre := fun _ => fnPre
  post := fun _ rb' => fnPost rb'.x0

#derive_abi_frames shortBacktraceFnSpec

/-- Relational AAPCS64 contract for `__rust_begin_short_backtrace(f: fn() -> T) -> T`
    returning its result in `x0`. -/
@[expose] def shortBacktraceSpec (fnAddr : BitVec 64) (fnStack : Nat)
    (fnPre : SepProp) (fnPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 16 + fnStack
  pre := fun rb => ⌜rb.x0 = fnAddr⌝ ∗ fnPre
  post := fun _ rb' => fnPost rb'.x0

#derive_abi_frames shortBacktraceSpec

/-- Relational AAPCS64 contract for zero-argument `fn() -> ExitCode` (`u8` in `w0` low byte). -/
@[expose] def exitCodeFnSpec (fnStack : Nat) (fnPre : SepProp)
    (fnPost : BitVec 8 → SepProp) : AbiSpec where
  stackNeed := fnStack
  pre := fun _ => fnPre
  post := fun _ rb' => ∃ₛ (retByte : BitVec 8), ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost retByte

#derive_abi_frames exitCodeFnSpec

/-- Relational AAPCS64 contract for `__rust_begin_short_backtrace(f: fn() -> ExitCode) -> ExitCode`. -/
@[expose] def shortBacktraceExitCodeSpec (fnAddr : BitVec 64) (fnStack : Nat)
    (fnPre : SepProp) (fnPost : BitVec 8 → SepProp) : AbiSpec where
  stackNeed := 16 + fnStack
  pre := fun rb => ⌜rb.x0 = fnAddr⌝ ∗ fnPre
  post := fun _ rb' => ∃ₛ (retByte : BitVec 8), ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost retByte

#derive_abi_frames shortBacktraceExitCodeSpec

/-! ## 2. Canonical-Bytes Verification -/

private def canonicalShortBacktraceAtom : CodeAtom :=
  { id := ⟨"_short_backtrace", 0⟩, align := 4, bytes := shortBacktraceBytes, relocs := [] }

private def canonicalPlacement (pl : LinkPlacement) (id : AtomId) : LinkPlacement :=
  { pl with
    atomAddr := fun i =>
      if i == canonicalShortBacktraceAtom.id then pl.atomAddr id else pl.atomAddr i }

private theorem codeAtomRealizesSlice_canonical {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = shortBacktraceBytes)
    (hrelocs : atom.relocs = [])
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    codeAtomRealizesSlice canonicalShortBacktraceAtom (canonicalPlacement pl atom.id) slice = true := by
  rcases atom with ⟨atomId, debugName, align, bytes, relocs⟩
  dsimp only at hbytes hrelocs halign
  subst hbytes
  subst hrelocs
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only [canonicalShortBacktraceAtom, canonicalPlacement] at hreal ⊢
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hreal ⊢
  rcases hreal with ⟨⟨⟨⟨⟨hlen4, hslen⟩, hbase_al⟩, hbnd⟩, hrel⟩, hwords⟩
  refine ⟨⟨⟨⟨⟨hlen4, hslen⟩, ?_⟩, hbnd⟩, hrel⟩, hwords⟩
  have h4 : 4 ∣ Nat.max align 4 := Nat.dvd_of_mod_eq_zero halign
  have hd : Nat.max align 4 ∣ (pl.atomAddr atomId).toNat := Nat.dvd_of_mod_eq_zero hbase_al
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h4 hd)

private theorem codeAtomLoaded_canonical {atom : CodeAtom} {pl : LinkPlacement}
    (hbytes : atom.bytes = shortBacktraceBytes)
    (hrelocs : atom.relocs = [])
    (halign : Nat.max atom.align 4 % 4 = 0) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded canonicalShortBacktraceAtom (canonicalPlacement pl atom.id) := by
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have haddr : (canonicalPlacement pl atom.id).atomAddr canonicalShortBacktraceAtom.id =
      pl.atomAddr atom.id := by
    simp [canonicalPlacement]
  rw [haddr]
  exact pure_sepConj_intro_left (codeAtomRealizesSlice_canonical hbytes hrelocs halign hreal)
    Entails.rfl

private theorem sp_sub16_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbnd : 16 ≤ sp.toNat) :
    (sp - 16#64).toNat % 16 = 0 := by
  have hle : (16#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by simpa using hbnd)
  rw [BitVec.toNat_sub_of_le hle]
  change (sp.toNat - 16) % 16 = 0
  omega

/-- Generic verification of any canonical 20-byte `__rust_begin_short_backtrace` atom
    (`atom.bytes = shortBacktraceBytes`, `atom.relocs = []`) for any return-value postcondition
    on `x0`. -/
theorem shortBacktrace_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {fnAddr : BitVec 64} {fnStack : Nat}
    {fnPre : SepProp} {fnPost : BitVec 64 → SepProp}
    (hbytes : atom.bytes = shortBacktraceBytes := by decide)
    (hrelocs : atom.relocs = [] := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (shortBacktraceFnSpec fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (shortBacktraceSpec fnAddr fnStack fnPre fnPost) := by
  let pl' := canonicalPlacement pl atom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr canonicalShortBacktraceAtom.id := by
    simp [pl', canonicalPlacement]
  have hcanon : ctx ⊢ CodeAtomLoaded canonicalShortBacktraceAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_canonical hbytes hrelocs halign)
  rw [haddr]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [shortBacktraceSpec]
  apply Reaches.assert_pure (φ := rb.x0 = fnAddr) (by sep_frame)
  intro hx0
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcanon
  sym_stack_alloc 16
  rw [show 16 + fnStack - 16 = fnStack by omega]
  have hsp' : (rb.sp - 16#64).toNat % 16 = 0 := sp_sub16_mod16 hsp (by assumption)
  -- Step +0x00 (`stp x29, x30, [sp, #-16]!`) and +0x04 (`mov x29, sp`)
  norm_regs
  sym_steps 2
  sym_bind_regs rb1
  -- Step +0x08 (`blr x0`) via `step_atom_blr_frameX30`
  have hret_pc :
      (pl'.atomAddr canonicalShortBacktraceAtom.id + 8#64) + 4#64 =
        pl'.atomAddr canonicalShortBacktraceAtom.id + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 16#64) fnStack ∗
      (shortBacktraceFnSpec fnStack fnPre fnPost).pre rb1 ∗
      (CodeAtomLoaded canonicalShortBacktraceAtom pl' ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30)))
    (by dsimp only [shortBacktraceFnSpec]; sep_frame) ?_
  refine step_atom_blr_frameX30 (atom := canonicalShortBacktraceAtom) (pl := pl')
    (off := 8) (rn := .x0)
    (shortBacktraceFnSpec_frameX30 fnStack fnPre fnPost)
    hcanon (by decide) (by decide) (by decide) (by decide) (by decide)
    (by dsimp [rb1, MachineRegs.readReg64]; exact hx0) hsp' (Nat.le_refl _) hfn ?_
  intro rb_ret hcs
  rw [hret_pc]
  dsimp only [shortBacktraceFnSpec]
  have hreg_norm : regsOwn rb_ret =
      regsOwn { rb_ret with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } := by
    have h1 := CalleeSavedPreserved.sp_eq hcs
    have h2 := CalleeSavedPreserved.x29_eq hcs
    dsimp only [rb1] at h1 h2
    congr 1; cases rb_ret; simp_all
  rw [hreg_norm]
  -- Step +0x0c (`ldp x29, x30, [sp], #16`) and +0x10 (`ret`)
  sym_steps
  sym_stack_free
  rw [show fnStack + 16 = 16 + fnStack by omega]
  sym_ret

/-- Specialization of `shortBacktrace_abi_ok` to `fn() -> ExitCode` (`u8` in `w0` low byte). -/
theorem shortBacktrace_exitCode_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {fnAddr : BitVec 64} {fnStack : Nat}
    {fnPre : SepProp} {fnPost : BitVec 8 → SepProp}
    (hbytes : atom.bytes = shortBacktraceBytes := by decide)
    (hrelocs : atom.relocs = [] := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (shortBacktraceExitCodeSpec fnAddr fnStack fnPre fnPost) :=
  shortBacktrace_abi_ok
    (fnPost := fun x0 => ∃ₛ (retByte : BitVec 8), ⌜x0.truncate 8 = retByte⌝ ∗ fnPost retByte)
    hbytes hrelocs halign hcode hfn

end VerifiedLibraries.RustStd

end
