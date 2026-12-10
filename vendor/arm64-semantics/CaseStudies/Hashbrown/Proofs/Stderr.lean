/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import CaseStudies.Hashbrown.Proofs.Base

/-!
# `std::io::Stderr::write_all` Verification (`CaseStudies.Hashbrown.Proofs.Stderr`)

Verifies the standard-error write path used by `hashbrown_cli::main` for
`"error: line too long\n"` (`21` B) and `"error: invalid command\n"` (`23` B):

1. Musl `write(2, buf, count)` (`muslStderrWriteSpec`, composing `__syscall_cp_c` /
   `__syscall_cp` via `step_atom_svc_write_stderr_noReloc` with `__syscall_ret`).
2. `<std::sys::stdio::unix::Stderr as std::io::Write>::write_all` (`unixStderrWriteAllAtom`).
3. `<&std::io::Stderr as std::io::Write>::write_all` (`stderrRefWriteAllAtom`), acquiring and
   releasing the uncontended `ReentrantLock<RefCell<StderrRaw>>` in `stderr::INSTANCE`
   (`BssDataAtomInit stderrInstanceDataAtom pl`).
4. `<std::io::Stderr as std::io::Write>::write_all` (`stderrWriteAllAtom`, `@[fn_spec]`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30

/-! ## 1. Static Placement & Persistent Code Context -/

/-- Mangled symbol for `<&std::io::Stderr as std::io::Write>::write_all`. -/
abbrev stderrRefWriteAllSym : String :=
  "_RNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"

/-- Static symbol-to-atom, alignment/bounds, and non-veneer placement invariants for `Stderr`. -/
structure StderrPlacement (pl : LinkPlacement) : Prop where
  sym_stderr_write_all : pl.symAddr stderrWriteAllSym = pl.atomAddr stderrWriteAllAtom.id := by decide
  sym_stderr_ref_write_all :
    pl.symAddr stderrRefWriteAllSym = pl.atomAddr stderrRefWriteAllAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_syscall_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_syscall_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_syscall_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_syscall_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_cas4_acq : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id := by decide
  sym_swp4_rel : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id := by decide
  stderr_align : (pl.atomAddr stderrInstanceDataAtom.id).toNat % 8 = 0 := by decide
  stderr_bound : (pl.atomAddr stderrInstanceDataAtom.id).toNat + 24 ≤ 2 ^ 64 := by decide
  ven_cp_c : pl.veneerAt syscall_cpAtom.id 0x0 = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by decide
  ven_unix_write : pl.veneerAt unixStderrWriteAllAtom.id 0x64 = none := by decide
  ven_ref_cas : pl.veneerAt stderrRefWriteAllAtom.id 0xc4 = none := by decide
  ven_ref_unix : pl.veneerAt stderrRefWriteAllAtom.id 0xf0 = none := by decide
  ven_ref_swp : pl.veneerAt stderrRefWriteAllAtom.id 0x158 = none := by decide
  ven_stderr_ref : pl.veneerAt stderrWriteAllAtom.id 0x14 = none := by decide

/-- Persistent code and GOT context required by `Stderr::write_all`. -/
def StderrCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stderrWriteAllAtom pl ∗
  CodeAtomLoaded stderrRefWriteAllAtom pl ∗
  CodeAtomLoaded unixStderrWriteAllAtom pl ∗
  GotSlotFrozen pl (.sym osFunctionsSym false) ∗
  CodeAtomLoaded aarch64_cas4_acqAtom pl ∗
  CodeAtomLoaded aarch64_swp4_relAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStderrCodeCtx (pl : LinkPlacement) :
    SepPersistent (StderrCodeCtx pl) := by
  unfold StderrCodeCtx; infer_instance

/-! ## 2. Musl `write(2, buf, count)` on `stderrStream` -/

/-- Contract for `__syscall_cp_c(SYS_write, 2, buf, count, ...)` on `stderrStream`. -/
def sccpWriteStderrSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stderrStream errBytes
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x3⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames sccpWriteStderrSpec

/-- `syscall_cp_cAtom` satisfies `sccpWriteStderrSpec dq bs errBytes`. -/
theorem syscall_cp_c_write_stderr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteStderrSpec dq bs errBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpWriteStderrSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsTo rb.x2 dq bs ∗ stderrStream errBytes ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hlen, hpos, hmax⟩
  sym_steps
  apply step_atom_svc_write_stderr_noReloc (atom := syscall_cp_cAtom) (pl := pl) (off := 0x1c)
    (hmax := hmax) (hzero := fun hnil => by subst hnil; simp at hpos) (Entails.refl _)
  · exact hx0
  · exact hx1
  · exact hlen
  · have hpc : (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64 =
        pl.atomAddr syscall_cp_cAtom.id + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc]
    sym_steps
    sym_ret

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteStderrSpec dq bs errBytes`. -/
theorem syscall_cp_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteStderrSpec dq bs errBytes) := by
  rw [hsym]
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame)
    (syscall_cp_c_write_stderr_atom_ok onExit pl dq bs errBytes rb cap hsp hcap)

/-- Contract for `write(2, buf, count)` (`stackNeed := 32`). -/
def muslStderrWriteSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧ rb.x2 < syscallErrThreshold ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stderrStream errBytes
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x2⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames muslStderrWriteSpec

attribute [local simp]
  sccpWriteStderrSpec_frameX16 sccpWriteStderrSpec_frameX30
  muslStderrWriteSpec_frameX16 muslStderrWriteSpec_frameX30

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

/-- Musl `write` (`writeAtom`) satisfies `muslStderrWriteSpec dq bs errBytes`. -/
theorem musl_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hcode_w : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl) :
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes) := by
  rw [hpl.sym_write]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStderrWriteSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hlen, hcnt, hpos, hmax⟩
  have hcp_ctx : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl := by
    have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
    exact Entails.trans hdup (sepConj_mono hcode_cp hcode_cpc)
  have hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpWriteStderrSpec dq bs errBytes) :=
    AbiCallOk.mono_ctx hcp_ctx
      (syscall_cp_write_stderr_sym_ok dq bs errBytes
        hpl.sym_syscall_cp hpl.sym_syscall_cp_c hpl.ndef_syscall_cp_c hpl.ven_cp_c)
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx hcode_ret (syscall_ret_sym_fast_ok hpl.sym_syscall_ret)
  have hven_cp := hpl.ven_write_cp
  have hven_ret := hpl.ven_write_ret
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 2#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = rb.x2) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_call hret

/-! ## 3. `<unix::Stderr as Write>::write_all` (`unixStderrWriteAllAtom`) -/

/-- Contract for `<std::sys::stdio::unix::Stderr as std::io::Write>::write_all`:
    `x0` (`&mut unix::Stderr`) is unused, `(x1, x2) = (bufPtr, bs.length)`. -/
def unixStderrWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo bufPtr dq bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames unixStderrWriteAllSpec

attribute [local simp]
  unixStderrWriteAllSpec_frameX16 unixStderrWriteAllSpec_frameX30

private theorem stp_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by
  rw [BitVec.add_assoc]; rfl

/-- `unixStderrWriteAllAtom` satisfies `unixStderrWriteAllSpec bufPtr dq bs errBytes`. -/
theorem unix_stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false))
    (hven_write : pl.veneerAt unixStderrWriteAllAtom.id 0x64 = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes)) :
    AbiCallOk onExit (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllSpec bufPtr dq bs errBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [unixStderrWriteAllSpec]
  apply Reaches.mono_pre extract_pre_pure
  refine Reaches.pure_left fun ⟨hx1, hx2, hbuf_bound, hlen_max⟩ => ?_
  subst hx1
  have hmrc : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
  have hlen_err : bs.length < syscallErrThreshold.toNat := by omega
  have hlen_u64 : bs.length < 2 ^ 64 := by
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  have hlen_lt_thr : BitVec.ofNat 64 bs.length < syscallErrThreshold := by
    rw [BitVec.lt_def, hlen_toNat]
    exact hlen_err
  sym_stack_alloc 112
  sym_steps
  simp only [stp_off_48, stp_off_64, stp_off_80, stp_off_96, hx2]
  sym_branch hcbz_init
  · have hbs_nil : bs = [] := by
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by
        have h := congrArg BitVec.toNat (eq_of_beq hcbz_init)
        simpa using h
      rw [hlen_toNat] at hz
      exact List.eq_nil_of_length_eq_zero hz
    subst hbs_nil
    sym_steps
    sym_stack_free
    sym_ret
  · have hbs_pos : 0 < bs.length := by
      cases hlen0 : bs.length with
      | zero =>
        rw [hlen0] at hcbz_init
        simp at hcbz_init
      | succ _ => omega
    sym_steps
    sym_call hwrite
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 bs.length) (by sep_frame)
    intro hrb_ret_post
    sym_steps
    sym_branch hcmn
    · exfalso
      rw [hrb_ret_post] at hcmn
      have hnot : (BitVec.ofNat 64 bs.length + 1#64 == 0#64) = false := by
        apply beq_false_of_ne
        intro heq
        have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, hlen_toNat] at hv
        have hlt64 : bs.length + 1 < 2 ^ 64 := by
          have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
          omega
        change (bs.length + 1) % 2 ^ 64 = 0 at hv
        rw [Nat.mod_eq_of_lt hlt64] at hv
        omega
      rw [hnot] at hcmn
      cases hcmn
    · sym_branch hcbz0
      · exfalso
        rw [hrb_ret_post] at hcbz0
        have hv := congrArg BitVec.toNat (eq_of_beq hcbz0)
        rw [hlen_toNat] at hv
        change bs.length = 0 at hv
        omega
      · sym_steps
        sym_branch hlo
        · exfalso
          rw [hrb_ret_post] at hlo
          simp at hlo
        · sym_steps
          sym_branch hdone
          · sym_steps
            sym_stack_free
            sym_ret
          · exfalso
            rw [hrb_ret_post] at hdone
            simp at hdone

/-! ## 4. `stderr::INSTANCE` Layout & `<&Stderr as Write>::write_all` (`stderrRefWriteAllAtom`) -/

/-- Decompose the 24 zero bytes of `BssDataAtomInit stderrInstanceDataAtom pl` into its 4
    `ReentrantLock<RefCell<StderrRaw>>` fields (`owner`, `lock.state`, `rc`, `borrow`). -/
theorem bss_stderr_instance_eq (pl : LinkPlacement) :
    BssDataAtomInit stderrInstanceDataAtom pl =
      (ptsToU64 (pl.atomAddr stderrInstanceDataAtom.id) .full 0#64 ∗
        ptsToU32 (pl.atomAddr stderrInstanceDataAtom.id + 8#64) .full 0#32 ∗
        ptsToU32 (pl.atomAddr stderrInstanceDataAtom.id + 12#64) .full 0#32 ∗
        ptsToU64 (pl.atomAddr stderrInstanceDataAtom.id + 16#64) .full 0#64) := by
  let a := pl.atomAddr stderrInstanceDataAtom.id
  change ptsTo a .full (List.replicate 24 0#8) =
    (ptsTo a .full (leBytes64 0#64) ∗
      ptsTo (a + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (a + 12#64) .full (leBytes32 0#32) ∗
      ptsTo (a + 16#64) .full (leBytes64 0#64))
  have hrep : List.replicate 24 (0#8 : BitVec 8) =
      leBytes64 0#64 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes64 0#64)) := rfl
  have hadd12 : a + 8#64 + 4#64 = a + 12#64 := by simp only [BitVec.add_assoc]; rfl
  have hadd16 : a + 12#64 + 4#64 = a + 16#64 := by simp only [BitVec.add_assoc]; rfl
  rw [hrep,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, hadd12,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, hadd16]

private theorem stderr_inst_align_facts {s : BitVec 64}
    (hal : s.toNat % 8 = 0) (hbnd : s.toNat + 24 ≤ 2 ^ 64) :
    (s + 8#64).toNat % 4 = 0 ∧ (s + 12#64).toNat % 4 = 0 ∧ (s + 16#64).toNat % 8 = 0 := by
  let M := 2 ^ 64; have hbM : s.toNat + 24 ≤ M := hbnd
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 16) :
      (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 8 rfl (by decide), ha 12 rfl (by decide), ha 16 rfl (by decide)]; omega

private theorem sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega

/-- Pure invariants for `<&Stderr as Write>::write_all`. -/
def StderrRefWriteAllInvs (pl : LinkPlacement)
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64) (bsLen : Nat) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧
  stderrPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufPtr.toNat + bsLen ≤ 2 ^ 64 ∧
  bsLen ≤ MAX_RW_COUNT

/-- Contract for `<&std::io::Stderr as std::io::Write>::write_all`. -/
def stderrRefWriteAllSpec (pl : LinkPlacement)
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrRefWriteAllInvs pl selfRefPtr stderrPtr bufPtr tp tid bs.length⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrPtr ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrPtr ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames stderrRefWriteAllSpec

attribute [local simp]
  stderrRefWriteAllSpec_frameX16 stderrRefWriteAllSpec_frameX30

set_option maxHeartbeats 400000 in
/-- Continuation of `<&Stderr as Write>::write_all` at `+0xf4` after `bl unix::Stderr::write_all`. -/
private theorem stderr_ref_write_all_after_call {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb rb_u : MachineRegs)
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hr0 : rb_u.x0 = 0#64)
    (hx19 : rb_u.x19 = pl.atomAddr stderrInstanceDataAtom.id)
    (hx27 : rb_u.x27 = rb.x27) (hx28 : rb_u.x28 = rb.x28)
    (hsp_u : rb_u.sp = rb.sp - 80#64)
    (hd8 : rb_u.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rb_u.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_u.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rb_u.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_u.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rb_u.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_u.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rb_u.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    let sp0 := rb.sp - 80#64
    let inst := pl.atomAddr stderrInstanceDataAtom.id
    Reaches onExit (pl.atomAddr stderrRefWriteAllAtom.id + 0xf4#64)
      (ctx ∗ regsOwn rb_u ∗ StackBelow sp0 144 ∗
        ptsTo sp0 .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp0 + 16#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp0 + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp0 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp0 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU64 selfRefPtr dqRef stderrPtr ∗
        ptsToU64 stderrPtr dqStd inst ∗
        tpidrOwn dqTp tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 inst .full tid ∗
        ptsToU32 (inst + 8#64) .full 1#32 ∗
        ptsToU32 (inst + 12#64) .full 1#32 ∗
        ptsToU64 (inst + 16#64) .full 0xffffffffffffffff#64 ∗
        ptsTo bufPtr dqBuf bs ∗
        stderrStream (errBytes ++ bs))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 224 ∗
        (stderrRefWriteAllSpec pl selfRefPtr stderrPtr bufPtr tp tid
          dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes).post rb rb') := by
  intro sp0 inst
  have hsp80 : sp0.toNat % 16 = 0 := sp_sub_aligned 80 (by decide) hsp (by omega) (by decide)
  have hinst_al := hpl.stderr_align
  obtain ⟨hinst8_al, hinst12_al, hinst16_al⟩ := stderr_inst_align_facts hpl.stderr_align hpl.stderr_bound
  have hven_swp := hpl.ven_ref_swp
  have hrb_u : rb_u = { rb_u with x0 := 0#64, x19 := inst, sp := sp0 } := by
    cases rb_u; dsimp only at hr0 hx19 hsp_u; subst hr0 hx19 hsp_u; rfl
  rw [hrb_u]
  sym_branch hcbz_x0
  sym_steps 6
  sym_branch hbeq_rc
  sym_steps 4
  norm_regs
  sym_call hswp4
  rcases hcs with ⟨hx19_s, hx20_s, _, _, _, _, _, _, hx27_s, hx28_s, _, hsp_s,
    hd8_s, hd9_s, hd10_s, hd11_s, hd12_s, hd13_s, hd14_s, hd15_s⟩
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
  intro hx0_swp
  have hrb_s : rb_ret = { rb_ret with x0 := 1#64, x19 := inst, x20 := 0#64, sp := sp0 } := by
    cases rb_ret; dsimp only at hx0_swp hx19_s hx20_s hsp_s
    subst hx0_swp hx19_s hx20_s hsp_s; rfl
  rw [hrb_s]
  sym_steps 3
  sym_branch hbne_swp
  sym_steps 5
  dsimp only [sp0]
  simp only [BitVec.sub_add_cancel, hx27, hx28]
  sym_stack_free
  dsimp only [stderrRefWriteAllSpec]
  rw [bss_stderr_instance_eq pl]
  have hd8' := hd8_s.trans hd8; have hd9' := hd9_s.trans hd9
  have hd10' := hd10_s.trans hd10; have hd11' := hd11_s.trans hd11
  have hd12' := hd12_s.trans hd12; have hd13' := hd13_s.trans hd13
  have hd14' := hd14_s.trans hd14; have hd15' := hd15_s.trans hd15
  sym_ret

private theorem regsOwn_of_eq {a b : MachineRegs} (e : a = b) : regsOwn a ⊢ regsOwn b := by
  rw [e]; exact Entails.rfl

set_option maxHeartbeats 400000 in
/-- `stderrRefWriteAllAtom` satisfies `stderrRefWriteAllSpec`. -/
theorem stderr_ref_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr stderrRefWriteAllAtom.id) ctx
      (stderrRefWriteAllSpec pl selfRefPtr stderrPtr bufPtr tp tid
        dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  have hc1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hcode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl :=
    Entails.trans hc1 (sepConj_elim_left _ _)
  have hc2 := Entails.trans hc1 (sepConj_elim_right _ _)
  have hcode_u : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl :=
    Entails.trans hc2 (sepConj_elim_left _ _)
  have hc3 := Entails.trans hc2 (sepConj_elim_right _ _)
  have hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false) :=
    Entails.trans hc3 (sepConj_elim_left _ _)
  have hc4 := Entails.trans hc3 (sepConj_elim_right _ _)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hc4 (sepConj_elim_left _ _)
  have hc5 := Entails.trans hc4 (sepConj_elim_right _ _)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hc5 (sepConj_elim_left _ _)
  have hc6 := Entails.trans hc5 (sepConj_elim_right _ _)
  have hcode_w : ctx ⊢ CodeAtomLoaded writeAtom pl :=
    Entails.trans hc6 (sepConj_elim_left _ _)
  have hc7 := Entails.trans hc6 (sepConj_elim_right _ _)
  have hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl :=
    Entails.trans hc7 (sepConj_elim_left _ _)
  have hc8 := Entails.trans hc7 (sepConj_elim_right _ _)
  have hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hc8 (sepConj_elim_left _ _)
  have hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans hc8 (sepConj_elim_right _ _)
  have hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32) :=
    AbiCallOk.mono_ctx hcode_cas (aarch64_cas4_acq_sym_ok dqLse lseFlag 0#32 hpl.sym_cas4_acq)
  have hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32) :=
    AbiCallOk.mono_ctx hcode_swp (aarch64_swp4_rel_sym_ok dqLse lseFlag 1#32 hpl.sym_swp4_rel)
  have hwrite := musl_write_stderr_sym_ok (onExit := onExit) dqBuf bs errBytes hpl
    hcode_w hcode_cp hcode_cpc hcode_ret
  have hunix := unix_stderr_write_all_atom_ok bufPtr dqBuf bs errBytes hcode_u hgot
    hpl.ven_unix_write hwrite
  have hven_cas := hpl.ven_ref_cas
  have hven_unix := hpl.ven_ref_unix
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stderrRefWriteAllSpec]
  (conv => arg 3; rw [bss_stderr_instance_eq pl])
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrRefWriteAllInvs pl selfRefPtr stderrPtr bufPtr tp tid bs.length) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, href_al, hstd_al, htid_ne0, htls_al, hbuf_bnd, hlen_err⟩
  apply Reaches.assert_pure (φ := 224 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_cap
  have hsp80 := sp_sub_aligned 80 (by decide) hsp (by omega) (by decide)
  have hinst_al := hpl.stderr_align
  obtain ⟨hinst8_al, hinst12_al, hinst16_al⟩ := stderr_inst_align_facts hpl.stderr_align hpl.stderr_bound
  have hrb_in : rb = { rb with x0 := selfRefPtr, x1 := bufPtr, x2 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  (conv => arg 3; rw [hrb_in])
  sym_stack_alloc 80
  sym_steps 16
  sym_branch hcbz_tid
  · exfalso; exact htid_ne0 (eq_of_beq hcbz_tid)
  · sym_steps 2
    sym_branch hbne_owner
    · sym_steps 4
      norm_regs
      sym_call hcas4
      rcases hcs with ⟨hx19_c, hx20_c, hx21_c, hx22_c, _, _, hx25_c, _, hx27_c, hx28_c, _, hsp_c,
        hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hx0_cas
      have hrb_cas : rb_ret = { rb_ret with
          x0 := 0#64, x19 := pl.atomAddr stderrInstanceDataAtom.id,
          x20 := BitVec.ofNat 64 bs.length, x21 := bufPtr, x22 := 1#64,
          x25 := tid, x27 := rb.x27, x28 := rb.x28, sp := rb.sp - 80#64 } := by
        cases rb_ret
        dsimp only at hx0_cas hx19_c hx20_c hx21_c hx22_c hx25_c hx27_c hx28_c hsp_c
        subst hx0_cas hx19_c hx20_c hx21_c hx22_c hx25_c hx27_c hx28_c hsp_c; rfl
      rw [hrb_cas]
      sym_steps 1
      sym_branch hbne_cas
      sym_steps 3
      sym_branch hcbnz_borrow
      sym_steps 4
      norm_regs
      sym_call hunix
      rcases hcs with ⟨hx19_u, hx20_u, hx21_u, hx22_u, hx23_u, hx24_u, hx25_u, hx26_u,
        hx27_u, hx28_u, hx29_u, hsp_u,
        hd8_u, hd9_u, hd10_u, hd11_u, hd12_u, hd13_u, hd14_u, hd15_u⟩
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hr0_u
      refine Reaches.mono_pre ?_ (stderr_ref_write_all_after_call rb rb_ret
        selfRefPtr stderrPtr bufPtr tp tid dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes
        hpl hcode hswp4 hsp hsp_cap hr0_u hx19_u
        hx27_u hx28_u hsp_u
        (hd8_u.trans hd8_c) (hd9_u.trans hd9_c) (hd10_u.trans hd10_c) (hd11_u.trans hd11_c)
        (hd12_u.trans hd12_c) (hd13_u.trans hd13_c) (hd14_u.trans hd14_c) (hd15_u.trans hd15_c))
      have hcas_val : (if (0#32 == BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
          then BitVec.truncate 32 1#64 else 0#32) = 1#32 := rfl
      have htr1 : BitVec.truncate 32 1#64 = 1#32 := rfl
      have h32 : rb.sp - 80#64 + 16#64 + 16#64 = rb.sp - 80#64 + 32#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h48 : rb.sp - 80#64 + 32#64 + 16#64 = rb.sp - 80#64 + 48#64 := by
        simp only [BitVec.add_assoc]; rfl
      have h64 : rb.sp - 80#64 + 48#64 + 16#64 = rb.sp - 80#64 + 64#64 := by
        simp only [BitVec.add_assoc]; rfl
      rw [hcas_val, htr1, h32, h48, h64]
      sep_cancel
      refine Entails.trans (sepConj_elim_right _ _) ?_
      apply regsOwn_of_eq
      cases rb_ret; rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd_r
      cases simd_r
      dsimp only at hx19_u hx20_u hx21_u hx22_u hx23_u hx24_u hx25_u hx26_u hx27_u hx28_u hx29_u hsp_u
      subst hx19_u hx20_u hx21_u hx22_u hx23_u hx24_u hx25_u hx26_u hx27_u hx28_u hx29_u hsp_u
      rfl
    · exfalso; exact htid_ne0 (bne_eq_false_iff_eq.mp hbne_owner)

/-! ## 5. `<Stderr as Write>::write_all` (`stderrWriteAllAtom`, `@[fn_spec]`) -/

/-- Pure invariants for `<std::io::Stderr as std::io::Write>::write_all`. -/
def StderrWriteAllInvs (pl : LinkPlacement)
    (stderrPtr bufPtr tp tid : BitVec 64) (bsLen : Nat) : Prop :=
  stderrPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufPtr.toNat + bsLen ≤ 2 ^ 64 ∧
  bsLen ≤ MAX_RW_COUNT

/-- Contract for `<std::io::Stderr as std::io::Write>::write_all(stderrPtr, bufPtr, bs.length)`. -/
def stderrWriteAllSpec (pl : LinkPlacement)
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = stderrPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrWriteAllInvs pl stderrPtr bufPtr tp tid bs.length⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames stderrWriteAllSpec

private theorem uninit_of_ptsTo_u64_left {onExit : ProcessOutcome → Prop} {pc addr val : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full val ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (by simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full addr (leBytes64 val)))
    (bupd_frame_r _ R))) h

/-- `stderrWriteAllAtom` satisfies `stderrWriteAllSpec`. -/
theorem stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr stderrWriteAllAtom.id) ctx
      (stderrWriteAllSpec pl stderrPtr bufPtr tp tid
        dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hven_ref := hpl.ven_stderr_ref
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stderrWriteAllSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = stderrPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrWriteAllInvs pl stderrPtr bufPtr tp tid bs.length) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hstd_al, htid_ne0, htls_al, hbuf_bnd, hlen_err⟩
  apply Reaches.assert_pure (φ := 256 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_cap
  have hsp32 := sp_sub_aligned 32 (by decide) hsp (by omega) (by decide)
  have hslot8_al : (rb.sp - 32#64 + 8#64).toNat % 8 = 0 := by
    let M := 2 ^ 64; have hspM : rb.sp.toNat < M := rb.sp.isLt
    have hsub : (rb.sp - 32#64).toNat = rb.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb.sp.toNat; omega))]; rfl
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show rb.sp.toNat - 32 + 8 < M by omega)]; omega
  have href : AbiCallOk onExit (pl.symAddr stderrRefWriteAllSym) ctx
      (stderrRefWriteAllSpec pl (rb.sp - 32#64 + 8#64) stderrPtr bufPtr tp tid
        .full dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
    rw [hpl.sym_stderr_ref_write_all]
    exact stderr_ref_write_all_atom_ok (rb.sp - 32#64 + 8#64) stderrPtr bufPtr tp tid
      .full dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hpl hctx
  have hrb_in : rb = { rb with x0 := stderrPtr, x1 := bufPtr, x2 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  (conv => arg 3; rw [hrb_in])
  sym_stack_alloc 32
  sym_steps 5
  have h8_u64 : ptsTo (rb.sp - 32#64 + 8#64) .full (leBytes64 stderrPtr) =
      ptsToU64 (rb.sp - 32#64 + 8#64) .full stderrPtr := rfl
  rw [h8_u64]
  have href_invs : StderrRefWriteAllInvs pl (rb.sp - 32#64 + 8#64) stderrPtr bufPtr tp tid bs.length :=
    ⟨hslot8_al, hstd_al, htid_ne0, htls_al, hbuf_bnd, hlen_err⟩
  norm_regs
  sym_call href
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_r
  have hsp_r := hcs.sp_eq
  have hrb_r : rb_ret = { rb_ret with x0 := 0#64, sp := rb.sp - 32#64 } := by
    cases rb_ret; dsimp only at hx0_r hsp_r; subst hx0_r hsp_r; rfl
  rw [hrb_r]
  refine uninit_of_ptsTo_u64_left (addr := rb.sp - 32#64 + 8#64) (val := stderrPtr)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  sym_stack_free
  sym_ret

@[fn_spec "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"]
theorem stderr_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllSpec pl stderrPtr bufPtr tp tid
        dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  rw [hpl.sym_stderr_write_all]
  exact stderr_write_all_atom_ok stderrPtr bufPtr tp tid
    dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hpl hctx

end CaseStudies.Hashbrown

end
