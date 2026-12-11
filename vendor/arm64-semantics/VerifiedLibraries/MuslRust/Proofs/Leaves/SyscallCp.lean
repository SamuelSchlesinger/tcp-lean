/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Musl `__syscall_cp` / `sccp` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp`)

Verifies `syscall_cp_cAtom` (`sccp`, shifting `x8 := x0, x0 := x1, ..., x5 := x6`, executing
`svc #0` at `+0x1c`, and returning at `+0x20`) and the `.jump26` trampoline `syscall_cpAtom`
(`__syscall_cp` jumping to `__syscall_cp_c`) for:
1. `SYS_read` (`63` on `fd = 0`),
2. `SYS_write` (`64` on `fd = 1`),
3. `SYS_ppoll` (`73` with zero timeout, both `nfds = 0` and standard descriptors `{0, 1, 2}`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. `sccp` / `__syscall_cp` Specifications (`SYS_read`, `SYS_write`, `SYS_ppoll`) -/

/-- Contract for `__syscall_cp(SYS_read, 0, buf, count, ...)` reading from `stdinStream rem` into
    `ptsToUninit buf count`, clamped to `MAX_RW_COUNT`. -/
def sccpReadSpec (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 63#64 ∧ rb.x1.truncate 32 = 0#32 ∧ (rb.x3 = 0#64 → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x2 rb.x3.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x3.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x2 .full chunk ∗
    ptsToUninit (rb.x2 + BitVec.ofNat 64 chunk.length) (rb.x3.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

#derive_abi_frames sccpReadSpec

/-- Contract for `__syscall_cp(SYS_write, 1, buf, count, ...)` writing `ptsTo buf dq bs`
    (`count = bs.length`) to `stdoutStream outBytes`, clamped to `MAX_RW_COUNT`. -/
def sccpWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames sccpWriteSpec

/-- Contract for `__syscall_cp(SYS_ppoll, ufds, 0, tsp, 0, ...)` with `nfds = 0` and zero
    16-byte `timespec` at `tsp ≠ 0`. -/
def sccpPpollZeroSpec (dqTsp : Dfrac) (tspBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_PPOLL ∧
      (rb.x2.truncate 32).toNat = 0 ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      rb.x1.toNat ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb.x3 dqTsp tspBs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x3 dqTsp tspBs

#derive_abi_frames sccpPpollZeroSpec

/-- Contract for `__syscall_cp(SYS_ppoll, ufds, nfds, tsp, 0, ...)` probing standard descriptors
    `{0, 1, 2}` (`0 < nfds ≤ FsState.maxOpenFds`, `ValidPpollStdioBuf nfds ufdsBs`, zero `timespec`
    at `tsp ≠ 0`). -/
def sccpPpollStdioSpec (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_PPOLL ∧
      0 < (rb.x2.truncate 32).toNat ∧
      (rb.x2.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x1.toNat + (rb.x2.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x2.truncate 32).toNat ufdsBs ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x1 .full ufdsBs ∗
    ptsTo rb.x3 dqTsp tspBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x1 .full (ppollClearRevents ufdsBs) ∗
    ptsTo rb.x3 dqTsp tspBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames sccpPpollStdioSpec

/-! ## 2. `syscall_cp_cAtom` (`sccp`) Proofs -/

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_c_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpReadSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 63#64 ∧ rb.x1.truncate 32 = 0#32 ∧ (rb.x3 = 0#64 → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsToUninit rb.x2 rb.x3.toNat ∗ stdinStream rem ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hzero⟩
  sym_steps
  apply step_atom_svc_read_clamped_noReloc (atom := syscall_cp_cAtom) (pl := pl) (off := 0x1c)
    (hzero := hzero) (Entails.refl _)
  · exact hx0
  · exact hx1
  · intro n chunk
    have hpc : (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64 =
        pl.atomAddr syscall_cp_cAtom.id + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc]
    sym_steps
    sym_ret

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  rw [hsym]
  exact syscall_cp_c_read_atom_ok onExit pl rem

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_c_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpWriteSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsTo rb.x2 dq bs ∗ stdoutStream outBytes ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hlen, hzero⟩
  sym_steps
  apply step_atom_svc_write_clamped_noReloc (atom := syscall_cp_cAtom) (pl := pl) (off := 0x1c)
    (hzero := hzero) (Entails.refl _)
  · exact hx0
  · exact hx1
  · exact hlen
  · intro n
    have hpc : (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64 =
        pl.atomAddr syscall_cp_cAtom.id + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc]
    sym_steps
    sym_ret

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact syscall_cp_c_write_atom_ok onExit pl dq bs outBytes

private theorem with_atom_svc_word {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (CodeAtomLoaded atom pl ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ Q) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl)
    hoff_align hoff_bound hnone halign_atom
  have hpure :
      (CodeAtomLoaded atom pl ∗ Q) ⊢
        ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode :
      CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpPpollZeroSpec dqTsp tspBs`. -/
theorem syscall_cp_c_ppoll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqTsp : Dfrac) (tspBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpPpollZeroSpec dqTsp tspBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpPpollZeroSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = SYS_PPOLL ∧
      (rb.x2.truncate 32).toNat = 0 ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      rb.x1.toNat ≤ USER_VA_LIMIT⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsTo rb.x3 dqTsp tspBs ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hnr, hnfds0, htsp_ne, htsp_nowrap, htsp_len, htsp_sec, htsp_nsec, hsigmask, hufds_va⟩
  sym_steps
  refine with_atom_svc_word syscall_cp_cAtom 0x1c fun hcode halign => ?_
  apply Reaches.step_sys_ppoll_zero_in_ctx hcode halign (hufds_va := hufds_va)
  · exact hnr
  · exact hnfds0
  · exact htsp_ne
  · exact htsp_nowrap
  · exact htsp_len
  · exact htsp_sec
  · exact htsp_nsec
  · exact hsigmask
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_ppoll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpPpollZeroSpec dqTsp tspBs) := by
  rw [hsym]
  exact syscall_cp_c_ppoll_zero_atom_ok onExit pl dqTsp tspBs

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpPpollStdioSpec`. -/
theorem syscall_cp_c_ppoll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpPpollStdioSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = SYS_PPOLL ∧
      0 < (rb.x2.truncate 32).toNat ∧
      (rb.x2.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x1.toNat + (rb.x2.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x2.truncate 32).toNat ufdsBs ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsTo rb.x1 .full ufdsBs ∗ ptsTo rb.x3 dqTsp tspBs ∗
      stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hnr, hnfds_pos, hnfds_max, hufds_nowrap, hufds_valid,
    htsp_ne, htsp_nowrap, htsp_len, htsp_sec, htsp_nsec, hsigmask, he1, he2⟩
  sym_steps
  refine with_atom_svc_word syscall_cp_cAtom 0x1c fun hcode halign => ?_
  apply Reaches.step_sys_ppoll_stdio_in_ctx hcode halign
  · exact hnr
  · exact hnfds_pos
  · exact hnfds_max
  · exact hufds_nowrap
  · exact hufds_valid
  · exact htsp_ne
  · exact htsp_nowrap
  · exact htsp_len
  · exact htsp_sec
  · exact htsp_nsec
  · exact hsigmask
  · exact he1
  · exact he2
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_ppoll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  rw [hsym]
  exact syscall_cp_c_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2

/-! ## 3. `syscall_cpAtom` (`__syscall_cp` `.jump26` Trampoline) Proofs -/

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) := by
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame) (syscall_cp_c_read_atom_ok onExit pl rem rb cap hsp hcap)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) := by
  rw [hsym]
  exact syscall_cp_read_atom_ok onExit pl rem hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) := by
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame)
    (syscall_cp_c_write_atom_ok onExit pl dq bs outBytes rb cap hsp hcap)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact syscall_cp_write_atom_ok onExit pl dq bs outBytes hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpPpollZeroSpec dqTsp tspBs`. -/
theorem syscall_cp_ppoll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollZeroSpec dqTsp tspBs) := by
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame)
    (syscall_cp_c_ppoll_zero_atom_ok onExit pl dqTsp tspBs rb cap hsp hcap)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_ppoll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollZeroSpec dqTsp tspBs) := by
  rw [hsym]
  exact syscall_cp_ppoll_zero_atom_ok onExit pl dqTsp tspBs hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpPpollStdioSpec`. -/
theorem syscall_cp_ppoll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame)
    (syscall_cp_c_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2
      rb cap hsp hcap)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_ppoll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  rw [hsym]
  exact syscall_cp_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2
    hsym_c hndef hven

end VerifiedLibraries.MuslRust
end
