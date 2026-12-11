/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Musl `__syscall_cp` / `sccp` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallCp`)

Verifies `syscall_cp_cAtom` (`sccp`, shifting `x8 := x0, x0 := x1, ..., x5 := x6`, executing
`svc #0` at `+0x1c`, and returning at `+0x20`) and the `.jump26` trampoline `syscall_cpAtom`
(`__syscall_cp` jumping to `__syscall_cp_c`) for `SYS_read` (`fd = 0`) and `SYS_write` (`fd = 1`).
-/

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. `sccp` / `__syscall_cp` Specifications (`SYS_read` & `SYS_write`) -/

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

end VerifiedLibraries.Musl
end
