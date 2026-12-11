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
# MuslRust `_Exit` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit`)

Verifies GCC-compiled `exitAtom` (`_Exit`: `sxtw x1, w0; mov x8, #94; mov x0, x1; svc #0`) via
`SYS_exit_group` (`94`), providing both a direct `Reaches` theorem (`under_exit_reaches`) for
arbitrary continuations `post` and a non-returning `@[fn_spec "_Exit"]` `AbiCallOk` contract
(`under_exit_sym_ok`) with `post := fun _ _ => ⌜False⌝`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Non-returning AAPCS64 contract for `_Exit(status)`: consumes the process output streams and
    filesystem state together with the pure `onExit` obligation for `(rb.x0.truncate 32).signExtend 64`,
    establishing `post := fun _ _ => ⌜False⌝`. -/
def underExitSpec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 0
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

#derive_abi_frames underExitSpec

/-- `exitAtom` (`_Exit`) terminates the process via `SYS_exit_group` with exit code
    `(rb.x0.truncate 32).signExtend 64`, establishing `Reaches` for any `post`. -/
theorem under_exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded exitAtom pl)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dq entries ∗ R)
      post := by
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  rw [hsxtw]
  refine step_atom_svc_exit_group_noReloc (off := 0x0c) hctx (hnr := rfl) (hexit := ?_)
  intro fs hfs
  exact hexit fs hfs

/-- `exitAtom` satisfies the non-returning `underExitSpec`. -/
theorem under_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr exitAtom.id)
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [underExitSpec]
  have hperm :
      (CodeAtomLoaded exitAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (CodeAtomLoaded exitAtom pl ∗ regsOwn rb ∗ stdoutStream outBytes ∗
          stderrStream errBytes ∗ fsEntries dq entries ∗ StackBelow rb.sp 0)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  exact under_exit_reaches Entails.rfl hexit

@[fn_spec "_Exit"]
theorem under_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "_Exit" = pl.atomAddr exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_Exit")
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact under_exit_atom_ok onExit pl outBytes errBytes dq entries

end VerifiedLibraries.MuslRust

end
