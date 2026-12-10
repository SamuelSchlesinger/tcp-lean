/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Pure
public import VerifiedLibraries.FrcCli.Proofs.Iface
public import VerifiedLibraries.FrcCli.Proofs.ReadWrite
public import VerifiedLibraries.FrcCli.Proofs.Streq
public import VerifiedLibraries.FrcCli.Proofs.ReadAll
public import VerifiedLibraries.FrcCli.Proofs.WriteAll
public import VerifiedLibraries.Mallocng.Proofs.Iface

/-!
# Multi-Subcommand Router Proof (`VerifiedLibraries.FrcCli.Proofs.Subcmds`)

Verifies `frc_subcmds.o`'s four code atoms:
1. **Zero-duplication proof transport** via `AtomSep.ObjLink.rebindPlSym` and
   `codeAtomLoaded_rebindSym` for `frc_subcmd_streqAtom`, `frc_subcmd_read_allAtom`, and
   `frc_subcmd_write_allAtom` (reusing `frc_streq_atom_ok`, `frc_read_all_atom_ok`, and
   `frc_write_all_atom_ok` with zero instruction stepping).
2. **`frc_cli_run_subcmdsAtom`** (`63` insns, `96`-byte stack frame):
   - `frc_cli_run_subcmds_match_atom_ok` / `@[fn_spec "frc_cli_run_subcmds"]`
     `frc_cli_run_subcmds_match_sym_ok`: matches `argv[1]` at table index `idx`, reads `stdin`
     up to `maxIn`, invokes `cmds[idx].fn` via `blr x22`, frees `in`, writes `stdout`, frees `out`,
     and returns `0#64` (accept), `1#64` (reject), or `2#64` (`stdin.length > maxIn`).
   - `frc_cli_run_subcmds_usage_atom_ok` / `frc_cli_run_subcmds_usage_sym_ok`: exits with
     `64#64` (`FRC_USAGE`) and `stdoutStream []` when `argc != 2`, the subcommand table is empty,
     `argv[1]` matches no entry, or the first matching entry has `fn == NULL`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Placement Side Conditions & Loaded Context -/

/-- Pure veneer-absence side conditions for `frc_subcmd_read_allAtom`. Every field defaults to
    `by decide`. -/
public structure FrcSubcmdReadAllPlacement (pl : LinkPlacement) : Prop where
  ven_malloc : pl.veneerAt frc_subcmd_read_allAtom.id 0x24 = none := by decide
  ven_realloc : pl.veneerAt frc_subcmd_read_allAtom.id 0x54 = none := by decide
  ven_read : pl.veneerAt frc_subcmd_read_allAtom.id 0x6c = none := by decide
  ven_free_long : pl.veneerAt frc_subcmd_read_allAtom.id 0xa4 = none := by decide

/-- Pure symbol-resolution and veneer-absence side conditions for `frc_cli_run_subcmdsAtom` and
    its `frc_subcmds.o` helpers. Every field defaults to `by decide`. -/
public structure FrcSubcmdsPlacement (pl : LinkPlacement) : Prop extends
    FrcSubcmdReadAllPlacement pl where
  run_subcmds_sym : pl.symAddr "frc_cli_run_subcmds" = pl.atomAddr frc_cli_run_subcmdsAtom.id := by
    decide
  ven_streq : pl.veneerAt frc_cli_run_subcmdsAtom.id 0x44 = none := by decide
  ven_read_all : pl.veneerAt frc_cli_run_subcmdsAtom.id 0x7c = none := by decide
  ven_free_in : pl.veneerAt frc_cli_run_subcmdsAtom.id 0xa8 = none := by decide
  ven_write_all : pl.veneerAt frc_cli_run_subcmdsAtom.id 0xc0 = none := by decide
  ven_free_out : pl.veneerAt frc_cli_run_subcmdsAtom.id 0xf0 = none := by decide
  ven_write_loop : pl.veneerAt frc_subcmd_write_allAtom.id 0x2c = none := by decide

/-- Persistent code-atom context for the four atoms in `frc_subcmds.o`. -/
@[expose] public def FrcSubcmdsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗
  CodeAtomLoaded frc_subcmd_streqAtom pl ∗
  CodeAtomLoaded frc_subcmd_read_allAtom pl ∗
  CodeAtomLoaded frc_subcmd_write_allAtom pl

public instance instSepPersistentFrcSubcmdsCtx (pl : LinkPlacement) :
    SepPersistent (FrcSubcmdsCtx pl) := by
  unfold FrcSubcmdsCtx; infer_instance

/-- Combined persistent context for `frc_cli_run_subcmdsAtom` and all its callees. -/
@[expose] public def FrcSubcmdsFullCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnCtx : SepProp) : SepProp :=
  FrcSubcmdsCtx pl ∗ m.Ctx ∗ stdio.Ctx ∗ fnCtx

public instance instSepPersistentFrcSubcmdsFullCtx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnCtx : SepProp) [SepPersistent fnCtx] :
    SepPersistent (FrcSubcmdsFullCtx m stdio fnCtx) := by
  unfold FrcSubcmdsFullCtx; infer_instance

/-! ## 2. Zero-Duplication Proof Transport for `frc_subcmd_{streq,read_all,write_all}` -/

private def rebindMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (callerId canonId : AtomId) (m : MallocngIface onExit pl) :
    MallocngIface onExit (rebindPlSym pl callerId canonId) where
  Ctx := m.Ctx
  isPers := m.isPers
  Heap := m.Heap
  HeapCore := m.HeapCore
  Block := m.Block
  heap_eq_errno_sep := m.heap_eq_errno_sep
  Heap_mono := m.Heap_mono
  HeapCore_mono := m.HeapCore_mono
  mallocStackNeed := m.mallocStackNeed
  reallocStackNeed := m.reallocStackNeed
  freeStackNeed := m.freeStackNeed
  mallocStackNeed_le := m.mallocStackNeed_le
  reallocStackNeed_le := m.reallocStackNeed_le
  freeStackNeed_le := m.freeStackNeed_le
  malloc_ok := m.malloc_ok
  libc_malloc_impl_ok := m.libc_malloc_impl_ok
  realloc_null_ok := m.realloc_null_ok
  libc_realloc_null_ok := m.libc_realloc_null_ok
  realloc_ok := m.realloc_ok
  libc_realloc_ok := m.libc_realloc_ok
  free_ok := m.free_ok
  libc_free_ok := m.libc_free_ok

private def rebindStdioIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (callerId canonId : AtomId) (stdio : FrcStdioIface onExit pl) :
    FrcStdioIface onExit (rebindPlSym pl callerId canonId) where
  Ctx := stdio.Ctx
  isPers := stdio.isPers
  readStackNeed := stdio.readStackNeed
  writeStackNeed := stdio.writeStackNeed
  readStackNeed_le := stdio.readStackNeed_le
  writeStackNeed_le := stdio.writeStackNeed_le
  read_ok := stdio.read_ok
  write_ok := stdio.write_ok

/-- `frc_subcmd_streqAtom` transported from `frc_streq_atom_ok` with zero instruction stepping. -/
public theorem frc_subcmd_streq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr frc_subcmd_streqAtom.id)
      (CodeAtomLoaded frc_subcmd_streqAtom pl)
      (frcStreqSpec dq1 dq2 s1 s2) := by
  let pl' := rebindPlSym pl frc_subcmd_streqAtom.id frc_streqAtom.id
  have haddr : pl'.atomAddr frc_streqAtom.id = pl.atomAddr frc_subcmd_streqAtom.id :=
    rebindPlSym_atomAddr_self pl frc_subcmd_streqAtom.id frc_streqAtom.id
  rw [← haddr]
  exact AbiCallOk.mono_ctx
    (codeAtomLoaded_rebindSym (callerAtom := frc_subcmd_streqAtom) (canonAtom := frc_streqAtom))
    (frc_streq_atom_ok onExit pl' dq1 dq2 s1 s2)

/-- `frc_subcmd_read_allAtom` transported from `frc_read_all_atom_ok` with zero instruction
    stepping. -/
public theorem frc_subcmd_read_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcSubcmdReadAllPlacement pl) :
    AbiCallOk onExit (pl.atomAddr frc_subcmd_read_allAtom.id)
      (CodeAtomLoaded frc_subcmd_read_allAtom pl ∗ m.Ctx ∗ stdio.Ctx)
      (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit) := by
  let pl' := rebindPlSym pl frc_subcmd_read_allAtom.id frc_read_allAtom.id
  let m' := rebindMallocngIface frc_subcmd_read_allAtom.id frc_read_allAtom.id m
  let stdio' := rebindStdioIface frc_subcmd_read_allAtom.id frc_read_allAtom.id stdio
  have hpl' : FrcReadAllPlacement pl' := {
    ven_malloc := by simpa [pl'] using hpl.ven_malloc
    ven_realloc := by simpa [pl'] using hpl.ven_realloc
    ven_read := by simpa [pl'] using hpl.ven_read
    ven_free_long := by simpa [pl'] using hpl.ven_free_long
  }
  have haddr : pl'.atomAddr frc_read_allAtom.id = pl.atomAddr frc_subcmd_read_allAtom.id :=
    rebindPlSym_atomAddr_self pl frc_subcmd_read_allAtom.id frc_read_allAtom.id
  rw [← haddr]
  have hctx : (CodeAtomLoaded frc_subcmd_read_allAtom pl ∗ m.Ctx ∗ stdio.Ctx) ⊢
      (CodeAtomLoaded frc_read_allAtom pl' ∗ m'.Ctx ∗ stdio'.Ctx) :=
    sepConj_mono_left (m.Ctx ∗ stdio.Ctx)
      (codeAtomLoaded_rebindSym (callerAtom := frc_subcmd_read_allAtom)
        (canonAtom := frc_read_allAtom))
  exact AbiCallOk.mono_ctx hctx
    (frc_read_all_atom_ok m' stdio' stdin maxIn codecPhys codecSlots physInit slotsInit hpl')

/-- `frc_subcmd_write_allAtom` transported from `frc_write_all_atom_ok` with zero instruction
    stepping. -/
public theorem frc_subcmd_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hven : pl.veneerAt frc_subcmd_write_allAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr frc_subcmd_write_allAtom.id)
      (CodeAtomLoaded frc_subcmd_write_allAtom pl ∗ stdio.Ctx)
      (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed) := by
  let pl' := rebindPlSym pl frc_subcmd_write_allAtom.id frc_write_allAtom.id
  let stdio' := rebindStdioIface frc_subcmd_write_allAtom.id frc_write_allAtom.id stdio
  have hven' : pl'.veneerAt frc_write_allAtom.id 0x2c = none := by
    simpa [pl'] using hven
  have haddr : pl'.atomAddr frc_write_allAtom.id = pl.atomAddr frc_subcmd_write_allAtom.id :=
    rebindPlSym_atomAddr_self pl frc_subcmd_write_allAtom.id frc_write_allAtom.id
  rw [← haddr]
  have hctx : (CodeAtomLoaded frc_subcmd_write_allAtom pl ∗ stdio.Ctx) ⊢
      (CodeAtomLoaded frc_write_allAtom pl' ∗ stdio'.Ctx) :=
    sepConj_mono_left stdio.Ctx
      (codeAtomLoaded_rebindSym (callerAtom := frc_subcmd_write_allAtom)
        (canonAtom := frc_write_allAtom))
  exact AbiCallOk.mono_ctx hctx (frc_write_all_atom_ok stdio' dq bs outBytes hven')

/-! ## 3. Subcommand Handler Contract & Dispatch Table Representation -/

/-- 5-argument AAPCS64 contract for a `frc_codec_fn` subcommand handler
    `int fn(const unsigned char *in, size_t in_len, size_t max_out, unsigned char **out, size_t *out_len)`,
    reusing `FrcCodecSuccessPost`. -/
@[expose] public def frcSubcmdFnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (inPtr : BitVec 64) (inBytes : List (BitVec 8))
    (inCap maxOut fnPhys fnSlots sFn : Nat)
    (acceptPred : List (BitVec 8) → Prop)
    (rejectAllowed : Prop) : AbiSpec where
  stackNeed := sFn
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧
      rb.x1 = BitVec.ofNat 64 inBytes.length ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      inPtr ≠ 0#64 ∧
      inPtr.toNat % 16 = 0 ∧
      inBytes.length ≤ inCap ∧
      1 ≤ inCap ∧
      inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      inPtr.toNat + inCap ≤ 2 ^ 64 ∧
      rb.x3.toNat % 8 = 0 ∧ rb.x3.toNat + 8 ≤ 2 ^ 64 ∧
      rb.x4.toNat % 8 = 0 ∧ rb.x4.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr .full inBytes ∗
    ptsToUninit (inPtr + BitVec.ofNat 64 inBytes.length) (inCap - inBytes.length) ∗
    m.Block inPtr inCap ∗
    ptsToU64 rb.x3 .full 0#64 ∗
    ptsToU64 rb.x4 .full 0#64 ∗
    m.Heap fnPhys fnSlots
  post := fun rb rb' =>
    ∃ₛ (endPhys endSlots : Nat),
      ptsToUninit inPtr inCap ∗
      m.Block inPtr inCap ∗
      m.Heap endPhys endSlots ∗
      ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          FrcCodecSuccessPost m maxOut rb.x3 rb.x4 acceptPred) ∨ₛ
        (⌜rb'.x0.truncate 32 ≠ 0#32 ∧ rejectAllowed⌝ ∗
          ptsToUninit rb.x3 8 ∗
          ptsToUninit rb.x4 8))

#derive_abi_frames frcSubcmdFnSpec

/-- Logical description and verification obligation for one entry `{ name, fn }` of a
    `struct frc_subcmd` dispatch table. -/
public structure FrcSubcmdEntry (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (fnCtx : SepProp) (maxIn maxOut : Nat) where
  name : List (BitVec 8)
  name_no_nul : 0#8 ∉ name
  name_len_bound : name.length + 1 ≤ 2 ^ 64
  namePtr : BitVec 64
  fnAddr : BitVec 64
  stackNeed : Nat
  physNeed : Nat
  slotsNeed : Nat
  acceptPred : List (BitVec 8) → List (BitVec 8) → Prop
  rejectPred : List (BitVec 8) → Prop
  fn_ok : fnAddr ≠ 0#64 →
    ∀ (inPtr : BitVec 64) (inBytes : List (BitVec 8)) (inCap : Nat),
      inBytes.length ≤ maxIn →
      AbiCallOk onExit fnAddr (fnCtx ∗ m.Ctx)
        (frcSubcmdFnSpec m inPtr inBytes inCap maxOut physNeed slotsNeed stackNeed
          (acceptPred inBytes) (rejectPred inBytes))

/-- Read-only spatial ownership of a single 16-byte `struct frc_subcmd` entry and its
    NUL-terminated name string. -/
@[expose] public def FrcSubcmdEntryOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (entryPtr : BitVec 64)
    (e : FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut) : SepProp :=
  ptsToU64 entryPtr .discarded e.namePtr ∗
  ptsToU64 (entryPtr + 8#64) .discarded e.fnAddr ∗
  ptsTo e.namePtr .discarded (e.name ++ [0#8])

public instance instSepPersistentFrcSubcmdEntryOwn {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (entryPtr : BitVec 64) (e : FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut) :
    SepPersistent (FrcSubcmdEntryOwn entryPtr e) := by
  unfold FrcSubcmdEntryOwn; infer_instance

/-- Read-only spatial ownership of a `16 * entries.length`-byte `struct frc_subcmd` array at
    `cmdsPtr` together with every entry's NUL-terminated name string. -/
@[expose] public def FrcSubcmdTableOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (cmdsPtr : BitVec 64) :
    List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut) → SepProp
  | [] => emp
  | e :: rest =>
    FrcSubcmdEntryOwn cmdsPtr e ∗
    FrcSubcmdTableOwn (cmdsPtr + 16#64) rest

public instance instSepPersistentFrcSubcmdTableOwn {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (cmdsPtr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut)) :
    SepPersistent (FrcSubcmdTableOwn cmdsPtr entries) := by
  induction entries generalizing cmdsPtr with
  | nil => unfold FrcSubcmdTableOwn; infer_instance
  | cons e rest ih =>
    unfold FrcSubcmdTableOwn
    haveI := ih (cmdsPtr + 16#64)
    infer_instance

/-- Extract read-only ownership of entry `i` from `FrcSubcmdTableOwn cmdsPtr entries`. -/
public theorem FrcSubcmdTableOwn_get {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (cmdsPtr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    {i : Nat} (hi : i < entries.length) :
    FrcSubcmdTableOwn cmdsPtr entries ⊢
      FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * i)) (entries[i]'hi) := by
  induction entries generalizing cmdsPtr i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons e rest ih =>
    cases i with
    | zero =>
      have h0 : cmdsPtr + BitVec.ofNat 64 (16 * 0) = cmdsPtr := by bv_omega
      rw [h0]
      exact sepConj_elim_left _ _
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hptr : (cmdsPtr + 16#64) + BitVec.ofNat 64 (16 * k) =
          cmdsPtr + BitVec.ofNat 64 (16 * (k + 1)) := by bv_omega
      exact Entails.trans (sepConj_elim_right _ _)
        (by rw [← hptr]; exact ih (cmdsPtr + 16#64) hk)

/-! ## 4. `frc_cli_run_subcmds` Contracts -/

/-- Maximum callee stack headroom below `frc_cli_run_subcmds`'s 96-byte frame. -/
@[expose] public def frcSubcmdsSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnStackNeed : Nat) : Nat :=
  max (frcReadAllStackNeed m stdio)
    (max fnStackNeed (max m.freeStackNeed (48 + stdio.writeStackNeed)))

/-- Total stack headroom (`96 + frcSubcmdsSubStackNeed`) required by `frc_cli_run_subcmdsAtom`. -/
@[expose] public def frcSubcmdsStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnStackNeed : Nat) : Nat :=
  96 + frcSubcmdsSubStackNeed m stdio fnStackNeed

/-- AAPCS64 contract for `frc_cli_run_subcmds(argc, argv, cmds, n_cmds, max_in, max_out)` when
    `argc == 2` and `argv[1]` matches entry `idx` with a non-null handler. -/
@[expose] public def frcCliRunSubcmdsMatchSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl) (fnCtx : SepProp)
    (cmdsPtr argv1Ptr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    (idx : Nat) (hidx : idx < entries.length)
    (arg1 stdin : List (BitVec 8))
    (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := frcSubcmdsStackNeed m stdio (entries[idx]'hidx).stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧
      rb.x1.toNat % 8 = 0 ∧
      rb.x1.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x2 = cmdsPtr ∧
      rb.x3 = BitVec.ofNat 64 entries.length ∧
      rb.x4 = BitVec.ofNat 64 maxIn ∧
      rb.x5 = BitVec.ofNat 64 maxOut ∧
      cmdsPtr.toNat % 8 = 0 ∧
      cmdsPtr.toNat + 16 * entries.length ≤ 2 ^ 64 ∧
      0#8 ∉ arg1 ∧
      arg1.length + 1 ≤ 2 ^ 64 ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      maxOut < 2 ^ 63 ∧
      Pure.readAllPhysReserve maxIn + (entries[idx]'hidx).physNeed ≤ physInit ∧
      Pure.readAllSlotsReserve + (entries[idx]'hidx).slotsNeed ≤ slotsInit⌝ ∗
    FrcSubcmdTableOwn cmdsPtr entries ∗
    ptsToU64 (rb.x1 + 8#64) .discarded argv1Ptr ∗
    ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗
    stdinStream stdin ∗
    stdoutStream [] ∗
    m.Heap physInit slotsInit
  post := fun _rb rb' =>
    (⌜rb'.x0 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
      ∃ₛ outBytes, ⌜(entries[idx]'hidx).acceptPred stdin outBytes⌝ ∗ stdoutStream outBytes) ∨ₛ
    (⌜rb'.x0 = 1#64 ∧ stdin.length ≤ maxIn ∧ (entries[idx]'hidx).rejectPred stdin⌝ ∗
      stdoutStream []) ∨ₛ
    (⌜rb'.x0 = 2#64 ∧ maxIn < stdin.length⌝ ∗
      stdoutStream [])

#derive_abi_frames frcCliRunSubcmdsMatchSpec

/-- AAPCS64 usage-exit (`64#64`) contract for `frc_cli_run_subcmds`: holds whenever `argc != 2`,
    `entries = []`, no entry matches `argv[1]`, or the first matching entry has `fnAddr = 0#64`. -/
@[expose] public def frcCliRunSubcmdsUsageSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (cmdsPtr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    stdoutStream [] ∗
    (⌜rb.x0.truncate 32 ≠ 2#32⌝ ∨ₛ
      (⌜rb.x0.truncate 32 = 2#32 ∧
        rb.x2 = cmdsPtr ∧
        rb.x3 = BitVec.ofNat 64 entries.length ∧
        cmdsPtr.toNat % 8 = 0 ∧
        cmdsPtr.toNat + 16 * entries.length ≤ 2 ^ 64⌝ ∗
        FrcSubcmdTableOwn cmdsPtr entries ∗
        (⌜entries = []⌝ ∨ₛ
          ∃ₛ (argv1Ptr : BitVec 64) (arg1 : List (BitVec 8)),
            ⌜rb.x1.toNat % 8 = 0 ∧
              rb.x1.toNat + 16 ≤ 2 ^ 64 ∧
              0#8 ∉ arg1 ∧
              arg1.length + 1 ≤ 2 ^ 64 ∧
              ((∀ j (hj : j < entries.length), (entries[j]'hj).name ≠ arg1) ∨
                ∃ (idx : Nat) (hidx : idx < entries.length),
                  (entries[idx]'hidx).name = arg1 ∧
                  (∀ j (hj : j < idx), (entries[j]'(Nat.lt_trans hj hidx)).name ≠ arg1) ∧
                  (entries[idx]'hidx).fnAddr = 0#64)⌝ ∗
            ptsToU64 (rb.x1 + 8#64) .discarded argv1Ptr ∗
            ptsTo argv1Ptr .discarded (arg1 ++ [0#8]))))
  post := fun _rb rb' =>
    ⌜rb'.x0 = 64#64⌝ ∗ stdoutStream []

#derive_abi_frames frcCliRunSubcmdsUsageSpec

/-! ## 5. Private Frame, Arithmetic, & Epilogue Helpers -/

private structure SubcmdsFramePreserved (rb0 rb : MachineRegs) : Prop where
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = rb0.sp - 0x40#64
  sp_eq  : rb.sp = rb0.sp - 0x60#64
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem frame_after_call {rb0 rb rb' : MachineRegs}
    (hf : SubcmdsFramePreserved rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    SubcmdsFramePreserved rb0 rb' := by
  rcases hcs with ⟨_, _, _, _, _, h24, h25, h26, h27, h28, h29, hsp,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  exact ⟨h24.trans hf.x24_eq, h25.trans hf.x25_eq, h26.trans hf.x26_eq,
    h27.trans hf.x27_eq, h28.trans hf.x28_eq, h29.trans hf.x29_eq, hsp.trans hf.sp_eq,
    hd8.trans hf.d8_eq, hd9.trans hf.d9_eq, hd10.trans hf.d10_eq, hd11.trans hf.d11_eq,
    hd12.trans hf.d12_eq, hd13.trans hf.d13_eq, hd14.trans hf.d14_eq, hd15.trans hf.d15_eq⟩

private theorem frame_after_sym_call {rb0 rb rb_call rb_ret rb_cur : MachineRegs}
    (hf : SubcmdsFramePreserved rb0 rb)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (h24 : rb_cur.x24 = rb.x24 := by rfl)
    (h25 : rb_cur.x25 = rb.x25 := by rfl)
    (h26 : rb_cur.x26 = rb.x26 := by rfl)
    (h27 : rb_cur.x27 = rb.x27 := by rfl)
    (h28 : rb_cur.x28 = rb.x28 := by rfl)
    (h29 : rb_cur.x29 = rb.x29 := by rfl)
    (hsp : rb_cur.sp = rb0.sp - 0x60#64 := by rfl)
    (hd8 : rb_cur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hd9 : rb_cur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rb_cur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hd11 : rb_cur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rb_cur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hd13 : rb_cur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rb_cur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hd15 : rb_cur.simd.v15 = rb_ret.simd.v15 := by rfl)
    (hc8 : rb_call.simd.v8 = rb.simd.v8 := by rfl)
    (hc9 : rb_call.simd.v9 = rb.simd.v9 := by rfl)
    (hc10 : rb_call.simd.v10 = rb.simd.v10 := by rfl)
    (hc11 : rb_call.simd.v11 = rb.simd.v11 := by rfl)
    (hc12 : rb_call.simd.v12 = rb.simd.v12 := by rfl)
    (hc13 : rb_call.simd.v13 = rb.simd.v13 := by rfl)
    (hc14 : rb_call.simd.v14 = rb.simd.v14 := by rfl)
    (hc15 : rb_call.simd.v15 = rb.simd.v15 := by rfl) :
    SubcmdsFramePreserved rb0 rb_cur :=
  ⟨h24.trans hf.x24_eq, h25.trans hf.x25_eq, h26.trans hf.x26_eq,
   h27.trans hf.x27_eq, h28.trans hf.x28_eq, h29.trans hf.x29_eq, hsp,
   by rw [hd8, hcs.d8_eq, hc8, hf.d8_eq],
   by rw [hd9, hcs.d9_eq, hc9, hf.d9_eq],
   by rw [hd10, hcs.d10_eq, hc10, hf.d10_eq],
   by rw [hd11, hcs.d11_eq, hc11, hf.d11_eq],
   by rw [hd12, hcs.d12_eq, hc12, hf.d12_eq],
   by rw [hd13, hcs.d13_eq, hc13, hf.d13_eq],
   by rw [hd14, hcs.d14_eq, hc14, hf.d14_eq],
   by rw [hd15, hcs.d15_eq, hc15, hf.d15_eq]⟩

private def SavedSpillSlots (rb0 : MachineRegs) : SepProp :=
  let sp' := rb0.sp - 0x60#64
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToU64 (sp' + 0x30#64) .full rb0.x23 ∗
  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp' + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private def LocalSlotsUninit (rb0 : MachineRegs) : SepProp :=
  let sp' := rb0.sp - 0x60#64
  ptsToUninit sp' 8 ∗
  ptsToUninit (sp' + 0x08#64) 16 ∗
  ptsToUninit (sp' + 0x18#64) 8 ∗
  ptsToUninit (sp' + 0x38#64) 8

private theorem sp_sub96_bounds {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 96 ≤ sp.toNat) :
    let sp' := sp - 0x60#64
    sp'.toNat % 16 = 0 ∧
    sp'.toNat + 96 ≤ 2 ^ 64 ∧
    (sp' + 0x08#64).toNat % 8 = 0 ∧ (sp' + 0x08#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp' + 0x10#64).toNat % 8 = 0 ∧ (sp' + 0x10#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp' + 0x18#64).toNat % 8 = 0 ∧ (sp' + 0x18#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp' + 0x38#64).toNat % 8 = 0 ∧ (sp' + 0x38#64).toNat + 8 ≤ 2 ^ 64 := by
  bv_omega

private theorem uninit_slot8 (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  simpa [ptsToU64] using ptsTo_uninit_of_full addr (leBytes64 v)

private theorem uninit_slot16 (addr : BitVec 64) (v1 v2 : BitVec 64) :
    ptsTo addr .full (leBytes64 v1 ++ leBytes64 v2) ⊢ |==> ptsToUninit addr 16 := by
  simpa using ptsTo_uninit_of_full addr (leBytes64 v1 ++ leBytes64 v2)

private theorem split_uninit96 (sp' : BitVec 64) :
    ptsToUninit sp' 96 =
      (ptsToUninit sp' 8 ∗
       ptsToUninit (sp' + 0x08#64) 16 ∗
       ptsToUninit (sp' + 0x18#64) 8 ∗
       ptsToUninit (sp' + 0x20#64) 16 ∗
       ptsToUninit (sp' + 0x30#64) 8 ∗
       ptsToUninit (sp' + 0x38#64) 8 ∗
       ptsToUninit (sp' + 0x40#64) 16 ∗
       ptsToUninit (sp' + 0x50#64) 16) := by
  have h1 := (ptsToUninit_merge_step (base := sp') (m := 8) (n := 88) (by omega)).symm
  have h2 := (ptsToUninit_merge_step (base := sp' + 0x08#64) (m := 16) (n := 72) (by omega)).symm
  have h3 := (ptsToUninit_merge_step (base := sp' + 0x18#64) (m := 8) (n := 64) (by omega)).symm
  have h4 := (ptsToUninit_merge_step (base := sp' + 0x20#64) (m := 16) (n := 48) (by omega)).symm
  have h5 := (ptsToUninit_merge_step (base := sp' + 0x30#64) (m := 8) (n := 40) (by omega)).symm
  have h6 := (ptsToUninit_merge_step (base := sp' + 0x38#64) (m := 8) (n := 32) (by omega)).symm
  have h7 := (ptsToUninit_merge_step (base := sp' + 0x40#64) (m := 16) (n := 16) (by omega)).symm
  have ha1 : sp' + 0x08#64 + BitVec.ofNat 64 16 = sp' + 0x18#64 := by bv_omega
  have ha2 : sp' + 0x18#64 + BitVec.ofNat 64 8 = sp' + 0x20#64 := by bv_omega
  have ha3 : sp' + 0x20#64 + BitVec.ofNat 64 16 = sp' + 0x30#64 := by bv_omega
  have ha4 : sp' + 0x30#64 + BitVec.ofNat 64 8 = sp' + 0x38#64 := by bv_omega
  have ha5 : sp' + 0x38#64 + BitVec.ofNat 64 8 = sp' + 0x40#64 := by bv_omega
  have ha6 : sp' + 0x40#64 + BitVec.ofNat 64 16 = sp' + 0x50#64 := by bv_omega
  rw [show ptsToUninit sp' 96 = ptsToUninit sp' (8 + 88) from rfl, h1]
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = 0x08#64 from rfl]
  rw [show ptsToUninit (sp' + 0x08#64) 88 = ptsToUninit (sp' + 0x08#64) (16 + 72) from rfl, h2, ha1]
  rw [show ptsToUninit (sp' + 0x18#64) 72 = ptsToUninit (sp' + 0x18#64) (8 + 64) from rfl, h3, ha2]
  rw [show ptsToUninit (sp' + 0x20#64) 64 = ptsToUninit (sp' + 0x20#64) (16 + 48) from rfl, h4, ha3]
  rw [show ptsToUninit (sp' + 0x30#64) 48 = ptsToUninit (sp' + 0x30#64) (8 + 40) from rfl, h5, ha4]
  rw [show ptsToUninit (sp' + 0x38#64) 40 = ptsToUninit (sp' + 0x38#64) (8 + 32) from rfl, h6, ha5]
  rw [show ptsToUninit (sp' + 0x40#64) 32 = ptsToUninit (sp' + 0x40#64) (16 + 16) from rfl, h7, ha6]

private theorem join_uninit16 (addr : BitVec 64) :
    (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8) = ptsToUninit addr 16 :=
  ptsToUninit_merge_step (base := addr) (m := 8) (n := 8) (by omega)

private theorem split_ptsTo16_u64 (addr : BitVec 64) (v1 v2 : BitVec 64) :
    ptsTo addr .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp)]
  simp

private theorem reclaim_frame96 (rb0 : MachineRegs) :
    (LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0) ⊢
      |==> ptsToUninit (rb0.sp - 0x60#64) 96 := by
  have h1 : SavedSpillSlots rb0 ⊢ |==>
      (ptsToUninit (rb0.sp - 0x60#64 + 0x20#64) 16 ∗
       ptsToUninit (rb0.sp - 0x60#64 + 0x30#64) 8 ∗
       ptsToUninit (rb0.sp - 0x60#64 + 0x40#64) 16 ∗
       ptsToUninit (rb0.sp - 0x60#64 + 0x50#64) 16) := by
    dsimp only [SavedSpillSlots]
    exact Entails.trans
      (sepConj_mono (uninit_slot16 _ _ _)
        (sepConj_mono (uninit_slot8 _ _)
          (sepConj_mono (uninit_slot16 _ _ _) (uninit_slot16 _ _ _))))
      (Entails.trans
        (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
          (bupd_sepConj _ _)))
        (bupd_sepConj _ _))
  refine Entails.trans (sepConj_mono_right (LocalSlotsUninit rb0) h1) ?_
  refine Entails.trans (bupd_frame_l (LocalSlotsUninit rb0) _) ?_
  refine bupd_mono ?_
  rw [split_uninit96 (rb0.sp - 0x60#64)]
  dsimp only [LocalSlotsUninit]
  sep_perm

private theorem localSlots_of_4_uninit (rb0 : MachineRegs) :
    (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
     ptsToUninit (rb0.sp - 0x60#64 + 0x08#64) 8 ∗
     ptsToUninit (rb0.sp - 0x60#64 + 0x10#64) 8 ∗
     ptsToUninit (rb0.sp - 0x60#64 + 0x18#64) 8 ∗
     ptsToUninit (rb0.sp - 0x60#64 + 0x38#64) 8) ⊢
    LocalSlotsUninit rb0 := by
  dsimp only [LocalSlotsUninit]
  have ha : (rb0.sp - 0x60#64 + 0x08#64) + 8#64 = rb0.sp - 0x60#64 + 0x10#64 := by bv_omega
  rw [← join_uninit16 (rb0.sp - 0x60#64 + 0x08#64), ha]
  sep_perm

private theorem extract_pers_r {P C : SepProp} [SepPersistent C] (h : P ⊢ C) :
    P ⊢ (P ∗ C) :=
  Entails.trans (extract_pers h) (Entails.of_eq (sepConj_comm C P))

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private theorem reaches_or_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P Q : SepProp} {post : BitVec 64 → SepProp}
    (hp : Reaches onExit pc (R ∗ P) post) (hq : Reaches onExit pc (R ∗ Q) post) :
    Reaches onExit pc (R ∗ (P ∨ₛ Q)) post := by
  rw [sepConj_comm R (P ∨ₛ Q)]
  exact Reaches.or_sep_left (by rw [sepConj_comm P R]; exact hp) (by rw [sepConj_comm Q R]; exact hq)

private theorem reaches_exists_left {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {Φ : α → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (Φ x ∗ R) post) :
    Reaches onExit pc ((∃ₛ x, Φ x) ∗ R) post := by
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left h

private theorem reaches_exists_right {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {R : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (R ∗ Φ x) post) :
    Reaches onExit pc (R ∗ ∃ₛ x, Φ x) post := by
  rw [sepConj_comm R (∃ₛ x, Φ x)]
  exact reaches_exists_left fun x => by rw [sepConj_comm (Φ x) R]; exact h x

private theorem reaches_exists_in_ctx {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {Φ : α → SepProp} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (ctx ∗ Φ x ∗ R) post) :
    Reaches onExit pc (ctx ∗ (∃ₛ x, Φ x) ∗ R) post := by
  rw [sepExists_sepConj_left, sepConj_comm ctx, sepExists_sepConj_left]
  exact Reaches.exists_left fun x => by rw [sepConj_comm _ ctx]; exact h x

private theorem reaches_pure_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (R ∗ P) post) :
    Reaches onExit pc (R ∗ (⌜φ⌝ ∗ P)) post := by
  rw [sepConj_comm R, sepConj_assoc]
  exact Reaches.pure_left fun hφ => by rw [sepConj_comm P R]; exact h hφ

private theorem reclaim_4_u64_to_localSlots (rb0 : MachineRegs) (v08 v10 v18 v38 : BitVec 64) :
    (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full v08 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full v10 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full v18 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full v38) ⊢
    |==> LocalSlotsUninit rb0 := by
  refine Entails.trans
    (sepConj_mono_right _
      (sepConj_mono (uninit_slot8 _ _)
        (sepConj_mono (uninit_slot8 _ _)
          (sepConj_mono (uninit_slot8 _ _) (uninit_slot8 _ _))))) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
          (bupd_sepConj _ _)))
        (bupd_sepConj _ _))) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  exact bupd_mono (localSlots_of_4_uninit rb0)

private theorem frcWriteBuf_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    frcWriteBuf ptr dq bs = ptsTo ptr dq bs := by
  cases bs with
  | nil => simp [frcWriteBuf, ptsTo_nil]
  | cons _ _ => rfl

private theorem regs_eq_sp {rb : MachineRegs} {sp' : BitVec 64} (hsp : rb.sp = sp') :
    rb = { rb with sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [hsp]

private theorem regs_eq_x0 {rb : MachineRegs} {x0' : BitVec 64} (hx0 : rb.x0 = x0') :
    rb = { rb with x0 := x0' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [hx0]

private theorem regs_eq_x22_x23_sp {rb : MachineRegs} {x22' x23' sp' : BitVec 64}
    (h22 : rb.x22 = x22') (h23 : rb.x23 = x23') (hsp : rb.sp = sp') :
    rb = { rb with x22 := x22', x23 := x23', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h22, h23, hsp]

private theorem regs_eq_x20_x22_x23_sp {rb : MachineRegs} {x20' x22' x23' sp' : BitVec 64}
    (h20 : rb.x20 = x20') (h22 : rb.x22 = x22') (h23 : rb.x23 = x23') (hsp : rb.sp = sp') :
    rb = { rb with x20 := x20', x22 := x22', x23 := x23', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h20, h22, h23, hsp]

private theorem regs_eq_x0_x20_x23 {rb : MachineRegs} {x0' x20' x23' : BitVec 64}
    (h0 : rb.x0 = x0') (h20 : rb.x20 = x20') (h23 : rb.x23 = x23') :
    rb = { rb with x0 := x0', x20 := x20', x23 := x23' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h0, h20, h23]

private theorem regs_eq_x19_x21_x23_x29_sp {rb : MachineRegs}
    {x19' x21' x23' x29' sp' : BitVec 64}
    (h19 : rb.x19 = x19') (h21 : rb.x21 = x21') (h23 : rb.x23 = x23')
    (h29 : rb.x29 = x29') (hsp : rb.sp = sp') :
    rb = { rb with x19 := x19', x21 := x21', x23 := x23', x29 := x29', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h19, h21, h23, h29, hsp]

private theorem regs_eq_x0_x19_x29_sp {rb : MachineRegs} {x0' x19' x29' sp' : BitVec 64}
    (h0 : rb.x0 = x0') (h19 : rb.x19 = x19') (h29 : rb.x29 = x29') (hsp : rb.sp = sp') :
    rb = { rb with x0 := x0', x19 := x19', x29 := x29', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h0, h19, h29, hsp]

private theorem regs_eq_x19_x21_x29_sp {rb : MachineRegs} {x19' x21' x29' sp' : BitVec 64}
    (h19 : rb.x19 = x19') (h21 : rb.x21 = x21') (h29 : rb.x29 = x29') (hsp : rb.sp = sp') :
    rb = { rb with x19 := x19', x21 := x21', x29 := x29', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h19, h21, h29, hsp]

private theorem regs_eq_x0_x29_sp {rb : MachineRegs} {x0' x29' sp' : BitVec 64}
    (h0 : rb.x0 = x0') (h29 : rb.x29 = x29') (hsp : rb.sp = sp') :
    rb = { rb with x0 := x0', x29 := x29', sp := sp' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h0, h29, hsp]

private theorem regs_eq_x2_x3_x4_x5 {rb : MachineRegs} {x2' x3' x4' x5' : BitVec 64}
    (h2 : rb.x2 = x2') (h3 : rb.x3 = x3') (h4 : rb.x4 = x4') (h5 : rb.x5 = x5') :
    rb = { rb with x2 := x2', x3 := x3', x4 := x4', x5 := x5' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h2, h3, h4, h5]

private theorem regs_eq_x2_x3 {rb : MachineRegs} {x2' x3' : BitVec 64}
    (h2 : rb.x2 = x2') (h3 : rb.x3 = x3') :
    rb = { rb with x2 := x2', x3 := x3' } := by
  cases rb; simp only [MachineRegs.mk.injEq] at *; simp [h2, h3]

/-- Shared epilogue at `frc_cli_run_subcmdsAtom + 0xd4`: restores `x19..x23, x29, x30`, frees
    the 96-byte stack frame, drops any affine remainder `R_drop`, and executes `ret`. -/
private theorem subcmds_epilogue_at_0xd4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl)
    (rb0 rb : MachineRegs) (subCap : Nat) (Q : MachineRegs → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hf : SubcmdsFramePreserved rb0 rb)
    (R_keep R_drop : SepProp)
    (hpost : ∀ rb', rb'.x0 = rb.x0 → R_keep ⊢ Q rb') :
    Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0xd4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
        LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0 ∗ R_keep ∗ R_drop)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (96 + subCap) ∗ Q rb') := by
  have hdup : ctx ⊢ (ctx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) := extract_pers_r hcode
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  dsimp only [SavedSpillSlots]
  rw [regs_eq_sp hf.sp_eq]
  sym_steps to 0xe8
  refine with_cur_regs ?_
  intro r_ep
  -- Reclaim the 96-byte frame back into `StackBelow rb0.sp (96 + subCap)` and drop `R_drop`.
  have hrecl :
      (LocalSlotsUninit rb0 ∗
        (ptsTo (rb0.sp - 0x60#64 + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsToU64 (rb0.sp - 0x60#64 + 0x30#64) .full rb0.x23 ∗
         ptsTo (rb0.sp - 0x60#64 + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
         ptsTo (rb0.sp - 0x60#64 + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))) ⊢
      |==> ptsToUninit (rb0.sp - 0x60#64) 96 :=
    reclaim_frame96 rb0
  have hstack_merge :
      (StackBelow (rb0.sp - 0x60#64) subCap ∗ ptsToUninit (rb0.sp - 0x60#64) 96) ⊢
        StackBelow rb0.sp (96 + subCap) := by
    have h := stackBelow_free_uninit (sp := rb0.sp) (rem := subCap) (frame := 96) hsp_bound
    rw [show (BitVec.ofNat 64 96 : BitVec 64) = 0x60#64 from rfl, Nat.add_comm subCap 96] at h
    exact Entails.of_eq h
  refine Reaches.bupd_left
    (Q := CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗ regsOwn r_ep ∗ R_keep ∗
      StackBelow rb0.sp (96 + subCap)) ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
        ((CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗ regsOwn r_ep ∗
            StackBelow (rb0.sp - 0x60#64) subCap ∗ R_keep) ∗
          (LocalSlotsUninit rb0 ∗
            (ptsTo (rb0.sp - 0x60#64 + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
             ptsToU64 (rb0.sp - 0x60#64 + 0x30#64) .full rb0.x23 ∗
             ptsTo (rb0.sp - 0x60#64 + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
             ptsTo (rb0.sp - 0x60#64 + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)))) ∗
          (ctx ∗ R_drop)) ?_
    refine Entails.trans (sepConj_elim_left _ (ctx ∗ R_drop)) ?_
    refine Entails.trans (sepConj_mono_right _ hrecl) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    refine bupd_mono ?_
    refine Entails.trans (by sep_perm : _ ⊢
        (CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗ regsOwn r_ep ∗ R_keep ∗
          (StackBelow (rb0.sp - 0x60#64) subCap ∗ ptsToUninit (rb0.sp - 0x60#64) 96))) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hstack_merge))
  · -- Now prove `Reaches` from `+0xe8` (`ret`).
    have hcs : CalleeSavedPreserved rb0 r_ep :=
      ⟨rfl, rfl, rfl, rfl, rfl, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        rfl, rfl, hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq,
        hf.d14_eq, hf.d15_eq⟩
    sym_steps
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_
      (sepExists_intro
        (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (96 + subCap) ∗ Q rb') r_ep)
    refine pure_sepConj_intro_left hcs ?_
    refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn r_ep ∗ StackBelow rb0.sp (96 + subCap) ∗ R_keep) ∗
          CodeAtomLoaded frc_cli_run_subcmdsAtom pl) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (hpost r_ep rfl))

/-- Helper jumping from `+0xd0` (`mov w0, #0x40`) into `subcmds_epilogue_at_0xd4`. -/
private theorem subcmds_usage_at_0xd0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl)
    (rb0 rb : MachineRegs) (subCap : Nat) (Q : MachineRegs → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hf : SubcmdsFramePreserved rb0 rb)
    (R_keep R_drop : SepProp)
    (hpost : ∀ rb', rb'.x0 = 64#64 → R_keep ⊢ Q rb') :
    Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0xd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
        LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0 ∗ R_keep ∗ R_drop)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (96 + subCap) ∗ Q rb') := by
  have hdup : ctx ⊢ (ctx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) := extract_pers_r hcode
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_steps to 0xd4
  refine with_cur_regs ?_
  intro r
  refine Reaches.mono_pre ?_
    (subcmds_epilogue_at_0xd4 hcode rb0 r subCap Q hsp0 hsp_bound
      ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      R_keep R_drop (fun rb' hx0 => hpost rb' (by simpa [r] using hx0)))
  sep_cancel

/-! ## 6. Search Loop at `+0x3c` -/

/-- Search loop at `+0x3c` when `entries[idx].name = arg1` and `entries[j].name ≠ arg1` for all
    `j < idx`: advances `i` from `i0 ≤ idx` to `idx` and enters `+0x5c` with
    `rb'.x23 = cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64`. -/
private theorem subcmds_loop_match_at_0x3c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl)
    (hstreq : ctx ⊢ CodeAtomLoaded frc_subcmd_streqAtom pl)
    (hven_streq : pl.veneerAt frc_cli_run_subcmdsAtom.id 0x44 = none)
    (cmdsPtr argv1Ptr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    (idx : Nat) (hidx : idx < entries.length)
    (arg1 : List (BitVec 8))
    (harg1_nul : 0#8 ∉ arg1) (harg1_len : arg1.length + 1 ≤ 2 ^ 64)
    (hcmds_al : cmdsPtr.toNat % 8 = 0) (hcmds_bnd : cmdsPtr.toNat + 16 * entries.length ≤ 2 ^ 64)
    (hmatch : (entries[idx]'hidx).name = arg1)
    (hfirst : ∀ j (hj : j < idx), (entries[j]'(Nat.lt_trans hj hidx)).name ≠ arg1)
    (rb0 : MachineRegs) (subCap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat) (x19Val x21Val : BitVec 64)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ rb',
      SubcmdsFramePreserved rb0 rb' →
      rb'.x19 = x19Val →
      rb'.x21 = x21Val →
      rb'.x23 = cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 →
      Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0x5c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
          FrcSubcmdTableOwn cmdsPtr entries ∗
          ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗ R)
        post) :
    ∀ (rem : Nat) (i : Nat) (_hi : i + rem = idx) (rb : MachineRegs),
      SubcmdsFramePreserved rb0 rb →
      rb.x19 = x19Val →
      rb.x20 = BitVec.ofNat 64 (entries.length - i) →
      rb.x21 = x21Val →
      rb.x22 = argv1Ptr →
      rb.x23 = cmdsPtr + BitVec.ofNat 64 (16 * i) + 8#64 →
      Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
          FrcSubcmdTableOwn cmdsPtr entries ∗
          ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗ R)
        post := by
  intro rem
  induction rem with
  | zero =>
    intro i hi rb hf hx19 hx20 hx21 hx22 hx23
    have hi_eq : i = idx := by omega
    subst i
    have hsb := sp_sub96_bounds hsp0 hsp_bound
    have htbl_dup : FrcSubcmdTableOwn cmdsPtr entries ⊢
        (FrcSubcmdTableOwn cmdsPtr entries ∗
          FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * idx)) (entries[idx]'hidx)) :=
      extract_pers_r (FrcSubcmdTableOwn_get cmdsPtr entries hidx)
    have hcode_dup : ctx ⊢ (ctx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) :=
      extract_pers_r hcode
    have hstreq_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_streqAtom.id) ctx
        (frcStreqSpec .discarded .discarded arg1 (entries[idx]'hidx).name) :=
      AbiCallOk.mono_ctx hstreq (frc_subcmd_streq_atom_ok onExit pl .discarded .discarded arg1 _)
    have haddr_load :
        cmdsPtr + BitVec.ofNat 64 (16 * idx) =
          cmdsPtr + BitVec.ofNat 64 (16 * idx + 8 + 18446744073709551608) := by bv_omega
    have hload_bnd : (cmdsPtr + BitVec.ofNat 64 (16 * idx + 8 + 18446744073709551608)).toNat + 8 ≤
        2 ^ 64 := by bv_omega
    refine Reaches.mono_pre
      (sepConj_mono hcode_dup
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ htbl_dup)))) ?_
    have hne_nul := (entries[idx]'hidx).name_no_nul
    have hne_len := (entries[idx]'hidx).name_len_bound
    dsimp only [FrcSubcmdEntryOwn]
    rw [haddr_load]
    rw [regs_eq_x22_x23_sp hx22 hx23 hf.sp_eq]
    sym_steps to 0x44
    sym_call hstreq_ok
    refine Reaches.assert_pure
      (φ := rb_ret.x0 = if arg1 = (entries[idx]'hidx).name then 1#64 else 0#64)
      (by sep_cancel) fun hx0_eq => ?_
    have hx0_one : rb_ret.x0 = 1#64 := by rw [hx0_eq, hmatch]; simp
    rw [hx0_one]
    sym_steps to 0x5c
    refine with_cur_regs ?_
    intro r1
    refine Reaches.mono_pre ?_
      (hcont r1 (frame_after_sym_call hf hcs) hx19 hx21 rfl)
    sep_cancel
  | succ rem' ih =>
    intro i hi rb hf hx19 hx20 hx21 hx22 hx23
    have hi_lt_idx : i < idx := by omega
    have hi_lt : i < entries.length := Nat.lt_trans hi_lt_idx hidx
    have hsb := sp_sub96_bounds hsp0 hsp_bound
    have htbl_dup : FrcSubcmdTableOwn cmdsPtr entries ⊢
        (FrcSubcmdTableOwn cmdsPtr entries ∗
          FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * i)) (entries[i]'hi_lt)) :=
      extract_pers_r (FrcSubcmdTableOwn_get cmdsPtr entries hi_lt)
    have hcode_dup : ctx ⊢ (ctx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) :=
      extract_pers_r hcode
    have hstreq_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_streqAtom.id) ctx
        (frcStreqSpec .discarded .discarded arg1 (entries[i]'hi_lt).name) :=
      AbiCallOk.mono_ctx hstreq (frc_subcmd_streq_atom_ok onExit pl .discarded .discarded arg1 _)
    have haddr_load :
        cmdsPtr + BitVec.ofNat 64 (16 * i) =
          cmdsPtr + BitVec.ofNat 64 (16 * i + 8 + 18446744073709551608) := by bv_omega
    have hload_bnd : (cmdsPtr + BitVec.ofNat 64 (16 * i + 8 + 18446744073709551608)).toNat + 8 ≤
        2 ^ 64 := by bv_omega
    have hne_nul := (entries[i]'hi_lt).name_no_nul
    have hne_len := (entries[i]'hi_lt).name_len_bound
    refine Reaches.mono_pre
      (sepConj_mono hcode_dup
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ htbl_dup)))) ?_
    dsimp only [FrcSubcmdEntryOwn]
    rw [haddr_load]
    rw [regs_eq_x20_x22_x23_sp hx20 hx22 hx23 hf.sp_eq]
    sym_steps to 0x44
    sym_call hstreq_ok
    refine Reaches.assert_pure
      (φ := rb_ret.x0 = if arg1 = (entries[i]'hi_lt).name then 1#64 else 0#64)
      (by sep_cancel) fun hx0_eq => ?_
    have hne : arg1 ≠ (entries[i]'hi_lt).name := Ne.symm (hfirst i hi_lt_idx)
    have hx0_zero : rb_ret.x0 = 0#64 := by rw [hx0_eq]; simp [hne]
    rw [hx0_zero]
    have hsub_ne : (BitVec.ofNat 64 (entries.length - i) != 1#64) = true :=
      bne_iff_ne.mpr (by bv_omega)
    have hsub_eq : BitVec.ofNat 64 (entries.length - i) - 1#64 =
        BitVec.ofNat 64 (entries.length - (i + 1)) := by bv_omega
    sym_steps to 0x3c
    refine with_cur_regs ?_
    intro r1
    refine Reaches.mono_pre ?_
      (ih (i + 1) (by omega) r1 (frame_after_sym_call hf hcs)
        hx19 hsub_eq hx21 rfl (by dsimp [r1]; bv_omega))
    sep_cancel

/-- Search loop at `+0x3c` when no entry matches `arg1`: runs to exhaustion and jumps to `+0xd0`. -/
private theorem subcmds_loop_nomatch_at_0x3c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl)
    (hstreq : ctx ⊢ CodeAtomLoaded frc_subcmd_streqAtom pl)
    (hven_streq : pl.veneerAt frc_cli_run_subcmdsAtom.id 0x44 = none)
    (cmdsPtr argv1Ptr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    (arg1 : List (BitVec 8))
    (harg1_nul : 0#8 ∉ arg1) (harg1_len : arg1.length + 1 ≤ 2 ^ 64)
    (hcmds_al : cmdsPtr.toNat % 8 = 0) (hcmds_bnd : cmdsPtr.toNat + 16 * entries.length ≤ 2 ^ 64)
    (hnomatch : ∀ j (hj : j < entries.length), (entries[j]'hj).name ≠ arg1)
    (rb0 : MachineRegs) (subCap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb0.sp.toNat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ rb',
      SubcmdsFramePreserved rb0 rb' →
      Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0xd0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
          FrcSubcmdTableOwn cmdsPtr entries ∗
          ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗ R)
        post) :
    ∀ (rem : Nat) (i : Nat) (_hrem_pos : 0 < rem) (_hi : i + rem = entries.length) (rb : MachineRegs),
      SubcmdsFramePreserved rb0 rb →
      rb.x20 = BitVec.ofNat 64 rem →
      rb.x22 = argv1Ptr →
      rb.x23 = cmdsPtr + BitVec.ofNat 64 (16 * i) + 8#64 →
      Reaches onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x60#64) subCap ∗
          FrcSubcmdTableOwn cmdsPtr entries ∗
          ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗ R)
        post := by
  intro rem
  induction rem with
  | zero => intro _ hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | succ rem' ih =>
    intro i _ hi rb hf hx20 hx22 hx23
    have hi_lt : i < entries.length := by omega
    have hsb := sp_sub96_bounds hsp0 hsp_bound
    have htbl_dup : FrcSubcmdTableOwn cmdsPtr entries ⊢
        (FrcSubcmdTableOwn cmdsPtr entries ∗
          FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * i)) (entries[i]'hi_lt)) :=
      extract_pers_r (FrcSubcmdTableOwn_get cmdsPtr entries hi_lt)
    have hcode_dup : ctx ⊢ (ctx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) :=
      extract_pers_r hcode
    have hstreq_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_streqAtom.id) ctx
        (frcStreqSpec .discarded .discarded arg1 (entries[i]'hi_lt).name) :=
      AbiCallOk.mono_ctx hstreq (frc_subcmd_streq_atom_ok onExit pl .discarded .discarded arg1 _)
    have haddr_load :
        cmdsPtr + BitVec.ofNat 64 (16 * i) =
          cmdsPtr + BitVec.ofNat 64 (16 * i + 8 + 18446744073709551608) := by bv_omega
    have hload_bnd : (cmdsPtr + BitVec.ofNat 64 (16 * i + 8 + 18446744073709551608)).toNat + 8 ≤
        2 ^ 64 := by bv_omega
    have hne_nul := (entries[i]'hi_lt).name_no_nul
    have hne_len := (entries[i]'hi_lt).name_len_bound
    refine Reaches.mono_pre
      (sepConj_mono hcode_dup
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ htbl_dup)))) ?_
    dsimp only [FrcSubcmdEntryOwn]
    rw [haddr_load]
    rw [regs_eq_x20_x22_x23_sp hx20 hx22 hx23 hf.sp_eq]
    sym_steps to 0x44
    sym_call hstreq_ok
    refine Reaches.assert_pure
      (φ := rb_ret.x0 = if arg1 = (entries[i]'hi_lt).name then 1#64 else 0#64)
      (by sep_cancel) fun hx0_eq => ?_
    have hne : arg1 ≠ (entries[i]'hi_lt).name := Ne.symm (hnomatch i hi_lt)
    have hx0_zero : rb_ret.x0 = 0#64 := by rw [hx0_eq]; simp [hne]
    rw [hx0_zero]
    cases rem' with
    | zero =>
      sym_steps to 0xd0
      refine with_cur_regs ?_
      intro r1
      refine Reaches.mono_pre ?_ (hcont r1 (frame_after_sym_call hf hcs))
      sep_cancel
    | succ rem'' =>
      have hsub_ne : (BitVec.ofNat 64 (rem'' + 1 + 1) != 1#64) = true :=
        bne_iff_ne.mpr (by bv_omega)
      have hsub_eq : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 =
          BitVec.ofNat 64 (rem'' + 1) := by bv_omega
      sym_steps to 0x3c
      refine with_cur_regs ?_
      intro r1
      refine Reaches.mono_pre ?_
        (ih (i + 1) (Nat.succ_pos _) (by omega) r1 (frame_after_sym_call hf hcs)
          hsub_eq rfl (by dsimp [r1]; bv_omega))
      sep_cancel

/-! ## 7. Main Theorems: Matched Subcommand & Usage Exit -/

/-- Matched-subcommand proof of `frc_cli_run_subcmdsAtom`. -/
public theorem frc_cli_run_subcmds_match_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnCtx : SepProp) [SepPersistent fnCtx]
    (hpl : FrcSubcmdsPlacement pl)
    (cmdsPtr argv1Ptr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    (idx : Nat) (hidx : idx < entries.length)
    (arg1 stdin : List (BitVec 8))
    (physInit slotsInit : Nat)
    (hmatch : (entries[idx]'hidx).name = arg1)
    (hfirst : ∀ j (hj : j < idx), (entries[j]'(Nat.lt_trans hj hidx)).name ≠ arg1)
    (hfn_nz : (entries[idx]'hidx).fnAddr ≠ 0#64) :
    AbiCallOk onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id)
      (FrcSubcmdsFullCtx m stdio fnCtx)
      (frcCliRunSubcmdsMatchSpec m stdio fnCtx cmdsPtr argv1Ptr entries idx hidx
        arg1 stdin physInit slotsInit) := by
  let e := entries[idx]'hidx
  let subCap := frcSubcmdsSubStackNeed m stdio e.stackNeed
  have hcode : FrcSubcmdsFullCtx m stdio fnCtx ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl := by
    unfold FrcSubcmdsFullCtx FrcSubcmdsCtx; sep_cancel
  have hstreq : FrcSubcmdsFullCtx m stdio fnCtx ⊢ CodeAtomLoaded frc_subcmd_streqAtom pl := by
    unfold FrcSubcmdsFullCtx FrcSubcmdsCtx; sep_cancel
  have hread_ctx : FrcSubcmdsFullCtx m stdio fnCtx ⊢
      (CodeAtomLoaded frc_subcmd_read_allAtom pl ∗ m.Ctx ∗ stdio.Ctx) := by
    unfold FrcSubcmdsFullCtx FrcSubcmdsCtx; sep_cancel
  have hwrite_ctx : FrcSubcmdsFullCtx m stdio fnCtx ⊢
      (CodeAtomLoaded frc_subcmd_write_allAtom pl ∗ stdio.Ctx) := by
    unfold FrcSubcmdsFullCtx FrcSubcmdsCtx; sep_cancel
  have hfn_ctx : FrcSubcmdsFullCtx m stdio fnCtx ⊢ (fnCtx ∗ m.Ctx) := by
    unfold FrcSubcmdsFullCtx; sep_cancel
  have hm_ctx : FrcSubcmdsFullCtx m stdio fnCtx ⊢ m.Ctx := by
    unfold FrcSubcmdsFullCtx; sep_cancel
  have hven_streq := hpl.ven_streq
  have hven_read := hpl.ven_read_all
  have hven_free_in := hpl.ven_free_in
  have hven_write := hpl.ven_write_all
  have hven_free_out := hpl.ven_free_out
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCliRunSubcmdsMatchSpec, frcSubcmdsStackNeed]
  -- Extract pure preconditions from `pre rb0`.
  rw [← sepConj_assoc, ← sepConj_assoc]
  refine reaches_pure_right ?_
  rintro ⟨hx0_w, hx1_al, hx1_bnd, hx2, hx3, hx4, hx5, hcmds_al, hcmds_bnd,
    harg1_nul, harg1_len, hmax_in, hmax_out, hphys_init, hslots_init⟩
  -- Carve 96-byte stack frame.
  sym_stack_alloc 96
  rw [Nat.add_sub_cancel_left]
  have hsb := sp_sub96_bounds hsp0 hsp_bound
  have hlen_eq0 : (BitVec.ofNat 64 entries.length == 0#64) = false :=
    beq_false_of_ne (by bv_omega)
  have hcode_dup : FrcSubcmdsFullCtx m stdio fnCtx ⊢
      (FrcSubcmdsFullCtx m stdio fnCtx ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) :=
    extract_pers_r hcode
  refine Reaches.mono_pre (by
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ hcode_dup)) ?_
  rw [split_uninit96 (rb0.sp - 0x60#64)]
  -- Step prologue (`+0x00 .. +0x38`) to loop header `+0x3c`.
  have hcmp_ne : (rb0.x0.truncate 32 != BitVec.truncate 32 2#64) = false := by
    simp [hx0_w]
  rw [congrArg regsOwn (regs_eq_x2_x3_x4_x5 hx2 hx3 hx4 hx5)]
  sym_steps to 0x3c
  -- Invoke `subcmds_loop_match_at_0x3c` starting at `i = 0`, `rem = idx`.
  have hsp_add20 : (rb0.sp - 0x60#64) + 0x20#64 = rb0.sp - 0x40#64 := by bv_omega
  refine with_cur_regs ?_
  intro r_lp
  refine Reaches.mono_pre ?_
    (subcmds_loop_match_at_0x3c hcode hstreq hven_streq cmdsPtr argv1Ptr entries idx hidx
      arg1 harg1_nul harg1_len hcmds_al hcmds_bnd hmatch hfirst rb0 subCap hsp0 hsp_bound
      (BitVec.ofNat 64 maxOut) (BitVec.ofNat 64 maxIn)
      (LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0 ∗ stdinStream stdin ∗ stdoutStream [] ∗
        m.Heap physInit slotsInit) _ ?_
      idx 0 (Nat.zero_add idx) r_lp
      ⟨rfl, rfl, rfl, rfl, rfl, hsp_add20, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl (by dsimp [r_lp]; bv_omega))
  · dsimp only [LocalSlotsUninit, SavedSpillSlots]; sep_cancel
  -- Continuation at `+0x5c`: load `cmds[idx].fn`, zero stack slots, call `frc_subcmd_read_all`.
  intro rb1 hf1 hx19_1 hx21_1 hx23_1
  have htbl_dup : FrcSubcmdTableOwn cmdsPtr entries ⊢
      (FrcSubcmdTableOwn cmdsPtr entries ∗
        FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * idx)) e) :=
    extract_pers_r (FrcSubcmdTableOwn_get cmdsPtr entries hidx)
  have hfn_eq0 : (e.fnAddr == 0#64) = false := beq_false_of_ne hfn_nz
  have hfn_addr_eq : cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 =
      cmdsPtr + BitVec.ofNat 64 (16 * idx + 8) := by bv_omega
  have hfn_load_bnd : (cmdsPtr + BitVec.ofNat 64 (16 * idx + 8)).toNat + 8 ≤ 2 ^ 64 := by
    bv_omega
  have hx29_m8 : (rb0.sp - 0x40#64) + (-8#64) = rb0.sp - 0x60#64 + 0x18#64 := by bv_omega
  have hx29_p18 : (rb0.sp - 0x40#64) + 0x18#64 = rb0.sp - 0x60#64 + 0x38#64 := by bv_omega
  refine Reaches.mono_pre (by
    refine Entails.trans (by sep_perm)
      (sepConj_mono hcode_dup (sepConj_mono_left _ htbl_dup))) ?_
  dsimp only [FrcSubcmdEntryOwn, LocalSlotsUninit]
  rw [hfn_addr_eq]
  rw [congrArg regsOwn (regs_eq_x19_x21_x23_x29_sp hx19_1 hx21_1 hx23_1 hf1.x29_eq hf1.sp_eq)]
  sym_steps to 0x7c
  -- Split `stp xzr, xzr, [sp, #0x8]` result into `out_len` (`sp'+8`) and `in_len` (`sp'+0x10`),
  -- then reclaim `in` (`sp'+0x38`) and `in_len` (`sp'+0x10`) to `ptsToUninit _ 8` for `read_all`.
  rw [split_ptsTo16_u64 (rb0.sp - 0x60#64 + 0x08#64) 0#64 0#64]
  have ha_sp10 : rb0.sp - 0x60#64 + 0x08#64 + 8#64 = rb0.sp - 0x60#64 + 0x10#64 := by bv_omega
  rw [ha_sp10]
  have huninit_in :
      (ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full 0#64 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full 0#64) ⊢
      |==> (ptsToUninit (rb0.sp - 0x60#64 + 0x38#64) 8 ∗
            ptsToUninit (rb0.sp - 0x60#64 + 0x10#64) 8) :=
    Entails.trans (sepConj_mono (uninit_slot8 _ _) (uninit_slot8 _ _)) (bupd_sepConj _ _)
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full 0#64 ∗
          ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full 0#64) ∗ _))
      (Entails.trans (sepConj_mono_left _ huninit_in) (bupd_frame_r _ _))) ?_
  -- Call `frc_subcmd_read_all(&in, &in_len, max_in)` at `+0x7c`.
  have hread_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_read_allAtom.id)
      (FrcSubcmdsFullCtx m stdio fnCtx)
      (frcReadAllSpec m stdio stdin maxIn e.physNeed e.slotsNeed physInit slotsInit) :=
    AbiCallOk.mono_ctx hread_ctx
      (frc_subcmd_read_all_atom_ok m stdio stdin maxIn e.physNeed e.slotsNeed physInit slotsInit
        hpl.toFrcSubcmdReadAllPlacement)
  have hread_stack : frcReadAllStackNeed m stdio ≤ subCap := Nat.le_max_left _ _
  have hsb_x0_al : (rb0.sp - 0x40#64 + 0x18#64).toNat % 8 = 0 := by
    rw [hx29_p18]; exact hsb.2.2.2.2.2.2.2.2.1
  have hsb_x0_bnd : (rb0.sp - 0x40#64 + 0x18#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [hx29_p18]; exact hsb.2.2.2.2.2.2.2.2.2
  have hsb_x1_al : (rb0.sp - 0x60#64 + 0x10#64).toNat % 8 = 0 := hsb.2.2.2.2.1
  have hsb_x1_bnd : (rb0.sp - 0x60#64 + 0x10#64).toNat + 8 ≤ 2 ^ 64 := hsb.2.2.2.2.2.1
  have hsp_frame_al : (rb0.sp - 0x60#64).toNat % 16 = 0 := hsb.1
  rw [← hx29_p18]
  sym_call hread_ok
  -- `sym_call` introduced `rb_ret`, `hcs`; split `read_all`'s postcondition (`0#64` vs `2#64`).
  have hf2 : SubcmdsFramePreserved rb0
      { x0 := rb_ret.x0, x1 := rb_ret.x1, x2 := rb_ret.x2, x3 := rb_ret.x3, x4 := rb_ret.x4,
        x5 := rb_ret.x5, x6 := rb_ret.x6, x7 := rb_ret.x7, x8 := rb_ret.x8, x9 := rb_ret.x9,
        x10 := rb_ret.x10, x11 := rb_ret.x11, x12 := rb_ret.x12, x13 := rb_ret.x13,
        x14 := rb_ret.x14, x15 := rb_ret.x15, x16 := rb_ret.x16, x17 := rb_ret.x17,
        x18 := rb_ret.x18, x19 := BitVec.ofNat 64 maxOut, x20 := rb1.x20,
        x21 := BitVec.ofNat 64 maxIn, x22 := e.fnAddr,
        x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64, x24 := rb1.x24, x25 := rb1.x25,
        x26 := rb1.x26, x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.sp - 0x40#64,
        x30 := rb_ret.x30, sp := rb0.sp - 0x60#64, pstate := rb_ret.pstate, fpsr := rb_ret.fpsr,
        simd := rb_ret.simd } :=
    frame_after_sym_call hf1 hcs (h29 := hf1.x29_eq.symm)
  -- Pull `((0#64 ...) ∨ₛ (2#64 ...))` into `ctx ∗ (P ∨ₛ Q) ∗ R`.
  iterate 10 rw [← sepConj_assoc]
  refine Reaches.or_in_ctx ?_ ?_
  · -- Case 1: `read_all` succeeded (`rb_ret.x0 = 0#64`, `stdin.length ≤ maxIn`).
    refine Reaches.pure_in_ctx ?_
    rintro ⟨hx0_2, hlen_in⟩
    simp only [sepConj_assoc]
    iterate 12 rw [← sepConj_assoc]
    refine reaches_exists_in_ctx fun inPtr => ?_
    refine reaches_exists_in_ctx fun inCap => ?_
    refine Reaches.pure_in_ctx ?_
    rintro ⟨hin_nz, hin_al, hin_le, hin_pos, hin_max, hin_bnd⟩
    -- Step `+0x80 .. +0x98` up to `blr x22` at `+0x9c`.
    rw [hx0_2]
    sym_steps to 0x9c
    -- Indirect call `blr x22` (`e.fnAddr`) via `sym_call hfn_ok`.
    have hfn_ok : AbiCallOk onExit e.fnAddr (FrcSubcmdsFullCtx m stdio fnCtx)
        (frcSubcmdFnSpec m inPtr stdin inCap maxOut e.physNeed e.slotsNeed e.stackNeed
          (e.acceptPred stdin) (e.rejectPred stdin)) :=
      AbiCallOk.mono_ctx hfn_ctx (e.fn_ok hfn_nz inPtr stdin inCap hlen_in)
    have hfn_stack : e.stackNeed ≤ subCap :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hsub_sp : (rb0.sp - 0x40#64) - 8#64 = rb0.sp - 0x60#64 + 0x18#64 := by bv_omega
    have hsb_x3_al : ((rb0.sp - 0x40#64) - 8#64).toNat % 8 = 0 := by
      rw [hsub_sp]; exact hsb.2.2.2.2.2.2.1
    have hsb_x3_bnd : ((rb0.sp - 0x40#64) - 8#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [hsub_sp]; exact hsb.2.2.2.2.2.2.2.1
    have hsb_x4_al : (rb0.sp - 0x60#64 + 0x08#64).toNat % 8 = 0 := hsb.2.2.1
    have hsb_x4_bnd : (rb0.sp - 0x60#64 + 0x08#64).toNat + 8 ≤ 2 ^ 64 := by
      have := hsb.2.2.2.1; omega
    have hout_slot_eq :
        ptsTo (rb0.sp - 0x60#64 + 0x18#64) .full (leBytes64 0#64) =
          ptsToU64 ((rb0.sp - 0x40#64) - 8#64) .full 0#64 := by
      rw [hsub_sp]; rfl
    rw [hout_slot_eq]
    sym_call hfn_ok
    let rb3 := rb_ret
    have hf3 : SubcmdsFramePreserved rb0
        { x0 := rb3.x0, x1 := rb3.x1, x2 := rb3.x2, x3 := rb3.x3, x4 := rb3.x4,
          x5 := rb3.x5, x6 := rb3.x6, x7 := rb3.x7, x8 := rb3.x8, x9 := rb3.x9,
          x10 := rb3.x10, x11 := rb3.x11, x12 := rb3.x12, x13 := rb3.x13,
          x14 := rb3.x14, x15 := rb3.x15, x16 := rb3.x16, x17 := rb3.x17,
          x18 := rb3.x18, x19 := BitVec.ofNat 64 maxOut, x20 := inPtr,
          x21 := BitVec.ofNat 64 maxIn, x22 := e.fnAddr,
          x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64, x24 := rb1.x24, x25 := rb1.x25,
          x26 := rb1.x26, x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.sp - 0x40#64,
          x30 := rb3.x30, sp := rb0.sp - 0x60#64, pstate := rb3.pstate, fpsr := rb3.fpsr,
          simd := rb3.simd } :=
      frame_after_sym_call hf2 hcs
    -- Extract `endPhys`, `endSlots` from `fn`'s postcondition.
    try simp only [sepConj_assoc]
    iterate 10 rw [← sepConj_assoc]
    refine reaches_exists_in_ctx fun endPhys => ?_
    refine reaches_exists_in_ctx fun endSlots => ?_
    -- Step `+0xa0 .. +0xa4` (`mov w21, w0; mov x0, x20`) to `bl free` at `+0xa8`.
    sym_steps to 0xa8
    -- Call `free(inPtr)` at `+0xa8`.
    have hfree_in_ok := m.free_block_ok_in_ctx hm_ctx inPtr inCap endPhys endSlots
    have hfree_stack : m.freeStackNeed ≤ subCap :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    sym_call hfree_in_ok
    let rb4 := rb_ret
    have hf4 : SubcmdsFramePreserved rb0
        { x0 := rb4.x0, x1 := rb4.x1, x2 := rb4.x2, x3 := rb4.x3, x4 := rb4.x4,
          x5 := rb4.x5, x6 := rb4.x6, x7 := rb4.x7, x8 := rb4.x8, x9 := rb4.x9,
          x10 := rb4.x10, x11 := rb4.x11, x12 := rb4.x12, x13 := rb4.x13,
          x14 := rb4.x14, x15 := rb4.x15, x16 := rb4.x16, x17 := rb4.x17,
          x18 := rb4.x18, x19 := BitVec.ofNat 64 maxOut, x20 := inPtr,
          x21 := BitVec.zeroExtend 64 (rb3.x0.truncate 32), x22 := e.fnAddr,
          x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64, x24 := rb1.x24, x25 := rb1.x25,
          x26 := rb1.x26, x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.sp - 0x40#64,
          x30 := rb4.x30, sp := rb0.sp - 0x60#64, pstate := rb4.pstate, fpsr := rb4.fpsr,
          simd := rb4.simd } :=
      frame_after_sym_call hf3 hcs
    -- Now split `fn`'s return disjunction (`rc == 0` vs `rc != 0`).
    try simp only [sepConj_assoc]
    iterate 11 rw [← sepConj_assoc]
    refine Reaches.or_in_ctx ?_ ?_
    · -- Subcase 1a: `fn` succeeded (`rb3.x0.truncate 32 = 0#32`).
      refine Reaches.pure_in_ctx fun hrc0 => ?_
      rw [hrc0]
      dsimp only [FrcCodecSuccessPost]
      refine Reaches.or_in_ctx ?_ ?_
      · -- Subcase 1a(i): null empty output (`*out = 0#64`, `*out_len = 0#64`, `acceptPred stdin []`).
        refine Reaches.pure_in_ctx fun hacc_nil => ?_
        have hcmp_not_hi : (decide (BitVec.ofNat 64 maxOut < 0#64)) = false := by
          apply decide_eq_false; bv_omega
        rw [hsub_sp]
        sym_steps to 0xc0
        -- Call `frc_subcmd_write_all(0#64, 0#64)` with `bs = []`.
        have hwrite_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_write_allAtom.id)
            (FrcSubcmdsFullCtx m stdio fnCtx)
            (frcWriteAllSpec .full [] [] stdio.writeStackNeed) :=
          AbiCallOk.mono_ctx hwrite_ctx
            (frc_subcmd_write_all_atom_ok stdio .full [] [] hpl.ven_write_loop)
        have hwrite_stack : 48 + stdio.writeStackNeed ≤ subCap :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hemp : ∀ P : SepProp, P ⊢ frcWriteBuf 0#64 .full [] ∗ P := fun P => by
          change P ⊢ emp ∗ P; sep_perm
        refine Reaches.mono_pre (hemp _) ?_
        sym_call hwrite_ok
        let rb5 := rb_ret
        have hf5 : SubcmdsFramePreserved rb0
            { x0 := rb5.x0, x1 := rb5.x1, x2 := rb5.x2, x3 := rb5.x3, x4 := rb5.x4,
              x5 := rb5.x5, x6 := rb5.x6, x7 := rb5.x7, x8 := rb5.x8, x9 := rb5.x9,
              x10 := rb5.x10, x11 := rb5.x11, x12 := rb5.x12, x13 := rb5.x13,
              x14 := rb5.x14, x15 := rb5.x15, x16 := rb5.x16, x17 := rb5.x17,
              x18 := rb5.x18, x19 := BitVec.ofNat 64 maxOut, x20 := inPtr,
              x21 := BitVec.zeroExtend 64 0#32, x22 := e.fnAddr,
              x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64, x24 := rb1.x24, x25 := rb1.x25,
              x26 := rb1.x26, x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.sp - 0x40#64,
              x30 := rb5.x30, sp := rb0.sp - 0x60#64, pstate := rb5.pstate, fpsr := rb5.fpsr,
              simd := rb5.simd } :=
          frame_after_sym_call hf4 hcs
        refine Reaches.assert_pure (φ := rb5.x0 = 0#64) (by sep_cancel) fun hw0 => ?_
        rw [hw0]
        sym_steps to 0xf0
        -- Call `free(0#64)` at `+0xf0`.
        have hfree_null_ok := m.free_null_ok_in_ctx hm_ctx
          (endPhys + Mallocng.Pure.freePhysRefund inCap) endSlots
        sym_call hfree_null_ok
        sym_steps to 0xd4
        refine with_cur_regs ?_
        intro r6
        have hf6 : SubcmdsFramePreserved rb0 r6 := frame_after_sym_call hf5 hcs
        -- Reclaim the 4 local slots (`in`, `in_len`, `out`, `out_len`) and jump to epilogue.
        rw [hx29_p18]
        refine Reaches.bupd_left
          (Q := FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r6 ∗
            StackBelow (rb0.sp - 0x60#64) subCap ∗ LocalSlotsUninit rb0 ∗
            SavedSpillSlots rb0 ∗ stdoutStream ([] ++ []) ∗ emp) ?_ ?_
        · refine Entails.trans (by sep_perm : _ ⊢
              ((FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r6 ∗
                StackBelow (rb0.sp - 0x60#64) subCap ∗ SavedSpillSlots rb0 ∗
                stdoutStream ([] ++ [])) ∗
               (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full 0#64 ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full 0#64 ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full inPtr)) ∗ _) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans (sepConj_mono_right _
            (reclaim_4_u64_to_localSlots rb0 0#64 (BitVec.ofNat 64 stdin.length) 0#64 inPtr)) ?_
          refine Entails.trans (bupd_frame_l _ _) ?_
          exact bupd_mono (by sep_cancel)
        · exact subcmds_epilogue_at_0xd4 hcode rb0 r6 subCap _ hsp0 hsp_bound hf6
            (stdoutStream ([] ++ [])) emp (fun rb' hx0 => by
              refine Entails.trans ?_ (sepOr_intro_left _ _)
              refine pure_sepConj_intro_left ⟨by simpa [r6] using hx0, hlen_in⟩ ?_
              exact Entails.trans (pure_sepConj_intro_left hacc_nil Entails.rfl)
                (sepExists_intro (fun bs => ⌜e.acceptPred stdin bs⌝ ∗ stdoutStream bs) []))
      · -- Subcase 1a(ii): non-null heap output (`outPtr ≠ 0`, `outBytes`, `outCap`).
        refine reaches_exists_in_ctx fun outPtr => ?_
        refine reaches_exists_in_ctx fun outBytes => ?_
        refine reaches_exists_in_ctx fun outCap => ?_
        refine Reaches.pure_in_ctx ?_
        rintro ⟨hout_nz, hout_le_max, hmax_lt63, hout_le_cap, hout_bnd, hacc_out⟩
        have hcmp_not_hi :
            (decide (BitVec.ofNat 64 maxOut < BitVec.ofNat 64 outBytes.length)) = false := by
          apply decide_eq_false; bv_omega
        rw [hsub_sp]
        sym_steps to 0xc0
        -- Call `frc_subcmd_write_all(outPtr, outBytes.length)`.
        have hwrite_ok : AbiCallOk onExit (pl.atomAddr frc_subcmd_write_allAtom.id)
            (FrcSubcmdsFullCtx m stdio fnCtx)
            (frcWriteAllSpec .full outBytes [] stdio.writeStackNeed) :=
          AbiCallOk.mono_ctx hwrite_ctx
            (frc_subcmd_write_all_atom_ok stdio .full outBytes [] hpl.ven_write_loop)
        have hwrite_stack : 48 + stdio.writeStackNeed ≤ subCap :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hout_len_lt63 : outBytes.length < 2 ^ 63 := by omega
        have hout_ptr_bnd : outBytes ≠ [] → outPtr.toNat + outBytes.length ≤ 2 ^ 64 := fun _ => by
          omega
        rw [← frcWriteBuf_eq_ptsTo outPtr .full outBytes]
        sym_call hwrite_ok
        let rb5 := rb_ret
        have hf5 : SubcmdsFramePreserved rb0
            { x0 := rb5.x0, x1 := rb5.x1, x2 := rb5.x2, x3 := rb5.x3, x4 := rb5.x4,
              x5 := rb5.x5, x6 := rb5.x6, x7 := rb5.x7, x8 := rb5.x8, x9 := rb5.x9,
              x10 := rb5.x10, x11 := rb5.x11, x12 := rb5.x12, x13 := rb5.x13,
              x14 := rb5.x14, x15 := rb5.x15, x16 := rb5.x16, x17 := rb5.x17,
              x18 := rb5.x18, x19 := BitVec.ofNat 64 maxOut, x20 := inPtr,
              x21 := BitVec.zeroExtend 64 0#32, x22 := e.fnAddr,
              x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64, x24 := rb1.x24, x25 := rb1.x25,
              x26 := rb1.x26, x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.sp - 0x40#64,
              x30 := rb5.x30, sp := rb0.sp - 0x60#64, pstate := rb5.pstate, fpsr := rb5.fpsr,
              simd := rb5.simd } :=
          frame_after_sym_call hf4 hcs
        rw [frcWriteBuf_eq_ptsTo]
        refine Reaches.assert_pure (φ := rb5.x0 = 0#64) (by sep_cancel) fun hw0 => ?_
        -- Reclaim `outPtr` via `m.reclaim_vec_prefix`.
        have hrecl_out := m.reclaim_vec_prefix (ptr := outPtr) (bs := outBytes) (req := outCap)
          hout_le_cap (by omega)
        rw [hw0]
        sym_steps to 0xf0
        refine with_cur_regs ?_
        intro r5
        refine Reaches.bupd_left
          (Q := FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r5 ∗
            StackBelow (rb0.sp - 0x60#64) subCap ∗
            ptsToUninit outPtr outCap ∗ m.Block outPtr outCap ∗
            m.Heap (endPhys + Mallocng.Pure.freePhysRefund inCap) endSlots ∗
            CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗
            ptsToUninit (rb0.sp - 0x60#64) 8 ∗
            ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
            ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
            ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full outPtr ∗
            ptsToU64 (rb0.sp - 0x40#64 + 0x18#64) .full inPtr ∗
            SavedSpillSlots rb0 ∗ stdoutStream ([] ++ outBytes)) ?_ ?_
        · refine Entails.trans (by sep_perm : _ ⊢
              ((FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r5 ∗
                StackBelow (rb0.sp - 0x60#64) subCap ∗
                m.Heap (endPhys + Mallocng.Pure.freePhysRefund inCap) endSlots ∗
                CodeAtomLoaded frc_cli_run_subcmdsAtom pl ∗
                ptsToUninit (rb0.sp - 0x60#64) 8 ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full outPtr ∗
                ptsToU64 (rb0.sp - 0x40#64 + 0x18#64) .full inPtr ∗
                SavedSpillSlots rb0 ∗ stdoutStream ([] ++ outBytes)) ∗
               (ptsTo outPtr .full outBytes ∗
                ptsToUninit (outPtr + BitVec.ofNat 64 outBytes.length) (outCap - outBytes.length) ∗
                m.Block outPtr outCap)) ∗ _) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans (sepConj_mono_right _ hrecl_out) ?_
          refine Entails.trans (bupd_frame_l _ _) ?_
          exact bupd_mono (by sep_perm)
        · -- Call `free(outPtr)` at `+0xf0`.
          have hfree_out_ok := m.free_block_ok_in_ctx hm_ctx outPtr outCap
            (endPhys + Mallocng.Pure.freePhysRefund inCap) endSlots
          sym_call hfree_out_ok
          sym_steps to 0xd4
          refine with_cur_regs ?_
          intro r6
          have hf6 : SubcmdsFramePreserved rb0 r6 := frame_after_sym_call hf5 hcs
          rw [hx29_p18]
          refine Reaches.bupd_left
            (Q := FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r6 ∗
              StackBelow (rb0.sp - 0x60#64) subCap ∗ LocalSlotsUninit rb0 ∗
              SavedSpillSlots rb0 ∗ stdoutStream ([] ++ outBytes) ∗ emp) ?_ ?_
          · refine Entails.trans (by sep_perm : _ ⊢
                ((FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r6 ∗
                  StackBelow (rb0.sp - 0x60#64) subCap ∗ SavedSpillSlots rb0 ∗
                  stdoutStream ([] ++ outBytes)) ∗
                 (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
                  ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
                  ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                  ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full outPtr ∗
                  ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full inPtr)) ∗ _) ?_
            refine Entails.trans (sepConj_elim_left _ _) ?_
            refine Entails.trans (sepConj_mono_right _
              (reclaim_4_u64_to_localSlots rb0 (BitVec.ofNat 64 outBytes.length)
                (BitVec.ofNat 64 stdin.length) outPtr inPtr)) ?_
            refine Entails.trans (bupd_frame_l _ _) ?_
            exact bupd_mono (by sep_cancel)
          · exact subcmds_epilogue_at_0xd4 hcode rb0 r6 subCap _ hsp0 hsp_bound hf6
              (stdoutStream ([] ++ outBytes)) emp (fun rb' hx0 => by
                refine Entails.trans ?_ (sepOr_intro_left _ _)
                refine pure_sepConj_intro_left ⟨by simpa [r6] using hx0, hlen_in⟩ ?_
                exact Entails.trans (pure_sepConj_intro_left hacc_out Entails.rfl)
                  (sepExists_intro (fun bs => ⌜e.acceptPred stdin bs⌝ ∗ stdoutStream bs)
                    outBytes))
    · -- Subcase 1b: `fn` rejected (`rb3.x0.truncate 32 ≠ 0#32 ∧ e.rejectPred stdin`).
      refine Reaches.pure_in_ctx ?_
      rintro ⟨hrc_nz, hrej⟩
      have hx21_w_nz :
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb3.x0)) != 0#32) = true := by
        have hsimp :
            BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                BitVec.zeroExtend 64 (BitVec.truncate 32 rb3.x0)) =
              BitVec.truncate 32 rb3.x0 := by
          rw [show BitVec.truncate 32 0#64 = 0#32 from rfl,
              show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
              BitVec.zero_or]
          ext i; simp
        rw [hsimp]
        exact bne_iff_ne.mpr hrc_nz
      dsimp only [rb3] at hx21_w_nz
      sym_steps to 0xd4
      refine with_cur_regs ?_
      intro r4
      rw [hsub_sp, hx29_p18]
      -- Reclaim `in` and `in_len` (note `out` and `out_len` are already `ptsToUninit _ 8`).
      have hloc :
          (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
           ptsToUninit (rb0.sp - 0x60#64 + 0x08#64) 8 ∗
           ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
           ptsToUninit (rb0.sp - 0x60#64 + 0x18#64) 8 ∗
           ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full inPtr) ⊢
          |==> LocalSlotsUninit rb0 := by
        refine Entails.trans (by sep_perm : _ ⊢
            ((ptsToUninit (rb0.sp - 0x60#64) 8 ∗
              ptsToUninit (rb0.sp - 0x60#64 + 0x08#64) 8 ∗
              ptsToUninit (rb0.sp - 0x60#64 + 0x18#64) 8) ∗
             (ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
              ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full inPtr))) ?_
        refine Entails.trans
          (sepConj_mono_right _
            (Entails.trans (sepConj_mono (uninit_slot8 _ _) (uninit_slot8 _ _))
              (bupd_sepConj _ _))) ?_
        refine Entails.trans (bupd_frame_l _ _) ?_
        exact bupd_mono (Entails.trans (by sep_perm) (localSlots_of_4_uninit rb0))
      refine Reaches.bupd_left
        (Q := FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r4 ∗
          StackBelow (rb0.sp - 0x60#64) subCap ∗ LocalSlotsUninit rb0 ∗
          SavedSpillSlots rb0 ∗ stdoutStream [] ∗ emp) ?_ ?_
      · refine Entails.trans (by sep_perm : _ ⊢
            ((FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r4 ∗
              StackBelow (rb0.sp - 0x60#64) subCap ∗ SavedSpillSlots rb0 ∗
              stdoutStream []) ∗
             (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
              ptsToUninit (rb0.sp - 0x60#64 + 0x08#64) 8 ∗
              ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
              ptsToUninit (rb0.sp - 0x60#64 + 0x18#64) 8 ∗
              ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full inPtr)) ∗ _) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono_right _ hloc) ?_
        refine Entails.trans (bupd_frame_l _ _) ?_
        exact bupd_mono (by sep_cancel)
      · exact subcmds_epilogue_at_0xd4 hcode rb0 r4 subCap _ hsp0 hsp_bound
          ⟨hf4.x24_eq, hf4.x25_eq, hf4.x26_eq, hf4.x27_eq, hf4.x28_eq, hf4.x29_eq,
            hf4.sp_eq, hf4.d8_eq, hf4.d9_eq, hf4.d10_eq, hf4.d11_eq, hf4.d12_eq,
            hf4.d13_eq, hf4.d14_eq, hf4.d15_eq⟩
          (stdoutStream []) emp (fun rb' hx0 => by
            refine Entails.trans ?_ (sepOr_intro_right _ _)
            refine Entails.trans ?_ (sepOr_intro_left _ _)
            exact pure_sepConj_intro_left ⟨by simpa [r4] using hx0, hlen_in, hrej⟩ Entails.rfl)
  · -- Case 2: `read_all` returned `2#64` (`maxIn < stdin.length`).
    refine Reaches.pure_in_ctx ?_
    rintro ⟨hx0_2, hgt_in⟩
    rw [hx0_2]
    sym_steps to 0xd4
    refine with_cur_regs ?_
    intro r2
    rw [hx29_p18]
    -- Reclaim `out` and `out_len` (`in` and `in_len` are already `ptsToUninit _ 8`).
    have hloc :
        (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
         ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full 0#64 ∗
         ptsToUninit (rb0.sp - 0x60#64 + 0x10#64) 8 ∗
         ptsTo (rb0.sp - 0x60#64 + 0x18#64) .full (leBytes64 0#64) ∗
         ptsToUninit (rb0.sp - 0x60#64 + 0x38#64) 8) ⊢
        |==> LocalSlotsUninit rb0 := by
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToUninit (rb0.sp - 0x60#64) 8 ∗
            ptsToUninit (rb0.sp - 0x60#64 + 0x10#64) 8 ∗
            ptsToUninit (rb0.sp - 0x60#64 + 0x38#64) 8) ∗
           (ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full 0#64 ∗
            ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full 0#64))) ?_
      refine Entails.trans
        (sepConj_mono_right _
          (Entails.trans (sepConj_mono (uninit_slot8 _ _) (uninit_slot8 _ _))
            (bupd_sepConj _ _))) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      exact bupd_mono (Entails.trans (by sep_perm) (localSlots_of_4_uninit rb0))
    refine Reaches.bupd_left
      (Q := FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r2 ∗
        StackBelow (rb0.sp - 0x60#64) subCap ∗ LocalSlotsUninit rb0 ∗
        SavedSpillSlots rb0 ∗ stdoutStream [] ∗ emp) ?_ ?_
    · refine Entails.trans (by sep_perm : _ ⊢
          ((FrcSubcmdsFullCtx m stdio fnCtx ∗ regsOwn r2 ∗
            StackBelow (rb0.sp - 0x60#64) subCap ∗ SavedSpillSlots rb0 ∗
            stdoutStream []) ∗
           (ptsToUninit (rb0.sp - 0x60#64) 8 ∗
            ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full 0#64 ∗
            ptsToUninit (rb0.sp - 0x60#64 + 0x10#64) 8 ∗
            ptsTo (rb0.sp - 0x60#64 + 0x18#64) .full (leBytes64 0#64) ∗
            ptsToUninit (rb0.sp - 0x60#64 + 0x38#64) 8)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine Entails.trans (sepConj_mono_right _ hloc) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      exact bupd_mono (by sep_cancel)
    · exact subcmds_epilogue_at_0xd4 hcode rb0 r2 subCap _ hsp0 hsp_bound
        ⟨hf2.x24_eq, hf2.x25_eq, hf2.x26_eq, hf2.x27_eq, hf2.x28_eq, hf2.x29_eq, hf2.sp_eq,
          hf2.d8_eq, hf2.d9_eq, hf2.d10_eq, hf2.d11_eq, hf2.d12_eq, hf2.d13_eq, hf2.d14_eq,
          hf2.d15_eq⟩
        (stdoutStream []) emp (fun rb' hx0 => by
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          exact pure_sepConj_intro_left ⟨by simpa [r2] using hx0, hgt_in⟩ Entails.rfl)

/-- Symbol-addressed `@[fn_spec "frc_cli_run_subcmds"]` theorem for a matched subcommand. -/
@[fn_spec "frc_cli_run_subcmds"]
public theorem frc_cli_run_subcmds_match_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (fnCtx : SepProp) [SepPersistent fnCtx]
    (hpl : FrcSubcmdsPlacement pl)
    (cmdsPtr argv1Ptr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut))
    (idx : Nat) (hidx : idx < entries.length)
    (arg1 stdin : List (BitVec 8))
    (physInit slotsInit : Nat)
    (hmatch : (entries[idx]'hidx).name = arg1)
    (hfirst : ∀ j (hj : j < idx), (entries[j]'(Nat.lt_trans hj hidx)).name ≠ arg1)
    (hfn_nz : (entries[idx]'hidx).fnAddr ≠ 0#64) :
    AbiCallOk onExit (pl.symAddr "frc_cli_run_subcmds")
      (FrcSubcmdsFullCtx m stdio fnCtx)
      (frcCliRunSubcmdsMatchSpec m stdio fnCtx cmdsPtr argv1Ptr entries idx hidx
        arg1 stdin physInit slotsInit) := by
  rw [hpl.run_subcmds_sym]
  exact frc_cli_run_subcmds_match_atom_ok m stdio fnCtx hpl cmdsPtr argv1Ptr entries idx hidx
    arg1 stdin physInit slotsInit hmatch hfirst hfn_nz

/-- Usage-exit (`64#64`) proof of `frc_cli_run_subcmdsAtom`. -/
public theorem frc_cli_run_subcmds_usage_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (hpl : FrcSubcmdsPlacement pl)
    (cmdsPtr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut)) :
    AbiCallOk onExit (pl.atomAddr frc_cli_run_subcmdsAtom.id)
      (FrcSubcmdsCtx pl)
      (frcCliRunSubcmdsUsageSpec cmdsPtr entries) := by
  have hcode : FrcSubcmdsCtx pl ⊢ CodeAtomLoaded frc_cli_run_subcmdsAtom pl := by
    unfold FrcSubcmdsCtx; sep_cancel
  have hstreq : FrcSubcmdsCtx pl ⊢ CodeAtomLoaded frc_subcmd_streqAtom pl := by
    unfold FrcSubcmdsCtx; sep_cancel
  have hcode_dup : FrcSubcmdsCtx pl ⊢
      (FrcSubcmdsCtx pl ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl) :=
    extract_pers_r hcode
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCliRunSubcmdsUsageSpec]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine reaches_or_right ?_ ?_
  · -- Branch 1: `argc != 2` -> `cmp w0, #2; mov w0, #0x40; b.ne +0xe8; ret`.
    rw [sepConj_comm _ (⌜_⌝)]
    refine Reaches.pure_left fun hne2 => ?_
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm) (sepConj_mono_left _ hcode_dup)) ?_
    have hcmp_ne : (rb0.x0.truncate 32 != BitVec.truncate 32 2#64) = true :=
      bne_iff_ne.mpr hne2
    sym_steps
    refine with_cur_regs ?_
    intro r_ne2
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_
      (sepExists_intro
        (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp 96 ∗ (⌜rb'.x0 = 64#64⌝ ∗ stdoutStream [])) r_ne2)
    refine pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn r_ne2 ∗ StackBelow rb0.sp 96 ∗ stdoutStream []) ∗
          (FrcSubcmdsCtx pl ∗ CodeAtomLoaded frc_cli_run_subcmdsAtom pl)) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left rfl Entails.rfl))
  · -- Branch 2: `argc == 2`, empty table or unmatched/null `argv[1]`.
    refine reaches_pure_right ?_
    rintro ⟨hx0_w, hx2, hx3, hcmds_al, hcmds_bnd⟩
    sym_stack_alloc 96
    have hsp_add20 : (rb0.sp - 0x60#64) + 0x20#64 = rb0.sp - 0x40#64 := by bv_omega
    have hcmp_ne : (rb0.x0.truncate 32 != BitVec.truncate 32 2#64) = false := by
      simp [hx0_w]
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
    refine reaches_or_right ?_ ?_
    · -- Subbranch 2a: `entries = []` -> `cbz x3, +0xd4` -> epilogue with `x0 = 64#64`.
      rw [sepConj_comm _ (⌜_⌝)]
      refine Reaches.pure_left fun hnil => ?_
      have hx3_zero : rb0.x3 = 0#64 := by rw [hx3, hnil]; rfl
      refine Reaches.mono_pre (by
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ hcode_dup)) ?_
      rw [split_uninit96 (rb0.sp - 0x60#64)]
      rw [congrArg regsOwn (regs_eq_x2_x3 hx2 hx3_zero)]
      sym_steps to 0xd4
      refine with_cur_regs ?_
      intro r_nil
      refine Reaches.mono_pre ?_
        (subcmds_epilogue_at_0xd4 hcode rb0 r_nil 0 _ hsp0 hsp_bound
          ⟨rfl, rfl, rfl, rfl, rfl, hsp_add20, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (stdoutStream []) emp (fun rb' hx0 =>
            pure_sepConj_intro_left (by simpa [r_nil] using hx0) Entails.rfl))
      dsimp only [LocalSlotsUninit, SavedSpillSlots]; sep_cancel
    · -- Subbranch 2b: `argv[1]` present, either no match or first match has `fnAddr = 0#64`.
      refine reaches_exists_right fun argv1Ptr => ?_
      refine reaches_exists_right fun arg1 => ?_
      refine reaches_pure_right ?_
      rintro ⟨hx1_al, hx1_bnd, harg1_nul, harg1_len, hcases⟩
      cases hlen : entries.length with
      | zero =>
        have hx3_zero : rb0.x3 = 0#64 := by rw [hx3, hlen]
        refine Reaches.mono_pre (by
          refine Entails.trans (by sep_perm) (sepConj_mono_left _ hcode_dup)) ?_
        rw [split_uninit96 (rb0.sp - 0x60#64)]
        rw [congrArg regsOwn (regs_eq_x2_x3 hx2 hx3_zero)]
        sym_steps to 0xd4
        refine with_cur_regs ?_
        intro r_zero
        refine Reaches.mono_pre ?_
          (subcmds_epilogue_at_0xd4 hcode rb0 r_zero 0 _ hsp0 hsp_bound
            ⟨rfl, rfl, rfl, rfl, rfl, hsp_add20, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (stdoutStream []) emp (fun rb' hx0 =>
              pure_sepConj_intro_left (by simpa [r_zero] using hx0) Entails.rfl))
        dsimp only [LocalSlotsUninit, SavedSpillSlots]; sep_cancel
      | succ n' =>
        have hlen_pos : 0 < entries.length := by omega
        have hlen_eq0 : (BitVec.ofNat 64 entries.length == 0#64) = false :=
          beq_false_of_ne (by bv_omega)
        refine Reaches.mono_pre (by
          refine Entails.trans (by sep_perm) (sepConj_mono_left _ hcode_dup)) ?_
        rw [split_uninit96 (rb0.sp - 0x60#64)]
        rw [congrArg regsOwn (regs_eq_x2_x3 hx2 hx3)]
        sym_steps to 0x3c
        rcases hcases with hnomatch | ⟨idx, hidx, hmatch, hfirst, hfn_zero⟩
        · -- No entry matches `arg1`: loop to exhaustion and jump to `+0xd0`.
          refine with_cur_regs ?_
          intro r_lp
          refine Reaches.mono_pre ?_
            (subcmds_loop_nomatch_at_0x3c hcode hstreq hpl.ven_streq cmdsPtr argv1Ptr entries
              arg1 harg1_nul harg1_len hcmds_al hcmds_bnd hnomatch rb0 0 hsp0 hsp_bound
              (LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0 ∗ stdoutStream []) _ ?_
              entries.length 0 hlen_pos (Nat.zero_add _) r_lp
              ⟨rfl, rfl, rfl, rfl, rfl, hsp_add20, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rfl rfl (by dsimp [r_lp]; bv_omega))
          · dsimp only [LocalSlotsUninit, SavedSpillSlots]; sep_cancel
          · intro rb1 hf1
            refine Reaches.mono_pre ?_
              (subcmds_usage_at_0xd0 hcode rb0 rb1 0 _ hsp0 hsp_bound hf1
                (stdoutStream []) emp (fun rb' hx0 => pure_sepConj_intro_left hx0 Entails.rfl))
            sep_cancel
        · -- Matched entry `idx` has `fnAddr = 0#64`: `cbz x22, +0xd0` -> epilogue with `64#64`.
          refine with_cur_regs ?_
          intro r_lp
          refine Reaches.mono_pre ?_
            (subcmds_loop_match_at_0x3c hcode hstreq hpl.ven_streq cmdsPtr argv1Ptr entries
              idx hidx arg1 harg1_nul harg1_len hcmds_al hcmds_bnd hmatch hfirst rb0 0 hsp0 hsp_bound
              rb0.x5 rb0.x4
              (LocalSlotsUninit rb0 ∗ SavedSpillSlots rb0 ∗ stdoutStream []) _ ?_
              idx 0 (Nat.zero_add idx) r_lp
              ⟨rfl, rfl, rfl, rfl, rfl, hsp_add20, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rfl rfl rfl rfl (by dsimp [r_lp]; bv_omega))
          · dsimp only [LocalSlotsUninit, SavedSpillSlots]; sep_cancel
          · intro rb1 hf1 _ _ hx23_1
            have htbl_dup : FrcSubcmdTableOwn cmdsPtr entries ⊢
                (FrcSubcmdTableOwn cmdsPtr entries ∗
                  FrcSubcmdEntryOwn (cmdsPtr + BitVec.ofNat 64 (16 * idx)) (entries[idx]'hidx)) :=
              extract_pers_r (FrcSubcmdTableOwn_get cmdsPtr entries hidx)
            have hfn_addr_eq : cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 =
                cmdsPtr + BitVec.ofNat 64 (16 * idx + 8) := by bv_omega
            have hfn_load_bnd : (cmdsPtr + BitVec.ofNat 64 (16 * idx + 8)).toNat + 8 ≤ 2 ^ 64 := by
              bv_omega
            refine Reaches.mono_pre (by
              refine Entails.trans (by sep_perm)
                (sepConj_mono hcode_dup (sepConj_mono_left _ htbl_dup))) ?_
            dsimp only [FrcSubcmdEntryOwn]
            rw [hfn_addr_eq, hfn_zero]
            have hrb1_eq : rb1 = { rb1 with x23 := cmdsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 } := by
              cases rb1; simp only [MachineRegs.mk.injEq] at *; simp [hx23_1]
            rw [congrArg regsOwn hrb1_eq]
            sym_steps to 0xd0
            refine with_cur_regs ?_
            intro r_null
            refine Reaches.mono_pre ?_
              (subcmds_usage_at_0xd0 hcode rb0 r_null 0 _ hsp0 hsp_bound
                ⟨hf1.x24_eq, hf1.x25_eq, hf1.x26_eq, hf1.x27_eq, hf1.x28_eq, hf1.x29_eq, hf1.sp_eq,
                  hf1.d8_eq, hf1.d9_eq, hf1.d10_eq, hf1.d11_eq, hf1.d12_eq, hf1.d13_eq, hf1.d14_eq,
                  hf1.d15_eq⟩
                (stdoutStream []) emp (fun rb' hx0 => pure_sepConj_intro_left hx0 Entails.rfl))
            sep_cancel

/-- Symbol-addressed usage-exit (`64#64`) theorem for `frc_cli_run_subcmds`. -/
@[fn_spec "frc_cli_run_subcmds"]
public theorem frc_cli_run_subcmds_usage_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {fnCtx : SepProp} {maxIn maxOut : Nat}
    (hpl : FrcSubcmdsPlacement pl)
    (cmdsPtr : BitVec 64)
    (entries : List (FrcSubcmdEntry onExit pl m fnCtx maxIn maxOut)) :
    AbiCallOk onExit (pl.symAddr "frc_cli_run_subcmds")
      (FrcSubcmdsCtx pl)
      (frcCliRunSubcmdsUsageSpec cmdsPtr entries) := by
  rw [hpl.run_subcmds_sym]
  exact frc_cli_run_subcmds_usage_atom_ok hpl cmdsPtr entries

end VerifiedLibraries.FrcCli
