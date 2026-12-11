/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStart
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutCleanup

/-! # Granularity-Parameterized & `argc`/`argv`-Exposing `std::rt::lang_start_internal` (`LangStartAt`)

Generalizes `VerifiedLibraries.RustStd.Proofs.Rt.LangStart` to arbitrary `vg : VaGranularity`
(`vaSlotsAt vg 2`, `mmapAnonRwSpecAt vg`, `altStackAuxBound vg`) and exposes `ARGC`/`ARGV`
(`unixGlobalsAddr pl + 24#64` and `+ 32#64`) inside `main`'s precondition (`langStartMainArgsEnvPre`)
for `std::env::args_os()`. Exports `lang_start_internal_gen_at_sym_ok`,
`lang_start_internal_uninit_gen_at_sym_ok`, and `lang_start_internal_uninit_ready_at_sym_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem altStackInstalled_def_at (base : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64)) :
    altStackInstalled base auxPairs =
      (sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
        anonRange base (altStackTotalPgLen auxPairs)) := rfl

attribute [local irreducible] altStackInstalled langStartSigActionsPost

attribute [local simp]
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30
  errnoLocationSpec_frameX16 errnoLocationSpec_frameX30
  aarch64Cas8AcqSpec_frameX16 aarch64Cas8AcqSpec_frameX30

/-! ## 1. `(vg : VaGranularity)` Dependencies & `argc`/`argv`-Aware Contracts -/

/-- Every `VaGranularity`'s alternate-stack `AT_MINSIGSTKSZ` bound fits within `2 ^ 35`. -/
theorem altStackAuxBound_le_pow35 (vg : VaGranularity) : altStackAuxBound vg ≤ 2 ^ 35 := by
  cases vg <;> decide

/-- External `MuslRust` leaf `AbiCallOk` dependencies invoked by `lang_start_internal`,
    `make_handler(true)`, and `drop_handler` at virtual-address granularity `vg`. -/
structure LangStartMuslDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (calleeCtx : SepProp) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv dq1 dq2 : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) : Prop where
  poll_ok : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2)
  signal_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts)
  sysconf_ok : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)
  sigaction_query_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts)
  sigaction_set_ok : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)
  sigaltstack_query_ok : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx (sigaltstackQueryUossSpec {})
  sigaltstack_set_ok : ∀ (addr sz : BitVec 64), AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackSetNullSpec {} .full (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz))
  sigaltstack_disable_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackDisablePadSpec { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
      (altStackDataSize auxPairs))
  getauxval_ok : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
    (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs)
  mmap_ok : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg)
  mprotect_ok : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
    (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
    (munmapSpec (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
      (altStackTotalPgLen auxPairs - 4096))
  errno_ok : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)

/-- Lift `LangStartMuslDepsAt vg` along a persistent context entailment `ctx' ⊢ ctx`. -/
theorem LangStartMuslDepsAt.mono_ctx {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx ctx' : SepProp} [SepPersistent ctx']
    {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac} {thrByte : BitVec 8}
    {auxPairs : List (BitVec 64 × BitVec 64)} {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (hctx : ctx' ⊢ ctx)
    (d : LangStartMuslDepsAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2) :
    LangStartMuslDepsAt vg onExit pl ctx' tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2 where
  poll_ok := AbiCallOk.mono_ctx hctx d.poll_ok
  signal_ok acts := AbiCallOk.mono_ctx hctx (d.signal_ok acts)
  sysconf_ok := AbiCallOk.mono_ctx hctx d.sysconf_ok
  sigaction_query_ok acts := AbiCallOk.mono_ctx hctx (d.sigaction_query_ok acts)
  sigaction_set_ok acts bs := AbiCallOk.mono_ctx hctx (d.sigaction_set_ok acts bs)
  sigaltstack_query_ok := AbiCallOk.mono_ctx hctx d.sigaltstack_query_ok
  sigaltstack_set_ok addr sz := AbiCallOk.mono_ctx hctx (d.sigaltstack_set_ok addr sz)
  sigaltstack_disable_ok base := AbiCallOk.mono_ctx hctx (d.sigaltstack_disable_ok base)
  getauxval_ok := AbiCallOk.mono_ctx hctx d.getauxval_ok
  mmap_ok := AbiCallOk.mono_ctx hctx d.mmap_ok
  mprotect_ok := AbiCallOk.mono_ctx hctx d.mprotect_ok
  munmap_ok base := AbiCallOk.mono_ctx hctx (d.munmap_ok base)
  errno_ok := AbiCallOk.mono_ctx hctx d.errno_ok

/-- Runtime environment handed to `main` at `+0x390` (`blr x8`), exposing `ARGC` (`+24`) and `ARGV` (`+32`). -/
def langStartMainArgsEnvPre (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main

/-- Runtime environment returned by `main` when `main` initialized `STDOUT` (`Once = 0#32`). -/
def langStartMainArgsInitPost (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqTidOut dqLse dqOnce dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre postMainRest : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest

/-- Runtime environment returned by `main` when `STDOUT` was never initialized (`Once = 3#32`). -/
def langStartMainArgsUninitPost (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqTidOut dqLse dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (stdoutInitPre postMainRest : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest

/-- Shared `(vg : VaGranularity)` entry precondition for `std::rt::lang_start_internal`. -/
abbrev langStartEntryPreAt (vg : VaGranularity) (pl : LinkPlacement) (rb : MachineRegs)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧ rb.x4.truncate 32 = 0#32 ∧
    (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
  ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗
  vaSlotsAt vg 2 ∗ P_main

/-- Shared exit postcondition body (under `∃ₛ base`) for `std::rt::lang_start_internal`. -/
abbrev langStartExitPostAtCommon (pl : LinkPlacement) (rb' : MachineRegs)
    (tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdoutPost : SepProp) : SepProp :=
  ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
    base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixPostGlobals pl tp base argcVal argvVal dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost

/-- End-to-end `(vg : VaGranularity)` AAPCS64 contract for `std::rt::lang_start_internal` when
    `STDOUT` is initialized (or dummy-initialized during `rt::cleanup`). -/
def langStartInternalAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb => langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)

#derive_abi_frames langStartInternalAtSpec

/-- `(vg : VaGranularity)` contract for `std::rt::lang_start_internal` when `STDOUT` stays uninitialized (`3#32`). -/
def langStartInternalUninitAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))
  pre := fun rb => langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)

#derive_abi_frames langStartInternalUninitAtSpec

/-! ## 2. Shared `+0x000 .. +0x394` Prefix (`lang_start_init_reaches_at` + `step_main_blr`) -/

private theorem lang_start_init_and_main_at_reaches (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb : MachineRegs) (stackTail mainStack : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main mainPost : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hsp_al : rb.sp.toNat % 16 = 0) (hcap_544 : 544 ≤ stackTail) (hst_main : mainStack ≤ stackTail)
    (hx0 : rb.x0 = mainDataPtr) (hx1 : rb.x1 = vtablePtr)
    (hx2 : rb.x2 = argcVal) (hx3 : rb.x3 = argvVal) (hw4 : rb.x4.truncate 32 = 0#32)
    (hvtab_al : (vtablePtr + 40#64).toNat % 8 = 0) (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64) (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        mainPost)) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (langStartCodeCtx pl ∗ calleeCtx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + stackTail) ∗
        tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
        langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
        ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗
        vaSlotsAt vg 2 ∗ P_main)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x394#64⌝ ∗
        ∃ₛ rbM : MachineRegs, ∃ₛ base : BitVec 64,
          ⌜rbM.sp = sp0 ∧ rbM.x29 = sp0 + 160#64 ∧ RtSimdCalleeSaved rb rbM ∧
            rbM.x0.truncate 32 = retCode ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
            base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          langStartCodeCtx pl ∗ calleeCtx ∗ regsOwn rbM ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
          ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗ ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs ∗ mainPost) := by
  intro sp0; dsimp only [sp0]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  let ctxFull := langStartCodeCtx pl ∗ calleeCtx
  have hsub : ctxFull ⊢ calleeCtx := by dsimp [ctxFull]; sep_frame
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp [ctxFull, langStartCodeCtx]; sep_frame)
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hmake := AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp [ctxFull, langStartCodeCtx]; sep_frame)
    (make_handler_main_at_ok_of_deps vg onExit pl calleeCtx (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs
      hdeps.sigaltstack_query_ok hdeps.getauxval_ok hdeps.mmap_ok hdeps.mprotect_ok hdeps.sigaltstack_set_ok
      hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148)
  have hvtab_rb : (rb.x1 + 40#64).toNat % 8 = 0 := by rw [hx1]; exact hvtab_al
  have hinit := lang_start_init_reaches_at vg onExit pl ctxFull rb stackTail tp auxvPtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
    (ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗ P_main)
    hsp_al hcap_544 hw4 htls_al hlk.unix_align hlk.unix_bound_124 hvtab_rb he1 he2 haux_51 haux_nz haux_bnd hcas8_relax
    (AbiCallOk.mono_ctx hsub hdeps.poll_ok) (fun acts => AbiCallOk.mono_ctx hsub (hdeps.signal_ok acts))
    (AbiCallOk.mono_ctx hsub hdeps.sysconf_ok) (fun acts => AbiCallOk.mono_ctx hsub (hdeps.sigaction_query_ok acts))
    (fun acts actBs => AbiCallOk.mono_ctx hsub (hdeps.sigaction_set_ok acts actBs)) hmake
    hlk.ven_ls_7c hlk.ven_ls_b4 hlk.ven_ls_248 hlk.ven_ls_258 hlk.ven_ls_290
    hlk.ven_ls_2d8 hlk.ven_ls_308 hlk.ven_ls_318 hlk.ven_ls_374
  refine Reaches.trans (Reaches.mono_pre (by
      dsimp only [ctxFull, langStartCodeCtx, langStartCleanupCodeCtx, langStartUnixInitGlobals]
      rw [hx1]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hinit) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbC; apply Reaches.exists_left; intro base
  apply Reaches.pure_left; rintro ⟨hmid, hx0C, hx8C, hbase_min, hbase_pg, hbase_lim⟩
  have hblr := step_main_blr onExit pl ctxFull rb rbC stackTail mainStack tp mainDataPtr mainFnAddr retCode
    (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main) mainPost
    (ptsToUninit (rb.sp - 256#64) 160 ∗ langStartSavedRegs (rb.sp - 256#64) rb ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
      ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗ ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs)
    hsp_al hsp_cap hst_main hmid (hx0C.trans hx0) hx8C (AbiCallOk.mono_ctx hsub hmain)
  refine Reaches.trans (Reaches.mono_pre (by
      dsimp only [ctxFull, langStartMainArgsEnvPre, langStartMainEnvPre, langStartThreadInfoGlobals]
      rw [hx1, hx2, hx3]; sep_frame) hblr) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM
  apply Reaches.pure_left; rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM⟩
  have hpure : rbM.sp = rb.sp - 256#64 ∧ rbM.x29 = (rb.sp - 256#64) + 160#64 ∧ RtSimdCalleeSaved rb rbM ∧
      rbM.x0.truncate 32 = retCode ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT :=
    ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbM); refine Entails.trans ?_ (sepExists_intro _ base)
  dsimp only [ctxFull]; sep_frame

/-! ## 3. End-to-End `lang_start_internal` Proofs (Initialized & Generic Uninitialized `STDOUT`) -/

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` when `main` initializes `STDOUT`. -/
theorem lang_start_internal_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalAtSpec, langStartEntryPreAt, langStartExitPostAtCommon] at hcap ⊢
  obtain ⟨hcap_eq, hst544, hst_main, hst_cl⟩ := lang_start_stack_split hcap
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  have haux_35 := Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)
  have hpre1 := lang_start_init_and_main_at_reaches vg onExit pl calleeCtx rb stackTail mainStack
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
    (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)
    hlk hdeps hsp_al hst544 hst_main hx0 hx1 hx2 hx3 hw4 hvtab_al htls_al he1 he2 haux_51 haux_nz haux_bnd hmain
  refine Reaches.trans (Reaches.mono_pre (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hpre1) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM
  apply Reaches.exists_left; intro base; apply Reaches.pure_left
  rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  let ctxSub := CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗ calleeCtx
  have hsub : ctxSub ⊢ calleeCtx := by dsimp [ctxSub]; sep_frame
  have hcl := lang_start_cleanup_init_reaches onExit pl ctxSub rb rbM stackTail dropGlueStack tp 1#64 auxvPtr base
    dqTidOut dqLse dqCleanupVtab .full dqOnce dqPanic dqRoot dqPoison .full dqLibc dqAuxv
    lseFlag auxPairs lineWriterPre lineWriterPost
    (langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ postMainRest)
    hlk.toLangStartCleanupLinked hsp_al hsp_cap hst_cl (by decide) htls_al
    hbase_min hbase_pg hbase_lim haux_35 haux_nz haux_bnd hrbM_sp hrbM_fp hrbM_simd
    (AbiCallOk.mono_ctx hsub hdrop_glue) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
    (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcl)
  · dsimp only [ctxSub, langStartCodeCtx, langStartMainArgsInitPost, langStartMainInitPost,
      langStartCleanupPreCommon, langStartThreadInfoGlobals]; sep_frame
  · intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [hretM]; dsimp only [ctxSub, langStartCodeCtx, langStartCleanupPostCommon,
      langStartUnixPostGlobals, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen at hbase_lim ⊢
    have hpureOut : (retCode.signExtend 64 = retCode.signExtend 64) ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT :=
      ⟨rfl, hbase_min, hbase_pg, hbase_lim⟩
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ base); sep_frame

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal` (`STDOUT` initialized). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat) (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  rw [hlk.sym_lang_start]; exact lang_start_internal_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPre lineWriterPost
    postMainRest hlk hdeps hmain hdrop_glue

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal` (`STDOUT` initialized). -/
theorem lang_start_internal_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat) (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) :=
  AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_at_sym_ok vg appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPre lineWriterPost
      postMainRest hlk hdeps hmain hdrop_glue)

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` when `main` never initializes `STDOUT`. -/
theorem lang_start_internal_uninit_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) := by
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalUninitAtSpec, langStartEntryPreAt, langStartExitPostAtCommon] at hcap ⊢
  obtain ⟨hcap_eq, hst544, hst_main, hst_cl⟩ := lang_start_stack_split hcap
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  have haux_35 := Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)
  have hpre1 := lang_start_init_and_main_at_reaches vg onExit pl calleeCtx rb stackTail mainStack
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
    (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)
    hlk hdeps hsp_al hst544 hst_main hx0 hx1 hx2 hx3 hw4 hvtab_al htls_al he1 he2 haux_51 haux_nz haux_bnd hmain
  refine Reaches.trans (Reaches.mono_pre (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hpre1) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM
  apply Reaches.exists_left; intro base; apply Reaches.pure_left
  rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  let ctxSub := CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗ calleeCtx
  have hsub : ctxSub ⊢ calleeCtx := by dsimp [ctxSub]; sep_frame
  have hcl := lang_start_cleanup_uninit_reaches onExit pl ctxSub rb rbM stackTail initStack tp auxvPtr base
    dqLse dqCleanupVtab .full dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs stdoutInitPre stdoutInitPost
    (ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ postMainRest)
    hlk.toLangStartCleanupLinked hsp_al hsp_cap hst_cl hbase_min hbase_pg hbase_lim haux_35 haux_nz haux_bnd
    hrbM_sp hrbM_fp hrbM_simd (AbiCallOk.mono_ctx hsub hstdout_init) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
    (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcl)
  · dsimp only [ctxSub, langStartCodeCtx, langStartMainArgsUninitPost, langStartMainUninitPost,
      langStartCleanupPreCommon, langStartThreadInfoGlobals]; sep_frame
  · intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [hretM]; dsimp only [ctxSub, langStartCodeCtx, langStartCleanupPostCommon,
      langStartUnixPostGlobals, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen at hbase_lim ⊢
    have hpureOut : (retCode.signExtend 64 = retCode.signExtend 64) ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT :=
      ⟨rfl, hbase_min, hbase_pg, hbase_lim⟩
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ base); sep_frame

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal` (`STDOUT` uninitialized). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_uninit_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) := by
  rw [hlk.sym_lang_start]; exact lang_start_internal_uninit_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr
    vtablePtr mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPre stdoutInitPost
    postMainRest hlk hdeps hmain hstdout_init

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal` (`STDOUT` uninitialized). -/
theorem lang_start_internal_uninit_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) appCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) :=
  AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_uninit_at_sym_ok vg appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPre stdoutInitPost
      postMainRest hlk hdeps hmain hstdout_init)

/-! ## 4. Turnkey Uninitialized-`STDOUT` Cleanup Unifying Directly Into `langStartInternalAtSpec` -/

/-- Persistent code + `.rodata` atoms for `OnceLock<Stdout>::initialize` on uninitialized `STDOUT`. -/
def stdoutCleanupUninitCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdoutCleanupInitializeAtom pl ∗ CodeAtomLoaded stdoutCleanupClosureAtom pl ∗
  CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl ∗ RODataAtomLoaded stdoutCleanupVtableDataAtom pl

instance instSepPersistentStdoutCleanupUninitCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdoutCleanupUninitCodeCtx pl) := by unfold stdoutCleanupUninitCodeCtx; infer_instance

/-- Minimal static placement side-conditions for `OnceLock<Stdout>::initialize` beyond `LangStartLinked pl`. -/
structure StdoutCleanupUninitLinked (pl : LinkPlacement) : Prop extends LangStartLinked pl where
  stdout_bound48 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48
  ven_stdout_cl_out72 : pl.veneerAt stdoutCleanupInitializeAtom.id 0x40 = none
  ven_stdout_cl_once : pl.veneerAt stdoutCleanupInitializeAtom.id 0x54 = none

/-- Non-null `rb.x0 ≠ 0#64` contract for `OnceLock<Stdout>::initialize` (`cleanup`). -/
def onceLockStdoutCleanupInitNonnullSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 160
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToU8 rb.x0 .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl

#derive_abi_frames onceLockStdoutCleanupInitNonnullSpec

private theorem sp_sub64_bounds_at {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hbnd : 64 ≤ sp.toNat) :
    (sp - 64#64 + 8#64).toNat % 8 = 0 ∧ (sp - 64#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
      (sp - 64#64 + 32#64).toNat % 8 = 0 ∧ (sp - 64#64 + 32#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 64 ≤ sp.toNat; omega))]; rfl
  have hadd8 : (sp - 64#64 + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hadd32 : (sp - 64#64 + 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem split_u64_pair_at (addr off1 off2 v1 v2 : BitVec 64) (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by simp only [length_leBytes64]; decide
  rw [ptsTo_append hbnd, show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl, BitVec.add_assoc, heq]; rfl

private theorem cleanup_reaches_pure_4th_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]; exact Reaches.pure_left h

private def StdoutCleanupVtabSlotAt (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x20#64) .discarded (pl.atomAddr stdoutCleanupClosureAtom.id)

/-- Proof of `onceLockStdoutCleanupInitNonnullSpec` without `RustStdPlacement pl`. -/
theorem stdout_cleanup_initialize_nonnull_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse : Dfrac) (lseFlag : BitVec 8) (hlk : StdoutCleanupUninitLinked pl)
    (hcl_code : ctx ⊢ langStartCleanupCodeCtx pl) (hst_code : ctx ⊢ stdoutCleanupUninitCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_clos : ctx ⊢ CodeAtomLoaded stdoutCleanupClosureAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hvtab : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableDataAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_once : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hven_out72 := hlk.ven_stdout_cl_out72; have hven_once := hlk.ven_stdout_cl_once
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [onceLockStdoutCleanupInitNonnullSpec]
  apply Reaches.assert_pure (φ := rb.x0 ≠ 0#64) (by sep_frame); intro hflag_ne
  have hctx_dup : ctx ⊢ ctx ∗ StdoutCleanupVtabSlotAt pl := Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
    (sepConj_mono_right _ (Entails.trans hvtab (stdoutCleanupVtable_fnMut_slot pl)))
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp 160 ∗ ptsToU8 rb.x0 .full 0#8 ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutCleanupVtabSlotAt pl ∗ StdoutPayloadZero pl)
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  have honce_al := stdoutGlobal_once_align hlk.stdout_align hlk.stdout_bound48
  sym_steps 1; rw [resolve_stdoutGlobal56 pl]; sym_steps 2; sym_stack_alloc 64
  have ⟨henv_al, henv_16, hcl_al, hcl_8⟩ := sp_sub64_bounds_at hsp hsp_bound; sym_steps
  have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl); sym_call hout72
  have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
  have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 64#64, x29 := rb.sp - 64#64 + 48#64 } := by
    cases rb_ret; cases hcs72; subst_vars; rfl
  conv => arg 3; rw [hrb72]
  refine cleanup_reaches_pure_4th_at fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, hx9_eq, _, _⟩ => ?_
  dsimp only at hx3_eq hx8_eq hx9_eq; try rw [resolve_stdoutGlobal0 pl] at hx8_eq
  sym_steps; rw [hx3_eq, hx8_eq, hx9_eq, split_u64_pair_at (rb.sp - 64#64) 8#64 16#64 _ _ rfl]
  have hsub16 : rb.sp - 64#64 + 48#64 - 16#64 = rb.sp - 64#64 + 32#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h24_8 : rb.sp - 64#64 + 24#64 + 8#64 = rb.sp - 64#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h32_8 : rb.sp - 64#64 + 32#64 + 8#64 = rb.sp - 64#64 + 40#64 := by rw [BitVec.add_assoc]; rfl
  simp only [hsub16, h24_8, h32_8]
  have hclos_ok := stdout_cleanup_closure_atom_ok (onExit := onExit) (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 hcode_clos
  have honce_ok := once_call_incomplete_builtins_sym_ok (stdoutGlobalAddr pl + 56#64) (rb.sp - 64#64 + 32#64)
    (pl.atomAddr stdoutCleanupVtableDataAtom.id) (pl.atomAddr stdoutCleanupClosureAtom.id) dqLse .discarded lseFlag 0
    (stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
    (stdoutCleanupClosurePost pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel hcode_once hcode_cas hcode_swp
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hclos_ok
  dsimp only [StdoutCleanupVtabSlotAt]
  have h8_8 : (rb.sp - 64#64 + 8#64) + 8#64 = rb.sp - 64#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (P' := stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 ∗ ?_)
    (by dsimp only [stdoutCleanupClosurePre, ptsToU64, stdoutGlobalAddr]; rw [h8_8]
        refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left
          ⟨hcl_al, hcl_8, henv_al, henv_16, hflag_ne, hlk.stdout_align, hlk.stdout_bound48⟩ Entails.rfl) Entails.rfl)
        sep_frame; exact Entails.rfl) ?_
  have hcode_ext : ctx ∗ ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 32#64) .discarded
      (pl.atomAddr stdoutCleanupClosureAtom.id) ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
    Entails.trans (by sep_cancel) hcode
  sym_call honce_ok; dsimp only [stdoutCleanupClosurePost]; sym_steps; sym_stack_free; sym_ret

/-- Repackage `StdoutPayloadDummy pl` into `stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl`. -/
theorem stdoutPayloadDummy_to_cleaned (pl : LinkPlacement) :
    StdoutPayloadDummy pl ⊢ stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl := by
  dsimp only [StdoutPayloadDummy, stdoutReentrantLockUnlocked, stdoutLineWriterCleaned]
  let base := stdoutGlobalAddr pl
  change (ptsTo base .full (List.replicate 32 0#8) ∗ ptsToU64 (base + 32#64) .full 1#64 ∗
      ptsToU64 (base + 40#64) .full 0#64 ∗ ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8)) ⊢ _
  have hrep32 : List.replicate 32 (0#8 : BitVec 8) =
      (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64) ++ leBytes64 0#64 := by decide
  have hsplit24 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64).length = 24#64 from rfl] at hsplit24
  have hsplit16 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32) (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32).length = 16#64 from rfl] at hsplit16
  have hsplit12 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32).length = 12#64 from rfl] at hsplit12
  have hsplit8 := ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl] at hsplit8
  rw [hrep32, hsplit24, hsplit16, hsplit12, hsplit8]
  have hm48 := ptsTo_append (addr := base + 48#64) (dq := .full) (bs1 := [0#8]) (bs2 := List.replicate 7 0#8) (by decide)
  rw [show base + 48#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = base + 49#64 by
    simp only [List.length_singleton, BitVec.add_assoc]; rfl] at hm48
  have hm40 := ptsTo_append (addr := base + 40#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := [0#8] ++ List.replicate 7 0#8) (by decide)
  rw [show base + 40#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 48#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm40
  have hm32 := ptsTo_append (addr := base + 32#64) (dq := .full)
    (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)) (by decide)
  rw [show base + 32#64 + BitVec.ofNat 64 (leBytes64 1#64).length = base + 40#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm32
  have hm24 := ptsTo_append (addr := base + 24#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64 ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8))) (by decide)
  rw [show base + 24#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 32#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm24
  dsimp only [ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans ?_ (sepConj_mono_right _ (Entails.trans
    (pure_sepConj_intro_left (φ := (List.replicate 7 (0#8 : BitVec 8)).length = 7) rfl Entails.rfl)
    (sepExists_intro (fun padBs => ⌜padBs.length = 7⌝ ∗
      ptsTo (base + 24#64) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs))
      (List.replicate 7 0#8))))
  simp only [← List.append_assoc] at hm24 hm32 hm40; rw [hm24, hm32, hm40, hm48]; sep_cancel

private theorem sp_sub96_aligned_and_flag_ne_at {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hcap : 96 ≤ sp.toNat) :
    (sp - 96#64).toNat % 16 = 0 ∧ (sp - 96#64) + 60#64 ≠ 0#64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp.toNat; omega))]; rfl
  refine ⟨by omega, fun heq => ?_⟩
  have h0 : ((sp - 96#64) + 60#64).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, hsub, show (60#64 : BitVec 64).toNat = 60 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega

private theorem resolve_stdoutGlobal_off_at (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) off =
      stdoutGlobalAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, stdoutGlobalAddr]

private theorem readSlice16_word0_at (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8_at (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

private def rtCleanupUninitSeqPreAt (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl ∗ dropPre

private def rtCleanupUninitSeqPostAt (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPost : SepProp) : SepProp :=
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl ∗ dropPost

set_option maxHeartbeats 400000 in
private theorem rt_cleanup_closure_uninit_seq_at_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPre dropPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec handlerVal 304
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPre)
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPost)))
    (hven_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none) (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec closurePtr (96 + Nat.max 160 304)
        (rtCleanupUninitSeqPreAt pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPre)
        (rtCleanupUninitSeqPostAt pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPost)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [onceClosureSpec, rtCleanupUninitSeqPreAt, rtCleanupUninitSeqPostAt]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64)
    (by sep_frame); rintro ⟨hcl_al, hstd_al, hstd_bnd, hunix_al, hunix_bnd⟩
  apply Reaches.assert_pure (φ := 96 + Nat.max 160 304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  obtain ⟨hsp96, hflag_ne⟩ := sp_sub96_aligned_and_flag_ne_at hsp (by omega)
  have hstd56_al : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 := by
    have hlt56 : (stdoutGlobalAddr pl).toNat + 56 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (56#64 : BitVec 64).toNat = 56 from rfl, Nat.mod_eq_of_lt hlt56]; omega
  have hhand_al : (unixGlobalsAddr pl + 80#64).toNat % 8 = 0 := by
    have hlt80 : (unixGlobalsAddr pl).toNat + 80 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl, Nat.mod_eq_of_lt hlt80]; omega
  rw [hx0]; sym_stack_alloc 96; sym_steps 10; sym_branch hbne_opt
  sym_steps 2; simp only [resolve_stdoutGlobal_off_at, show (BitVec.ofInt 64 56) = 56#64 from rfl]
  sym_steps 1; sym_branch hcbnz_once; sym_steps 1; norm_regs; sym_call hinit; sym_steps 1; sym_branch htbz_init
  sym_steps 3; norm_regs; sym_call hdrop; sym_steps 6; sym_stack_free
  simp only [readSlice16_word0_at, readSlice16_word8_at]; sym_ret

private theorem base_add_4096_ne_zero_at {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) : base + 4096#64 ≠ 0#64 := by
  intro heq; have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin; have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega

private theorem drop_anon_left_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {len : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ anonRange addr len ∗ R) (h : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left R (anonRange_drop addr len))
    (Entails.trans (bupd_frame_r emp R) (by rw [emp_sepConj]; exact Entails.rfl)))) h

/-- Unified convenience contract for `std::rt::lang_start_internal` at granularity `vg` when `main`
    exits without ever initializing `STDOUT` (`Once = 3#32`, `StdoutPayloadZero pl`), producing the
    exact same `langStartInternalAtSpec vg` postcondition as the initialized-`STDOUT` path. -/
theorem lang_start_internal_uninit_ready_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hlk : StdoutCleanupUninitLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  have hdup_ls : appCtx ⊢ langStartCodeCtx pl ∗ appCtx :=
    Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode)
  have hcl_code : appCtx ⊢ langStartCleanupCodeCtx pl := Entails.trans hcode (by dsimp only [langStartCodeCtx]; sep_cancel)
  rw [hlk.sym_lang_start]
  refine AbiCallOk.conseq (spec := langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal
      argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack 160 P_main lineWriterPost postMainRest)
    (by change 256 + max 544 (max mainStack (192 + max 160 304)) ≤
          256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (AbiCallOk.mono_ctx hdup_ls ?_)
  intro rb cap hsp_al hcap; dsimp only [langStartInternalAtSpec, langStartEntryPreAt, langStartExitPostAtCommon] at hcap ⊢
  have ⟨hcap_eq, hst544, hst_main, hst_cl⟩ :
      cap = 256 + (cap - 256) ∧ 544 ≤ cap - 256 ∧ mainStack ≤ cap - 256 ∧ 192 + 304 ≤ cap - 256 := by
    change 256 + max 544 (max mainStack (192 + max 160 304)) ≤ cap at hcap; omega
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  have haux_35 := Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)
  have hpre1 := lang_start_init_and_main_at_reaches vg onExit pl appCtx rb stackTail mainStack
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
    (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag
      (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest))
    hlk.toLangStartLinked hdeps hsp_al hst544 hst_main hx0 hx1 hx2 hx3 hw4 hvtab_al htls_al he1 he2 haux_51 haux_nz haux_bnd hmain
  refine Reaches.trans (Reaches.mono_pre (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hpre1) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM; apply Reaches.exists_left; intro base
  apply Reaches.pure_left; rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  rw [show langStartCodeCtx pl =
      (CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗ langStartCleanupCodeCtx pl) from rfl]
  let ctxFull := langStartCleanupCodeCtx pl ∗ appCtx; have hsub : ctxFull ⊢ appCtx := by dsimp only [ctxFull]; sep_frame
  have hsp0_al8 : (rb.sp - 256#64).toNat % 8 = 0 := by
    let M := 2 ^ 64; have _ : rb.sp.toNat < M := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ rb.sp.toNat; omega)),
      show (256#64 : BitVec 64).toNat = 256 from rfl]; omega
  have hbase_ne0 := base_add_4096_ne_zero_at hbase_min hbase_lim
  have hinit := AbiCallOk.mono_ctx hsub
    (stdout_cleanup_initialize_nonnull_atom_ok (onExit := onExit) (dfracHalf dqLse) lseFlag hlk hcl_code hst_code)
  have hdrop_call := drop_handler_active_call_ok (ctx := ctxFull) tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
      (drop_handler_active_ok_of_deps onExit pl ctxFull tp (pl.symAddr "__libc") auxvPtr base
        (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
        (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok) (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
        (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
        (AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
          (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq))
        (AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
          (aarch64_cas8_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#64 hlk.sym_cas8_acq))
        (AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
          (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel))
        hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68 hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4))
  let dropCorePre := let pgLen := altStackTotalPgLen auxPairs
    ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗ ErrnoOwn ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let dropCorePost := tpidrOwn .discarded tp ∗ ErrnoOwn ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  have hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctxFull (dropHandlerCallSpec (base + 4096#64) 304
      (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePre)
      (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePost)) := by
    refine AbiCallOk.conseq (Nat.le_refl 304) ?_ ?_ hdrop_call
    · intro r; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre, dropHandlerMutexSep,
        dropCorePre, langStartThreadInfoGlobals]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
    · intro r r'; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPost, dropHandlerMutexSep,
        dropCorePost, langStartThreadInfoGlobals]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  have hclos_raw := rt_cleanup_closure_uninit_seq_at_ok (rb.sp - 256#64) ((rb.sp - 256#64) + 156#64) (base + 4096#64)
    .full .full (dfracHalf dqLse) lseFlag dropCorePre dropCorePost
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_cancel) hinit hdrop hlk.ven_cl_1bc hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : (rb.sp - 256#64).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hsp0_al8, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_35, haux_nz, haux_bnd⟩
  let clPre := ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ StdoutPayloadZero pl ∗ tpidrOwn .discarded tp ∗ ErrnoOwn ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let clPost := ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ dropCorePost
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctxFull
      (onceClosureSpec (rb.sp - 256#64) (96 + Nat.max 160 304)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗ ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗ ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPost)) := by
    refine AbiCallOk.conseq (Nat.le_refl (96 + Nat.max 160 304)) ?_ ?_ hclos_raw
    · intro r; dsimp only [onceClosureSpec, rtCleanupUninitSeqPreAt, dropCorePre, clPre]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢; sep_frame
    · intro r r'; dsimp only [onceClosureSpec, rtCleanupUninitSeqPostAt, clPost]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stdoutPayloadDummy_to_cleaned pl))))))) ?_
      sep_frame
  have honce := once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctxFull)
    (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max 160 304) _ _ hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame) (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame) hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn
  have hcas8_ep := AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  rw [altStackInstalled_def_at base auxPairs]
  refine drop_anon_left_at (addr := base) (len := altStackTotalPgLen auxPairs) (by sep_frame; exact Entails.rfl) ?_
  let restTail := CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗ MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗ ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
    langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ lineWriterPost ∗ postMainRest
  refine Reaches.mono_pre
    (by dsimp only [ctxFull, langStartCleanupCodeCtx, langStartMainArgsUninitPost, langStartMainUninitPost,
          langStartThreadInfoGlobals, clPre, restTail]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
    (Reaches.mono_post ?_ (lang_start_cleanup_reaches onExit pl ctxFull rb rbM stackTail (96 + Nat.max 160 304)
      tp (pl.atomAddr rtCleanupClosureAtom.id) dqLse dqCleanupVtab lseFlag clPre clPost restTail
      hsp_al hsp_cap (by change 96 + (96 + 304) ≤ stackTail; omega) hlk.cleanup_align hlk.unix_align hlk.unix_bound
      hrbM_sp hrbM_fp hrbM_simd honce (AbiCallOk.mono_ctx hsub hdeps.errno_ok) hcas8_ep
      hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0))
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  rw [hretM]; dsimp only [ctxFull, langStartCleanupCodeCtx, langStartCodeCtx, clPost, dropCorePost,
    langStartUnixPostGlobals, langStartThreadInfoGlobals, restTail]
  generalize altStackTotalPgLen auxPairs = pgLen at hbase_lim ⊢
  have hpureOut : (retCode.signExtend 64 = retCode.signExtend 64) ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT := ⟨rfl, hbase_min, hbase_pg, hbase_lim⟩
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ base); sep_frame

end VerifiedLibraries.RustStd

end
