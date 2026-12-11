/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartCleanup

/-! # Rust `std::rt::lang_start_internal` End-to-End Proofs (`LangStart`)

Joins `lang_start_init_reaches` (`+0x000 .. +0x390`), the indirect `main` vtable call `blr x8` at
`+0x390`, and `lang_start_cleanup_{init,uninit}_reaches` (`+0x394 .. +0x3ec`) into full AAPCS64
`AbiCallOk` contracts for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local irreducible] altStackInstalled langStartSigActionsPost

/-- Persistent code + GOT context for the full `std::rt::lang_start_internal` execution. -/
def langStartCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded makeHandlerAtom pl ∗
  CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
  langStartCleanupCodeCtx pl

instance instSepPersistentLangStartCodeCtx (pl : LinkPlacement) :
    SepPersistent (langStartCodeCtx pl) := by
  unfold langStartCodeCtx; infer_instance

/-- Static symbol, alignment, bounds, and non-veneer placement invariants for
    `std::rt::lang_start_internal` (`init` + `main` callback + `cleanup`). -/
structure LangStartLinked (pl : LinkPlacement) : Prop extends LangStartCleanupLinked pl where
  sym_lang_start :
    pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal" =
      pl.atomAddr langStartInternalAtom.id
  sym_cas8_relax : pl.symAddr "__aarch64_cas8_relax" = pl.atomAddr aarch64_cas8_relaxAtom.id
  unix_bound_124 : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64
  ven_ls_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none
  ven_ls_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none
  ven_ls_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none
  ven_ls_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none
  ven_ls_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none
  ven_ls_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none
  ven_ls_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none
  ven_ls_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none
  ven_ls_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none
  ven_mk_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none
  ven_mk_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none
  ven_mk_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none
  ven_mk_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none
  ven_mk_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none

/-- External `MuslRust` leaf `AbiCallOk` dependencies invoked by `lang_start_internal`,
    `make_handler(true)`, and `drop_handler`. -/
structure LangStartMuslDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv dq1 dq2 : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) : Prop where
  poll_ok : AbiCallOk onExit (pl.symAddr "poll") calleeCtx
    (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2)
  signal_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "signal") calleeCtx
      (signalSpec pl dqThr thrByte acts)
  sysconf_ok : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx
    (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)
  sigaction_query_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionQueryOldOwnUninitSpec acts)
  sigaction_set_ok : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)
  sigaltstack_query_ok : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackQueryUossSpec {})
  sigaltstack_set_ok : ∀ (addr sz : BitVec 64),
    AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackSetNullSpec {} .full
        (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz))
  sigaltstack_disable_ok : ∀ base : BitVec 64,
    AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs))
  getauxval_ok : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
    (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs)
  mmap_ok : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec
  mprotect_ok : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
    (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ base : BitVec 64,
    AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096))
  errno_ok : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)

/-- AAPCS64 contract for the indirect `&dyn Fn() -> i32` vtable callback invoked via `blr x8` at
    `+0x390` of `lang_start_internal` (`x0 = mainDataPtr`, returning 32-bit `w0 = retCode`). -/
def langStartMainCallbackSpec (mainDataPtr : BitVec 64) (retCode : BitVec 32)
    (mainStack : Nat) (mainPre mainPost : SepProp) : AbiSpec where
  stackNeed := mainStack
  pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
  post := fun _ rb' => ⌜rb'.x0.truncate 32 = retCode⌝ ∗ mainPost

#derive_abi_frames langStartMainCallbackSpec

/-- Initial zero-initialized Unix runtime globals consumed at `lang_start_internal` entry. -/
def langStartUnixInitGlobals (pl : LinkPlacement) (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

/-- Final Unix runtime globals after `lang_start_internal` cleanup and epilogue. -/
def langStartUnixPostGlobals (pl : LinkPlacement) (tp base argcVal argvVal : BitVec 64)
    (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

/-- Linear + fractional runtime environment handed to `main` at `+0x390` (`blr x8`), including
    TLS `current::id::ID = 1#64`, LSE flag, `GLOBAL_PANIC_COUNT = 0#64`, `__libc.page_size`,
    `ErrnoOwn`, standard streams `0/1/2`, and caller payload `P_main`. -/
def langStartMainEnvPre (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main

/-- Runtime environment returned by `main` when `main` initialized `STDOUT` (`state = 0#32`). -/
def langStartMainInitPost (pl : LinkPlacement) (tp : BitVec 64)
    (dqTidOut dqLse dqOnce dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre postMainRest : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest

/-- Runtime environment returned by `main` when `STDOUT` was never initialized (`state = 3#32`). -/
def langStartMainUninitPost (pl : LinkPlacement) (tp : BitVec 64)
    (dqTidOut dqLse dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (stdoutInitPre postMainRest : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ postMainRest

/-- Shared entry precondition for `std::rt::lang_start_internal` (`init` and `uninit` variants). -/
abbrev langStartEntryPre (pl : LinkPlacement) (rb : MachineRegs)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x4.truncate 32 = 0#32 ∧
    (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
  ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlots 2 ∗ P_main

/-- Shared exit postcondition body (under `∃ₛ base`) for `std::rt::lang_start_internal`. -/
abbrev langStartExitPostCommon (pl : LinkPlacement) (rb rb' : MachineRegs)
    (tp auxvPtr vtablePtr mainFnAddr base : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdoutPost : SepProp) : SepProp :=
  ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
    base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixPostGlobals pl tp base rb.x2 rb.x3 dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost

/-- End-to-end AAPCS64 contract for `std::rt::lang_start_internal` when `main` initializes `STDOUT`
    (e.g. `LineCountCli`'s `print_u64`), flushing/dropping `LineWriter<StdoutRaw>` and tearing down
    the alternate signal stack during `rt::cleanup`. -/
def langStartInternalSpec (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb => langStartEntryPre pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun rb rb' => ∃ₛ base : BitVec 64,
    langStartExitPostCommon pl rb rb' tp auxvPtr vtablePtr mainFnAddr base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)

#derive_abi_frames langStartInternalSpec

/-- End-to-end AAPCS64 contract for `std::rt::lang_start_internal` when `main` never initializes
    `STDOUT` (`ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32`). -/
def langStartInternalUninitSpec (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))
  pre := fun rb => langStartEntryPre pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun rb rb' => ∃ₛ base : BitVec 64,
    langStartExitPostCommon pl rb rb' tp auxvPtr vtablePtr mainFnAddr base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)

#derive_abi_frames langStartInternalUninitSpec

private theorem with_regs_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rb ∗ rest)
    (k : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (k rb rfl)

/-- Step `+0x390: blr x8` of `lang_start_internal` and execute `mainFnAddr` under
    `langStartMainCallbackSpec`, landing at `+0x394` with `sp`, `x29`, and `RtSimdCalleeSaved`
    preserved and `rbM.x0.truncate 32 = retCode`. -/
theorem step_main_blr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbC : MachineRegs) (stackTail mainStack : Nat)
    (tp mainDataPtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (mainPre mainPost rest : SepProp)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hst_main : mainStack ≤ stackTail)
    (hmid : langStartMidRegs rb rbC (rb.sp - 256#64) tp)
    (hx0C : rbC.x0 = mainDataPtr) (hx8C : rbC.x8 = mainFnAddr)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack mainPre mainPost)) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x390#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbC ∗
        StackBelow sp0 stackTail ∗ mainPre ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x394#64⌝ ∗
        ∃ₛ rbM : MachineRegs,
          ⌜rbM.sp = sp0 ∧ rbM.x29 = sp0 + 160#64 ∧ RtSimdCalleeSaved rb rbM ∧
            rbM.x0.truncate 32 = retCode⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbM ∗
          StackBelow sp0 stackTail ∗ mainPost ∗ rest) := by
  intro sp0; dsimp only [sp0]
  have hsp0_al16 : (rb.sp - 256#64).toNat % 16 = 0 := by
    let M := 2 ^ 64; have _ : rb.sp.toNat < M := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 256) % 16 = 0; omega
  rcases hmid with ⟨hrbC_sp, hrbC_fp, _, _, _, _, _, hrbC_simd⟩
  have hrbC_eq : rbC = { rbC with sp := rb.sp - 256#64, x0 := mainDataPtr, x8 := mainFnAddr } := by
    cases rbC; dsimp only at hrbC_sp hx0C hx8C; subst hrbC_sp hx0C hx8C; rfl
  conv => arg 3; rw [hrbC_eq]
  sym_steps 1; norm_regs
  refine with_regs_front (by sep_frame; exact Entails.rfl) fun rb_blr hrb_blr => ?_
  have hblr_sp : rb_blr.sp = rb.sp - 256#64 := by subst hrb_blr; rfl
  have hblr_x0 : rb_blr.x0 = mainDataPtr := by subst hrb_blr; rfl
  have hblr_x29 : rb_blr.x29 = rbC.x29 := by subst hrb_blr; rfl
  have hblr_x30 : rb_blr.x30 = pl.atomAddr langStartInternalAtom.id + 0x394#64 := by subst hrb_blr; rfl
  have hblr_simd : RtSimdCalleeSaved rbC rb_blr := by subst hrb_blr; exact {}
  have hcall := hmain rb_blr stackTail (by rw [hblr_sp]; exact hsp0_al16) hst_main
  have hpre_frame :
      (regsOwn rb_blr ∗ (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗
        StackBelow (rb.sp - 256#64) stackTail ∗ mainPre ∗ rest)) ⊢
      ((calleeCtx ∗ regsOwn rb_blr ∗ StackBelow rb_blr.sp stackTail ∗
          (langStartMainCallbackSpec mainDataPtr retCode mainStack mainPre mainPost).pre rb_blr) ∗
        (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ rest)) := by
    dsimp only [langStartMainCallbackSpec]; rw [hblr_sp, hblr_x0]; sep_frame
  refine Reaches.mono_pre hpre_frame ?_
  refine ReachesAt.to_reaches
    (ReachesAt.frame (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ rest) hcall) ?_
  rw [hblr_x30, sepExists_sepConj_left]; refine Reaches.exists_left fun rbM => ?_
  dsimp only [langStartMainCallbackSpec]
  apply Reaches.assert_pure (φ := CalleeSavedPreserved rb_blr rbM ∧ rbM.x0.truncate 32 = retCode)
    (by sep_frame)
  rintro ⟨hcsM, hretM⟩
  have hpureM : rbM.sp = rb.sp - 256#64 ∧ rbM.x29 = (rb.sp - 256#64) + 160#64 ∧
      RtSimdCalleeSaved rb rbM ∧ rbM.x0.truncate 32 = retCode := by
    refine ⟨hcsM.sp_eq.trans hblr_sp, hcsM.x29_eq.trans (hblr_x29.trans hrbC_fp), ?_, hretM⟩
    exact RtSimdCalleeSaved.step_cs (hrbC_simd.trans hblr_simd) hcsM {}
  refine Reaches.mono_pre ?_
    (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbM); rw [hblr_sp]; sep_frame

/-- Shared `+0x000 .. +0x394` prefix (`lang_start_init_reaches` + `step_main_blr`) for any `mainPost`. -/
private theorem lang_start_init_and_main_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb : MachineRegs) (stackTail mainStack : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (P_main mainPost : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hsp_al : rb.sp.toNat % 16 = 0) (hcap_544 : 544 ≤ stackTail) (hst_main : mainStack ≤ stackTail)
    (hx0 : rb.x0 = mainDataPtr) (hx1 : rb.x1 = vtablePtr) (hw4 : rb.x4.truncate 32 = 0#32)
    (hvtab_al : (vtablePtr + 40#64).toNat % 8 = 0)
    (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        mainPost)) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (langStartCodeCtx pl ∗ calleeCtx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + stackTail) ∗
        tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
        langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
        ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlots 2 ∗ P_main)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x394#64⌝ ∗
        ∃ₛ rbM : MachineRegs, ∃ₛ base : BitVec 64,
          ⌜rbM.sp = sp0 ∧ rbM.x29 = sp0 + 160#64 ∧ RtSimdCalleeSaved rb rbM ∧
            rbM.x0.truncate 32 = retCode ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
            base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          langStartCodeCtx pl ∗ calleeCtx ∗ regsOwn rbM ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗ ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
          ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs ∗ mainPost) := by
  intro sp0; dsimp only [sp0]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  let ctxFull := langStartCodeCtx pl ∗ calleeCtx
  have hsub : ctxFull ⊢ calleeCtx := by dsimp [ctxFull]; sep_frame
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCodeCtx]; sep_frame)
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hmake_raw := make_handler_main_ok_of_deps onExit pl calleeCtx (pl.symAddr "__libc") auxvPtr
    .full .full dqLibc dqAuxv auxPairs
    hdeps.sigaltstack_query_ok hdeps.getauxval_ok hdeps.mmap_ok hdeps.mprotect_ok hdeps.sigaltstack_set_ok
    hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148
  have hmake := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCodeCtx]; sep_frame) hmake_raw
  have hvtab_rb : (rb.x1 + 40#64).toNat % 8 = 0 := by rw [hx1]; exact hvtab_al
  have hinit := lang_start_init_reaches onExit pl ctxFull rb stackTail tp auxvPtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
    (ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
      langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      P_main)
    hsp_al hcap_544 hw4 htls_al hlk.unix_align hlk.unix_bound_124 hvtab_rb he1 he2
    haux_51 haux_nz haux_bnd hcas8_relax
    (AbiCallOk.mono_ctx hsub hdeps.poll_ok)
    (fun acts => AbiCallOk.mono_ctx hsub (hdeps.signal_ok acts))
    (AbiCallOk.mono_ctx hsub hdeps.sysconf_ok)
    (fun acts => AbiCallOk.mono_ctx hsub (hdeps.sigaction_query_ok acts))
    (fun acts actBs => AbiCallOk.mono_ctx hsub (hdeps.sigaction_set_ok acts actBs)) hmake
    hlk.ven_ls_7c hlk.ven_ls_b4 hlk.ven_ls_248 hlk.ven_ls_258 hlk.ven_ls_290
    hlk.ven_ls_2d8 hlk.ven_ls_308 hlk.ven_ls_318 hlk.ven_ls_374
  refine Reaches.trans (Reaches.mono_pre ?_ hinit) fun _ => ?_
  · dsimp only [ctxFull, langStartCodeCtx, langStartCleanupCodeCtx, langStartUnixInitGlobals]
    rw [hx1]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  apply Reaches.pure_left; rintro rfl
  apply Reaches.exists_left; intro rbC; apply Reaches.exists_left; intro base
  apply Reaches.pure_left; rintro ⟨hmid, hx0C, hx8C, hbase_min, hbase_pg, hbase_lim⟩
  have hx0C' : rbC.x0 = mainDataPtr := hx0C.trans hx0
  have hblr := step_main_blr onExit pl ctxFull rb rbC stackTail mainStack
    tp mainDataPtr mainFnAddr retCode
    (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
    mainPost
    (ptsToUninit (rb.sp - 256#64) 160 ∗ langStartSavedRegs (rb.sp - 256#64) rb ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
      ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗ ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
      ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs)
    hsp_al hsp_cap hst_main hmid hx0C' hx8C (AbiCallOk.mono_ctx hsub hmain)
  refine Reaches.trans (Reaches.mono_pre ?_ hblr) fun _ => ?_
  · dsimp only [ctxFull, langStartMainEnvPre, langStartThreadInfoGlobals]
    rw [hx1]; sep_frame
  apply Reaches.pure_left; rintro rfl
  apply Reaches.exists_left; intro rbM
  apply Reaches.pure_left; rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM⟩
  have hpure : rbM.sp = rb.sp - 256#64 ∧ rbM.x29 = (rb.sp - 256#64) + 160#64 ∧
      RtSimdCalleeSaved rb rbM ∧ rbM.x0.truncate 32 = retCode ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT :=
    ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  refine Reaches.mono_pre ?_
    (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbM)
  refine Entails.trans ?_ (sepExists_intro _ base)
  dsimp only [ctxFull]; sep_frame

theorem lang_start_stack_split {m s cap : Nat}
    (h : 256 + Nat.max 544 (Nat.max m (192 + s)) ≤ cap) :
    cap = 256 + (cap - 256) ∧ 544 ≤ cap - 256 ∧ m ≤ cap - 256 ∧ 192 + s ≤ cap - 256 := by
  change 256 + max 544 (max m (192 + s)) ≤ cap at h; omega

/-- Atom-level proof of `std::rt::lang_start_internal` when `main` initializes `STDOUT`. -/
theorem lang_start_internal_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalSpec, langStartEntryPre, langStartExitPostCommon] at hcap ⊢
  obtain ⟨hcap_eq, hst544, hst_main, hst_cl⟩ := lang_start_stack_split hcap
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  have hpre1 := lang_start_init_and_main_reaches onExit pl calleeCtx rb stackTail mainStack
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
    (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)
    hlk hdeps hsp_al hst544 hst_main hx0 hx1 hw4 hvtab_al htls_al he1 he2 haux_51 haux_nz haux_bnd hmain
  refine Reaches.trans (Reaches.mono_pre
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hpre1) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM
  apply Reaches.exists_left; intro base; apply Reaches.pure_left
  rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  let ctxSub := CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗ calleeCtx
  have hsub : ctxSub ⊢ calleeCtx := by dsimp [ctxSub]; sep_frame
  have hcl := lang_start_cleanup_init_reaches onExit pl ctxSub rb rbM stackTail dropGlueStack
    tp 1#64 auxvPtr base
    dqTidOut dqLse dqCleanupVtab .full dqOnce dqPanic dqRoot dqPoison .full dqLibc dqAuxv
    lseFlag auxPairs lineWriterPre lineWriterPost
    (langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ postMainRest)
    hlk.toLangStartCleanupLinked hsp_al hsp_cap hst_cl (by decide) htls_al
    hbase_min hbase_pg hbase_lim haux_51 haux_nz haux_bnd hrbM_sp hrbM_fp hrbM_simd
    (AbiCallOk.mono_ctx hsub hdrop_glue) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
    (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcl)
  · dsimp only [ctxSub, langStartCodeCtx, langStartMainInitPost,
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

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`
    when `main` initializes `STDOUT` (e.g. `LineCountCli`). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag
          lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact lang_start_internal_ok_of_deps onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
    P_main lineWriterPre lineWriterPost postMainRest hlk hdeps hmain hdrop_glue

/-- Atom-level proof of `std::rt::lang_start_internal` when `main` never initializes `STDOUT`. -/
theorem lang_start_internal_uninit_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
        P_main stdoutInitPost postMainRest) := by
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalUninitSpec, langStartEntryPre, langStartExitPostCommon] at hcap ⊢
  obtain ⟨hcap_eq, hst544, hst_main, hst_cl⟩ := lang_start_stack_split hcap
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  have hpre1 := lang_start_init_and_main_reaches onExit pl calleeCtx rb stackTail mainStack
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
    (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)
    hlk hdeps hsp_al hst544 hst_main hx0 hx1 hw4 hvtab_al htls_al he1 he2 haux_51 haux_nz haux_bnd hmain
  refine Reaches.trans (Reaches.mono_pre
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame) hpre1) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbM
  apply Reaches.exists_left; intro base; apply Reaches.pure_left
  rintro ⟨hrbM_sp, hrbM_fp, hrbM_simd, hretM, hbase_min, hbase_pg, hbase_lim⟩
  let ctxSub := CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗ calleeCtx
  have hsub : ctxSub ⊢ calleeCtx := by dsimp [ctxSub]; sep_frame
  have hcl := lang_start_cleanup_uninit_reaches onExit pl ctxSub rb rbM stackTail initStack
    tp auxvPtr base
    dqLse dqCleanupVtab .full dqPanic dqRoot dqPoison .full dqLibc dqAuxv
    lseFlag auxPairs stdoutInitPre stdoutInitPost
    (ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ postMainRest)
    hlk.toLangStartCleanupLinked hsp_al hsp_cap hst_cl
    hbase_min hbase_pg hbase_lim haux_51 haux_nz haux_bnd hrbM_sp hrbM_fp hrbM_simd
    (AbiCallOk.mono_ctx hsub hstdout_init) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
    (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcl)
  · dsimp only [ctxSub, langStartCodeCtx, langStartMainUninitPost,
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

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`
    when `main` never initializes `STDOUT`. -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
          stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
        P_main stdoutInitPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact lang_start_internal_uninit_ok_of_deps onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
    P_main stdoutInitPre stdoutInitPost postMainRest hlk hdeps hmain hstdout_init

end VerifiedLibraries.RustStd

end
