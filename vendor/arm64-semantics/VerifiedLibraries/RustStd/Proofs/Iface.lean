/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.IfaceBase

/-! # Reusable `RustStd` Public Interface (`VerifiedLibraries.RustStd.Proofs.Iface`)

Packages verified `RustStd` runtime startup/cleanup, allocator shims, `RawVecInner` growth,
`u64`/`usize` `Display::fmt`, buffered `stdin` / `read_to_end`, and `LineWriter`-backed
`stdout` / `write_fmt` / `stdio::__print` behind `RustStdIface onExit pl m`.

### Notes on `libstd.rlib` Symbol Extraction
- `__rdl_alloc_zeroed` (`calloc` path) and standalone `std::io::stdio::stdout` (inlined into
  `stdio::_print` via `OnceLock<Stdout>::initialize`) were GC'd during extraction and have no
  `CodeAtom` in `RustStdAtoms`; `RustStdIface` exposes `__rdl_alloc`/`__rdl_dealloc`/`__rdl_realloc`
  and `OnceLock<Stdout>::initialize`, `<&Stdout as Write>::write_fmt`, and `stdio::__print`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. `RustStdIface` Record -/

/-- Turnkey separation-logic interface for `VerifiedLibraries/RustStd`, parameterized by process
    exit predicate `onExit`, link placement `pl`, and underlying `m : MallocngIface onExit pl`. -/
structure RustStdIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (m : MallocngIface onExit pl) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  ctx_entails_malloc : Ctx ⊢ m.Ctx
  cleanup_vtable_slot :
    Ctx ⊢ ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded (pl.atomAddr rtCleanupClosureAtom.id)
  GlobalsInit : SepProp
  globalsInit_eq : GlobalsInit = RustStdGlobalsInit pl
  globalsInit_unpack :
    GlobalsInit ⊢
      RWDataAtomInit stdinInstanceAtom pl ∗ RWDataAtomInit stdoutGlobalAtom pl ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
      langStartUnixInitGlobals pl .full .full .full ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ RustStdUnixGlobalsSlack pl
  allocStackNeed : Nat
  deallocStackNeed : Nat
  reallocStackNeed : Nat

  -- 1. `std::rt::lang_start_internal` (`_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`)
  lang_start_internal_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
        (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
          dq1 dq2 : Dfrac) (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
        (stdinBytes bufBytes outBytes : List (BitVec 8)) (e1 e2 : FdEntry)
        (mainStack physAvail slotsAvail : Nat) (P_main postMainRest : SepProp),
        LangStartMuslDeps onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
          thrByte auxPairs stdinBytes e1 e2 →
        AbiCallOk onExit mainFnAddr appCtx
          (langStartMainCallbackSpec mainDataPtr retCode mainStack
            (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
            (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag
              (StdoutLineWriterReady pl m bufBytes ∗ m.HeapCore physAvail slotsAvail ∗
                stdoutStream outBytes) postMainRest)) →
        AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
          (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
            dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
            (48 + Nat.max 144 deallocStackNeed) P_main
            (m.HeapCore physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes)) postMainRest)
  lang_start_internal_gen_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
        (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
          dq1 dq2 : Dfrac) (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
        (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
        (P_main lineWriterPre lineWriterPost postMainRest : SepProp),
        LangStartMuslDeps onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
          thrByte auxPairs stdinBytes e1 e2 →
        AbiCallOk onExit mainFnAddr appCtx
          (langStartMainCallbackSpec mainDataPtr retCode mainStack
            (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
            (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag
              lineWriterPre postMainRest)) →
        AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
          (dropGlueLineWriterStdoutSpec pl dropGlueStack
            (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost)) →
        AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
          (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
            dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
            P_main lineWriterPost postMainRest)
  lang_start_internal_uninit_gen_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
        (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison
          dq1 dq2 : Dfrac) (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
        (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
        (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp),
        LangStartMuslDeps onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
          thrByte auxPairs stdinBytes e1 e2 →
        AbiCallOk onExit mainFnAddr appCtx
          (langStartMainCallbackSpec mainDataPtr retCode mainStack
            (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
            (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
              stdoutInitPre postMainRest)) →
        AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) appCtx
          (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost) →
        AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
          (langStartInternalUninitSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
            dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
            P_main stdoutInitPost postMainRest)

  -- 2. Allocator Shims (`__rdl_alloc`, `__rdl_dealloc`, `__rdl_realloc` & `__rust_*`)
  rdl_alloc_ok : ∀ (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc") Ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)
  rdl_dealloc_ok : ∀ (refund physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc") Ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed)
  rdl_dealloc_block_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc") Ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)
  rdl_realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc") Ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail (Nat.max 64 m.reallocStackNeed))
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") Ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  rust_dealloc_block_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") Ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocStackNeed)
  rust_realloc_ok : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") Ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)

  -- 3. `RawVecInner::finish_grow` & `RawVecInner::do_reserve_and_handle` (`u8` + general)
  finish_grow_fresh_ok : ∀ (outPtr : BitVec 64) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      Ctx (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed)
  finish_grow_realloc_ok : ∀ (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      Ctx (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed)
  do_reserve_fresh_u8_ok : ∀ (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      Ctx (doReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail allocStackNeed)
  do_reserve_grow_u8_ok :
    ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
      AbiCallOk onExit
        (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
        Ctx (doReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed)
  do_reserve_fresh_ok : ∀ (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      Ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize physAvail slotsAvail allocStackNeed)
  do_reserve_grow_ok :
    ∀ (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
      (physAvail slotsAvail : Nat),
      AbiCallOk onExit
        (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
        Ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
          physAvail slotsAvail reallocStackNeed)

  -- 4. `<u64 / usize as core::fmt::Display>::fmt`
  display_u64_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ {σ : Type} (vt : FmtWriteVtable onExit appCtx σ)
        (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
        (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ),
        AbiCallOk onExit (pl.symAddr displayU64Sym) appCtx
          (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s)

  -- 5. `std::io::stdio::stdin` & `Read::read_to_end` (`BufReader<StdinRaw>` + `Stdin`)
  stdin_first_ok : ∀ (dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr stdinSym) Ctx
      (stdinFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)
  stdin_ready_ok : AbiCallOk onExit (pl.symAddr stdinSym) Ctx (stdinReadySpec pl m)
  bufreader_stdin_read_to_end_ok :
    ∀ (brPtr bufPtr vecPtr oldPtr : BitVec 64) (dqBr : Dfrac) (origStdin : List (BitVec 8))
      (physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr bufReaderStdinReadToEndSym) Ctx
        (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
          physAvail slotsAvail allocStackNeed reallocStackNeed)
  stdin_read_to_end_ok :
    ∀ (selfPtr vecPtr oldPtr : BitVec 64) (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
      (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr stdinReadToEndSym) Ctx
        (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
          physAvail slotsAvail allocStackNeed reallocStackNeed)

  -- 6. `OnceLock<Stdout>::initialize`, `<&Stdout as Write>::write_fmt`, & `stdio::__print`
  stdout_initialize_incomplete_ok : ∀ (dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) Ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)
  stdout_initialize_complete_ok : ∀ (bufBytes : List (BitVec 8)),
    AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) Ctx (stdoutInitializeCompleteSpec pl m bufBytes)
  stdout_write_fmt_u64_ok :
    ∀ (selfRefPtr stdoutStructPtr templatePtr : BitVec 64) (tdq : Dfrac)
      (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v tp tid : BitVec 64)
      (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (bufBytes outBytes : List (BitVec 8)),
      fmtFn = pl.symAddr displayU64Sym →
      AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) Ctx
        (stdoutWriteFmtU64Spec pl m selfRefPtr stdoutStructPtr templatePtr tdq
          argsPtr valPtr fmtFn argsDq valDq v tp tid dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes)
  stdout_write_fmt_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
        (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
        (fmtNeed : Nat) (fmtPre fmtPost : SepProp),
        (∀ (adapterPtr lockPtr : BitVec 64),
          adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
          AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") appCtx
            (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
              0#32)) →
        AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) appCtx
          (stdoutWriteFmtSpec pl selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
            dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost)
  stdio_print_u64_first_ok :
    ∀ (templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64)
      (argsDq valDq : Dfrac) (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
      (physAvail slotsAvail : Nat) (outBytes : List (BitVec 8)),
      fmtFn = pl.symAddr displayU64Sym →
      AbiCallOk onExit (pl.symAddr stdioPrintSym) Ctx
        (stdioPrintU64FirstSpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail allocStackNeed outBytes)
  stdio_print_u64_ready_ok :
    ∀ (templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64)
      (argsDq valDq : Dfrac) (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
      (outBytes : List (BitVec 8)),
      fmtFn = pl.symAddr displayU64Sym →
      AbiCallOk onExit (pl.symAddr stdioPrintSym) Ctx
        (stdioPrintU64ReadySpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          tp tid dqCap dqTp dqTid dqLse lseFlag outBytes)
  stdio_print_first_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (templatePtr argsPtr tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
        (physAvail slotsAvail fmtNeed : Nat) (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp),
        (∀ (adapterPtr lockPtr bufPtr : BitVec 64),
          adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
          bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 → bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
          AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") appCtx
            (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
              (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
                ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost) 0#32)) →
        AbiCallOk onExit (pl.symAddr stdioPrintSym) appCtx
          (stdioPrintFirstSpec pl m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
            physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost)
  stdio_print_ready_ok :
    ∀ {appCtx : SepProp} [SepPersistent appCtx], (appCtx ⊢ Ctx) →
      ∀ (templatePtr argsPtr tp tid : BitVec 64) (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
        (fmtNeed : Nat) (fmtPre fmtPost : SepProp),
        (∀ (adapterPtr lockPtr : BitVec 64),
          adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
          AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") appCtx
            (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
              0#32)) →
        AbiCallOk onExit (pl.symAddr stdioPrintSym) appCtx
          (stdioPrintReadySpec pl templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
            fmtNeed fmtPre fmtPost)

  -- 7. `.init_array` AArch64 CPU Feature Constructors
  init_have_lse_atomics_ok :
    ∀ (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
      (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8),
      AbiCallOk onExit (pl.symAddr "init_have_lse_atomics") Ctx
        (initHaveLseAtomicsSpec (pl.symAddr "__aarch64_have_lse_atomics") (pl.symAddr "__libc")
          auxvPtr dqLibc dqAuxv pairs prevLse)
  init_cpu_features_ok :
    ∀ (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
      (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__init_cpu_features") Ctx
        (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id) (pl.symAddr "__libc")
          auxvPtr dqLibc dqAuxv pairs prevFeat)

attribute [instance] RustStdIface.ctx_persistent

/-! ## 2. Context-Lifting Helpers (`RustStdIface.*_in_ctx`) -/

namespace RustStdIface

section InCtx
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
  (rs : RustStdIface onExit pl m) {ctx : SepProp} (hctx : ctx ⊢ rs.Ctx)
include hctx

theorem rust_dealloc_block_ok_in_ctx (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail rs.deallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (rs.rust_dealloc_block_ok ptr req physAvail slotsAvail)

theorem do_reserve_fresh_ok_in_ctx (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail rs.allocStackNeed) :=
  AbiCallOk.mono_ctx hctx (rs.do_reserve_fresh_ok selfPtr oldPtr elemAlign elemSize physAvail slotsAvail)

theorem do_reserve_grow_ok_in_ctx (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail rs.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (rs.do_reserve_grow_ok selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail)

theorem stdin_first_ok_in_ctx (dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail rs.allocStackNeed) :=
  AbiCallOk.mono_ctx hctx (rs.stdin_first_ok dqLse lseFlag physAvail slotsAvail)

theorem stdin_read_to_end_ok_in_ctx (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8) (origStdin : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail rs.allocStackNeed rs.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx
    (rs.stdin_read_to_end_ok selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin physAvail slotsAvail)

theorem stdio_print_u64_first_ok_in_ctx (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat)
    (outBytes : List (BitVec 8)) (hfmt_fn : fmtFn = pl.symAddr displayU64Sym) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64FirstSpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail rs.allocStackNeed outBytes) :=
  AbiCallOk.mono_ctx hctx (rs.stdio_print_u64_first_ok templatePtr tdq argsPtr valPtr fmtFn
    argsDq valDq v tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail outBytes hfmt_fn)

theorem stdio_print_u64_ready_ok_in_ctx (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (outBytes : List (BitVec 8))
    (hfmt_fn : fmtFn = pl.symAddr displayU64Sym) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64ReadySpec pl m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag outBytes) :=
  AbiCallOk.mono_ctx hctx (rs.stdio_print_u64_ready_ok templatePtr tdq argsPtr valPtr fmtFn
    argsDq valDq v tp tid dqCap dqTp dqTid dqLse lseFlag outBytes hfmt_fn)

end InCtx
end RustStdIface

/-! ## 3. Dependency Assembly Helpers & `mkRustStdIface` Constructor -/

local macro "rs_ctx" : tactic =>
  `(tactic| dsimp only [RustStdCtx, RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx,
    rdlAllocCtx, rdlDeallocCtx, rdlReallocCtx, stdinGlobalPanicCountSym, globalPanicCountSym] <;>
    sep_cancel)

theorem buildDefaultReadToEndDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    (hpl : RustStdPlacement pl) (hshims : RustStdAllocShimDeps onExit pl extraCtx m)
    (hmusl : RustStdIoMuslDeps onExit pl extraCtx) (origStdin : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    DefaultReadToEndDeps pl (RustStdCtx pl m extraCtx) m origStdin
      physAvail slotsAvail hshims.allocStackNeed hshims.reallocStackNeed := by
  have hext : RustStdCtx pl m extraCtx ⊢ extraCtx := by rs_ctx
  exact
  { hcode_dr := by rs_ctx, hcode_probe := by rs_ctx, hcode_res := by rs_ctx,
    hcode_fg := by rs_ctx, hven_dr_probe := hpl.ven_dr_probe, hven_dr_read := hpl.ven_dr_read,
    hven_dr_fg := hpl.ven_dr_fg, hven_probe_read := hpl.ven_probe_read,
    hven_probe_mc := hpl.ven_probe_mc, hven_probe_res := hpl.ven_probe_res,
    hven_res_fg := hpl.ven_do_reserve_fg, hven_fg_realloc := hpl.ven_fg_realloc,
    hven_fg_shim := hpl.ven_fg_shim, hven_fg_alloc := hpl.ven_fg_alloc,
    hread := fun rem' => AbiCallOk.mono_ctx hext (hmusl.read_ok rem'),
    hmemcpy := AbiCallOk.mono_ctx hext (hmusl.memcpy_ok .full (origStdin.take 32)),
    hshim := AbiCallOk.mono_ctx hext hshims.no_alloc_shim_ok,
    halloc := AbiCallOk.mono_ctx hext (hshims.rust_alloc_ok physAvail slotsAvail),
    hrealloc := fun p bs r pa sa => AbiCallOk.mono_ctx hext (hshims.rust_realloc_ok p bs r pa sa) }

theorem buildStdoutFmtWriteDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    (hpl : RustStdPlacement pl) (hmusl : RustStdIoMuslDeps onExit pl extraCtx)
    (outBytes : List (BitVec 8)) :
    StdoutFmtWriteDeps onExit pl (RustStdCtx pl m extraCtx) outBytes := by
  have hext : RustStdCtx pl m extraCtx ⊢ extraCtx := by rs_ctx
  exact
  { hvtab_adapt := by rs_ctx, hcode_astr := by rs_ctx, hcode_lwa := by rs_ctx,
    hcode_mr := by rs_ctx, hcode_fl := by rs_ctx, hcode_uw := by rs_ctx, hgot_os := by rs_ctx,
    hsym_lwa := hpl.sym_stdout_lock_write_all, hsym_mr := hpl.sym_memrchr,
    hven_astr := hpl.ven_astr_lwa, hven_mr := hpl.ven_lwa_mr, hven_mc1 := hpl.ven_lwa_mc1,
    hven_fl := hpl.ven_lwa_fl, hven_mc2 := hpl.ven_lwa_mc2, hven_uw := hpl.ven_lwa_uw,
    hven_mc3 := hpl.ven_lwa_mc3, hven_fl_wr := hpl.ven_flush_wr, hven_fl_mm := hpl.ven_flush_mm,
    hven_uw_wr := hpl.ven_uw_wr, hwrite := fun dq bs ob => AbiCallOk.mono_ctx hext (hmusl.write_ok dq bs ob),
    hmemcpy := fun dq s => AbiCallOk.mono_ctx hext (hmusl.memcpy_ok dq s),
    hmemmove := AbiCallOk.mono_ctx hext hmusl.memmove_ok, hsym_fw := hpl.sym_core_fmt_write,
    hcode_fw := by rs_ctx, hcode_disp := by rs_ctx, hcode_inner := by rs_ctx, hlut := by rs_ctx,
    hsym_pad := hpl.sym_pad_integral, hcode_pad := by rs_ctx, hcode_wp := by rs_ctx,
    hven_inner := hpl.ven_disp_inner, hven_pad := hpl.ven_disp_pad, hven_wp := hpl.ven_pad_wp }

theorem buildStdoutInitIncomplete {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    (hpl : RustStdPlacement pl) (hshims : RustStdAllocShimDeps onExit pl extraCtx m)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) (RustStdCtx pl m extraCtx)
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail hshims.allocStackNeed) := by
  have hext : RustStdCtx pl m extraCtx ⊢ extraCtx := by rs_ctx
  exact stdout_initialize_incomplete_atom_ok m dqLse lseFlag physAvail slotsAvail hshims.allocStackNeed
    (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx)
    hpl.sym_once_call hpl.sym_cas4_acq hpl.sym_swp4_rel
    hpl.ven_stdout_init_out72 hpl.ven_stdout_init_out31 hpl.ven_out31_10
    hpl.ven_once_60 hpl.ven_once_1f4 hpl.ven_once_124 hpl.ven_stdout_clos_shim hpl.ven_stdout_clos_alloc
    (AbiCallOk.mono_ctx hext hshims.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hext (hshims.rust_alloc_ok physAvail slotsAvail))

private theorem rsCtx_ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl) :
    RustStdCtx pl m extraCtx ⊢ extraCtx := by rs_ctx

private theorem rsCtx_cas4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    (hpl : RustStdPlacement pl) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") (RustStdCtx pl m extraCtx)
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (by rs_ctx) (aarch64_cas4_acq_sym_ok dqLse lseFlag old0 hpl.sym_cas4_acq)

private theorem rsCtx_swp4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    (hpl : RustStdPlacement pl) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") (RustStdCtx pl m extraCtx)
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (by rs_ctx) (aarch64_swp4_rel_sym_ok dqLse lseFlag old0 hpl.sym_swp4_rel)

private theorem rsCtx_dup_ls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx] (m : MallocngIface onExit pl)
    {appCtx : SepProp} [SepPersistent appCtx]
    (hctx : appCtx ⊢ RustStdCtx pl m extraCtx) :
    appCtx ⊢ langStartCodeCtx pl ∗ appCtx :=
  Entails.trans (by sep_cancel) (sepConj_mono_left _ (Entails.trans hctx (by rs_ctx)))

/-- Construct `RustStdIface onExit pl m` from static placement `RustStdPlacement pl`,
    binary-crate allocator shim contracts `hshims`, and `MuslRust` stdio/auxv leaf contracts
    `hmusl`. -/
def mkRustStdIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (m : MallocngIface onExit pl) (hpl : RustStdPlacement pl)
    (hshims : RustStdAllocShimDeps onExit pl extraCtx m)
    (hmusl : RustStdIoMuslDeps onExit pl extraCtx) : RustStdIface onExit pl m :=
  { Ctx := RustStdCtx pl m extraCtx
    ctx_entails_malloc := by rs_ctx
    cleanup_vtable_slot := by exact Entails.trans (by rs_ctx) (cleanupVtable_fnMut_slot pl)
    GlobalsInit := RustStdGlobalsInit pl
    globalsInit_eq := rfl
    globalsInit_unpack := rustStdGlobalsInit_unpack hpl
    allocStackNeed := hshims.allocStackNeed
    deallocStackNeed := hshims.deallocStackNeed
    reallocStackNeed := hshims.reallocStackNeed
    lang_start_internal_ok := by
      intro appCtx _ hctx tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes bufBytes outBytes e1 e2
        mainStack physAvail slotsAvail P_main postMainRest hdeps hmain
      have happ_ext : appCtx ⊢ extraCtx := Entails.trans hctx (rsCtx_ext m)
      have hdrop0 := drop_glue_line_writer_stdout_shim_ok m physAvail slotsAvail
        hshims.deallocStackNeed bufBytes outBytes hpl.stdout_align
        (Nat.le_trans hpl.stdout_bound48 (by decide))
        (Entails.trans hctx (by rs_ctx)) (Entails.trans hctx (by rs_ctx))
        hpl.ven_drop_lw_flush hpl.ven_drop_lw_dealloc hpl.ven_flush_wr hpl.ven_flush_mm
        (AbiCallOk.mono_ctx happ_ext (hmusl.write_ok .full bufBytes outBytes))
        (AbiCallOk.mono_ctx happ_ext hmusl.memmove_ok)
        (fun bufPtr => AbiCallOk.mono_ctx happ_ext
          (hshims.rust_dealloc_block_ok bufPtr 1024 physAvail slotsAvail))
      have hdrop : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
          (dropGlueLineWriterStdoutSpec pl (48 + Nat.max 144 hshims.deallocStackNeed)
            (ErrnoOwn ∗ (StdoutLineWriterReady pl m bufBytes ∗
              m.HeapCore physAvail slotsAvail ∗ stdoutStream outBytes))
            (ErrnoOwn ∗ (m.HeapCore physAvail slotsAvail ∗
              stdoutStream (outBytes ++ bufBytes)))) := by
        refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hdrop0
        · exact Nat.le_refl _
        · dsimp only [dropGlueLineWriterStdoutSpec]
          rw [m.heap_eq_errno_sep physAvail slotsAvail]; sep_cancel
        · dsimp only [dropGlueLineWriterStdoutSpec]
          rw [m.heap_eq_errno_sep physAvail slotsAvail]; sep_cancel
      exact AbiCallOk.mono_ctx (rsCtx_dup_ls m hctx)
        (lang_start_internal_sym_ok appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
          dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
          dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
          (48 + Nat.max 144 hshims.deallocStackNeed) P_main
          (StdoutLineWriterReady pl m bufBytes ∗ m.HeapCore physAvail slotsAvail ∗ stdoutStream outBytes)
          (m.HeapCore physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes))
          postMainRest hpl.toLangStartLinked hdeps hmain hdrop)
    lang_start_internal_gen_ok := by
      exact fun hctx tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPre lineWriterPost postMainRest hdeps hmain hdrop =>
      AbiCallOk.mono_ctx (rsCtx_dup_ls m hctx)
        (lang_start_internal_sym_ok _ tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
          dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison
          dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
          P_main lineWriterPre lineWriterPost postMainRest
          hpl.toLangStartLinked hdeps hmain hdrop)
    lang_start_internal_uninit_gen_ok := by
      exact fun hctx tp auxvPtr mainDataPtr vtablePtr mainFnAddr
        retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
        P_main stdoutInitPre stdoutInitPost postMainRest hdeps hmain hstdout_init =>
      AbiCallOk.mono_ctx (rsCtx_dup_ls m hctx)
        (lang_start_internal_uninit_sym_ok _ tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
          dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison
          dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
          P_main stdoutInitPre stdoutInitPost postMainRest
          hpl.toLangStartLinked hdeps hmain hstdout_init)
    rdl_alloc_ok := by
      exact fun pa sa =>
        AbiCallOk.mono_ctx (by rs_ctx) (rdl_alloc_sym_ok m pa sa hpl.sym_rdl_alloc hpl.ven_rdl_alloc)
    rdl_dealloc_ok := by
      exact fun rf pa sa =>
        AbiCallOk.mono_ctx (by rs_ctx) (rdl_dealloc_sym_ok m rf pa sa hpl.sym_rdl_dealloc hpl.ven_rdl_dealloc)
    rdl_dealloc_block_ok := by
      exact fun ptr req pa sa =>
        AbiCallOk.mono_ctx (by rs_ctx)
          (rdl_dealloc_block_sym_ok m ptr req pa sa hpl.sym_rdl_dealloc hpl.ven_rdl_dealloc)
    rdl_realloc_ok := by
      exact fun ptr bs oldReq pa sa =>
        AbiCallOk.mono_ctx (by rs_ctx)
          (rdl_realloc_sym_ok m ptr bs oldReq pa sa hpl.sym_rdl_realloc hpl.ven_rdl_realloc)
    no_alloc_shim_ok := by exact AbiCallOk.mono_ctx (rsCtx_ext m) hshims.no_alloc_shim_ok
    rust_alloc_ok := by exact fun pa sa => AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_alloc_ok pa sa)
    rust_dealloc_block_ok := by
      exact fun ptr req pa sa =>
        AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_dealloc_block_ok ptr req pa sa)
    rust_realloc_ok := by
      exact fun p bs r pa sa => AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_realloc_ok p bs r pa sa)
    finish_grow_fresh_ok := by
      exact fun outPtr pa sa =>
        finish_grow_fresh_sym_ok m outPtr pa sa hshims.allocStackNeed hpl.sym_finish_grow (by rs_ctx)
          hpl.ven_fg_shim hpl.ven_fg_alloc (AbiCallOk.mono_ctx (rsCtx_ext m) hshims.no_alloc_shim_ok)
          (AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_alloc_ok pa sa))
    finish_grow_realloc_ok := by
      exact fun outPtr oldPtr bs pa sa =>
        finish_grow_realloc_sym_ok m outPtr oldPtr bs pa sa hshims.reallocStackNeed hpl.sym_finish_grow
          (by rs_ctx) hpl.ven_fg_realloc
          (fun r => AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_realloc_ok oldPtr bs r pa sa))
    do_reserve_fresh_u8_ok := by
      exact fun selfPtr oldPtr pa sa =>
        do_reserve_fresh_u8_sym_ok m selfPtr oldPtr pa sa hshims.allocStackNeed hpl.sym_do_reserve
          (by rs_ctx) (by rs_ctx) hpl.ven_do_reserve_fg hpl.ven_fg_shim hpl.ven_fg_alloc
          (AbiCallOk.mono_ctx (rsCtx_ext m) hshims.no_alloc_shim_ok)
          (AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_alloc_ok pa sa))
    do_reserve_grow_u8_ok := by
      exact fun selfPtr oldPtr oldCap bs pa sa =>
        do_reserve_grow_u8_sym_ok m selfPtr oldPtr oldCap bs pa sa hshims.reallocStackNeed
          hpl.sym_do_reserve (by rs_ctx) (by rs_ctx) hpl.ven_do_reserve_fg hpl.ven_fg_realloc
          (fun r => AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_realloc_ok oldPtr bs r pa sa))
    do_reserve_fresh_ok := by
      exact fun selfPtr oldPtr ea es pa sa =>
        do_reserve_fresh_sym_ok m selfPtr oldPtr ea es pa sa hshims.allocStackNeed hpl.sym_do_reserve
          (by rs_ctx) (by rs_ctx) hpl.ven_do_reserve_fg hpl.ven_fg_shim hpl.ven_fg_alloc
          (AbiCallOk.mono_ctx (rsCtx_ext m) hshims.no_alloc_shim_ok)
          (AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_alloc_ok pa sa))
    do_reserve_grow_ok := by
      exact fun selfPtr oldPtr ea es oldCap bs pa sa =>
        do_reserve_grow_sym_ok m selfPtr oldPtr ea es oldCap bs pa sa hshims.reallocStackNeed
          hpl.sym_do_reserve (by rs_ctx) (by rs_ctx) hpl.ven_do_reserve_fg hpl.ven_fg_realloc
          (fun r => AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_realloc_ok oldPtr bs r pa sa))
    display_u64_ok := by
      intro appCtx _ hctx σ vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      exact display_usize_sym_ok onExit pl appCtx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
        hpl.sym_display_u64 (Entails.trans hctx (by rs_ctx)) (Entails.trans hctx (by rs_ctx))
        (Entails.trans hctx (by rs_ctx)) hpl.sym_pad_integral
        (Entails.trans hctx (by rs_ctx)) (Entails.trans hctx (by rs_ctx))
        hpl.ven_disp_inner hpl.ven_disp_pad hpl.ven_pad_wp
    stdin_first_ok := by
      exact fun dqLse lseFlag physAvail slotsAvail =>
        stdin_first_init_sym_ok m dqLse lseFlag physAvail slotsAvail hshims.allocStackNeed
          hpl.sym_stdin (by rs_ctx) hpl.ven_stdin_init
          (stdin_initialize_incomplete_atom_ok m dqLse lseFlag physAvail slotsAvail hshims.allocStackNeed
            (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx) (by rs_ctx)
            hpl.sym_once_call hpl.sym_cas4_acq hpl.sym_swp4_rel
            hpl.ven_stdin_init_out72 hpl.ven_stdin_init_out31 hpl.ven_out31_10
            hpl.ven_once_60 hpl.ven_once_1f4 hpl.ven_once_124 hpl.ven_stdin_clos_shim hpl.ven_stdin_clos_alloc
            (AbiCallOk.mono_ctx (rsCtx_ext m) hshims.no_alloc_shim_ok)
            (AbiCallOk.mono_ctx (rsCtx_ext m) (hshims.rust_alloc_ok physAvail slotsAvail)))
    stdin_ready_ok := by exact stdin_ready_sym_ok m hpl.sym_stdin (by rs_ctx)
    bufreader_stdin_read_to_end_ok := by
      exact fun brPtr bufPtr vecPtr oldPtr dqBr origStdin pa sa =>
        bufreader_stdin_read_to_end_sym_ok m brPtr bufPtr vecPtr oldPtr dqBr origStdin pa sa
          hshims.allocStackNeed hshims.reallocStackNeed hpl.sym_bufreader_read_to_end (by rs_ctx)
          hpl.ven_br_dr (buildDefaultReadToEndDeps m hpl hshims hmusl origStdin pa sa)
    stdin_read_to_end_ok := by
      exact fun selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin pa sa =>
        stdin_read_to_end_sym_ok m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin pa sa
          hshims.allocStackNeed hshims.reallocStackNeed hpl.sym_stdin_read_to_end
          { hcode_sr := by rs_ctx, hcode_br := by rs_ctx, hgot_panic := by rs_ctx,
            hven_cas4 := hpl.ven_sr_cas4, hven_br := hpl.ven_sr_br, hven_swp4 := hpl.ven_sr_swp4,
            hven_br_dr := hpl.ven_br_dr, hcas4 := rsCtx_cas4 m hpl dqLse lseFlag 0#32,
            hswp4 := rsCtx_swp4 m hpl dqLse lseFlag 1#32,
            drDeps := buildDefaultReadToEndDeps m hpl hshims hmusl origStdin pa sa }
    stdout_initialize_incomplete_ok := by
      exact fun dqLse lseFlag pa sa =>
        buildStdoutInitIncomplete m hpl hshims dqLse lseFlag pa sa
    stdout_initialize_complete_ok := by
      exact fun bufBytes => stdout_initialize_complete_atom_ok m bufBytes (by rs_ctx)
    stdout_write_fmt_u64_ok := by
      exact fun sr ss tp0 tdq ap vp fn adq vdq v tp tid dr ds dtp dtid dl lf bb ob hfn =>
        stdout_write_fmt_u64_sym_ok m sr ss tp0 tdq ap vp fn adq vdq v tp tid dr ds dtp dtid dl lf bb ob
          hpl.sym_stdout_write_fmt (by rs_ctx) (rsCtx_cas4 m hpl dl lf 0#32) (rsCtx_swp4 m hpl dl lf 1#32)
          hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp (hfn.trans hpl.sym_display_u64)
          (buildStdoutFmtWriteDeps m hpl hmusl ob)
    stdout_write_fmt_ok := by
      exact fun hctx sr ss tp0 ap tp tid dr ds dtp dtid dl lf fn0 fp fq hfmt =>
        stdout_write_fmt_sym_ok sr ss tp0 ap tp tid dr ds dtp dtid dl lf fn0 fp fq hpl.sym_stdout_write_fmt
          (Entails.trans hctx (by rs_ctx)) (AbiCallOk.mono_ctx hctx (rsCtx_cas4 m hpl dl lf 0#32))
          (AbiCallOk.mono_ctx hctx (rsCtx_swp4 m hpl dl lf 1#32)) hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp hfmt
    stdio_print_u64_first_ok := by
      exact fun templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail outBytes hfmt_fn =>
      stdio_print_u64_first_sym_ok m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag physAvail slotsAvail hshims.allocStackNeed outBytes
        hpl.sym_stdio_print (by rs_ctx) (by rs_ctx) (by rs_ctx) hpl.sym_stdout_write_fmt
        (buildStdoutInitIncomplete m hpl hshims dqLse lseFlag physAvail slotsAvail)
        (rsCtx_cas4 m hpl dqLse lseFlag 0#32) (rsCtx_swp4 m hpl dqLse lseFlag 1#32)
        hpl.ven_print_cap hpl.ven_print_wf hpl.ven_print_init
        hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp (hfmt_fn.trans hpl.sym_display_u64)
        (buildStdoutFmtWriteDeps m hpl hmusl outBytes)
    stdio_print_u64_ready_ok := by
      exact fun templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag outBytes hfmt_fn =>
      stdio_print_u64_ready_sym_ok m templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        tp tid dqCap dqTp dqTid dqLse lseFlag outBytes
        hpl.sym_stdio_print (by rs_ctx) (by rs_ctx) (by rs_ctx) hpl.sym_stdout_write_fmt
        (rsCtx_cas4 m hpl dqLse lseFlag 0#32) (rsCtx_swp4 m hpl dqLse lseFlag 1#32)
        hpl.ven_print_cap hpl.ven_print_wf hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp
        (hfmt_fn.trans hpl.sym_display_u64) (buildStdoutFmtWriteDeps m hpl hmusl outBytes)
    stdio_print_first_ok := by
      exact fun hctx templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail fmtNeed outBuf fmtPre fmtPost hfmt =>
      stdio_print_first_sym_ok m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail hshims.allocStackNeed fmtNeed outBuf fmtPre fmtPost
        hpl.sym_stdio_print (Entails.trans hctx (by rs_ctx)) (Entails.trans hctx (by rs_ctx))
        (Entails.trans hctx (by rs_ctx)) hpl.sym_stdout_write_fmt
        (AbiCallOk.mono_ctx hctx
          (buildStdoutInitIncomplete m hpl hshims dqLse lseFlag physAvail slotsAvail))
        (AbiCallOk.mono_ctx hctx (rsCtx_cas4 m hpl dqLse lseFlag 0#32))
        (AbiCallOk.mono_ctx hctx (rsCtx_swp4 m hpl dqLse lseFlag 1#32))
        hpl.ven_print_cap hpl.ven_print_wf hpl.ven_print_init
        hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp hfmt
    stdio_print_ready_ok := by
      exact fun hctx templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse
        lseFlag fmtNeed fmtPre fmtPost hfmt =>
      stdio_print_ready_sym_ok templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse
        lseFlag fmtNeed fmtPre fmtPost hpl.sym_stdio_print
        (Entails.trans hctx (by rs_ctx)) (Entails.trans hctx (by rs_ctx))
        (Entails.trans hctx (by rs_ctx)) hpl.sym_stdout_write_fmt
        (AbiCallOk.mono_ctx hctx (rsCtx_cas4 m hpl dqLse lseFlag 0#32))
        (AbiCallOk.mono_ctx hctx (rsCtx_swp4 m hpl dqLse lseFlag 1#32))
        hpl.ven_print_cap hpl.ven_print_wf hpl.ven_wf_cas hpl.ven_wf_fw hpl.ven_wf_swp hfmt
    init_have_lse_atomics_ok := by
      intro auxvPtr dqLibc dqAuxv pairs prevLse
      rw [hpl.sym_have_lse]
      exact AbiCallOk.mono_ctx (by rs_ctx)
        (init_have_lse_atomics_sym_ok extraCtx (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv
          pairs prevLse hpl.sym_init_have_lse (hmusl.getauxval_ok auxvPtr dqLibc dqAuxv pairs)
          hpl.ven_init_lse)
    init_cpu_features_ok := by
      exact fun auxvPtr dqLibc dqAuxv pairs prevFeat =>
        AbiCallOk.mono_ctx (by rs_ctx)
          (init_cpu_features_sym_ok extraCtx (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv
            pairs prevFeat hpl.sym_init_cpu_features
            (hmusl.getauxval_ok auxvPtr dqLibc dqAuxv pairs)
            hpl.ven_cpu_aux1 hpl.ven_cpu_aux2 hpl.ven_cpu_ctor) }

end VerifiedLibraries.RustStd

end
