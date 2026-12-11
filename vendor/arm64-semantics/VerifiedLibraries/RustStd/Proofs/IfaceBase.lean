/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStart
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveGen
public import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEnd
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutCleanup
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt
public import VerifiedLibraries.RustStd.Proofs.Io.Print
public import VerifiedLibraries.RustStd.Proofs.Io.PrintReady
public import VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeatures

/-! # `RustStd` Public Interface Foundations (`VerifiedLibraries.RustStd.Proofs.IfaceBase`)

Static placement predicate (`RustStdPlacement`), persistent code/rodata/GOT context
(`RustStdCodeCtx`, `RustStdCtx`), initial mutable global ownership (`RustStdGlobalsInit`),
runtime stdio representation aliases (`StdinReady`, `StdoutReady`), and external shim/libc
dependency bundles (`RustStdAllocShimDeps`, `RustStdIoMuslDeps`) backing `RustStdIface`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust

/-! ## 1. Static Placement Invariants (`RustStdPlacement`) -/

/-- Mangled symbol for `<usize / u64 as core::fmt::Display>::fmt` (ICF-shared 64-bit atom). -/
abbrev displayU64Sym : String :=
  "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"

/-- Static symbol-to-atom, alignment/bounds, non-null, and non-veneer placement obligations
    across `RustStd` (`Rt`, `Alloc`, `Builtins`, `Fmt`, and `Io`).
    Every field defaults to `by decide` so concrete linked ELF placements discharge `{}` in 1 line. -/
structure RustStdPlacement (pl : LinkPlacement) : Prop where
  -- Runtime startup, cleanup, and outline LSE atomics (`Rt`, `Sync`, `Builtins`)
  sym_lang_start :
    pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal" = pl.atomAddr langStartInternalAtom.id := by decide
  sym_once_call :
    pl.symAddr onceCallSym = pl.atomAddr rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id := by decide
  sym_cas4_acq : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id := by decide
  sym_cas8_acq : pl.symAddr "__aarch64_cas8_acq" = pl.atomAddr aarch64_cas8_acqAtom.id := by decide
  sym_cas8_relax : pl.symAddr "__aarch64_cas8_relax" = pl.atomAddr aarch64_cas8_relaxAtom.id := by decide
  sym_swp4_rel : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id := by decide
  sym_have_lse : pl.symAddr "__aarch64_have_lse_atomics" = pl.atomAddr aarch64_have_lse_atomicsAtom.id := by decide
  sym_init_have_lse : pl.symAddr "init_have_lse_atomics" = pl.atomAddr init_have_lse_atomicsAtom.id := by decide
  sym_init_cpu_features : pl.symAddr "__init_cpu_features" = pl.atomAddr init_cpu_featuresAtom.id := by decide
  sym_global_panic_count :
    pl.symAddr globalPanicCountSym =
      pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.id := by decide
  cleanup_align : (cleanupGlobalAddr pl).toNat % 4 = 0 := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  stdout_align : (stdoutGlobalAddr pl).toNat % 8 = 0 := by decide
  stdout_bound48 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  stdin_align : (stdinInstanceAddr pl).toNat % 8 = 0 := by decide
  stdin_bound48 : (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 := by decide
  unix_align : (unixGlobalsAddr pl).toNat % 8 = 0 := by decide
  unix_bound_124 : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64 := by decide
  -- Default allocator & `RawVecInner` (`Alloc`)
  sym_rdl_alloc :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id := by decide
  sym_rdl_dealloc :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id := by decide
  sym_rdl_realloc :
    pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id := by decide
  sym_finish_grow :
    pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" = pl.atomAddr finishGrowAtom.id := by decide
  sym_do_reserve :
    pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" = pl.atomAddr doReserveU8Atom.id := by decide
  -- Formatting & standard I/O (`Fmt`, `Io`)
  sym_display_u64 :
    pl.symAddr displayU64Sym = pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id := by decide
  sym_pad_integral :
    pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" = pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id := by decide
  sym_core_fmt_write :
    pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id := by decide
  sym_memrchr :
    pl.symAddr memrchrSym = pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id := by decide
  sym_stdin : pl.symAddr stdinSym = pl.atomAddr stdinAtom.id := by decide
  sym_bufreader_read_to_end : pl.symAddr bufReaderStdinReadToEndSym = pl.atomAddr bufReaderStdinReadToEndAtom.id := by decide
  sym_stdin_read_to_end : pl.symAddr stdinReadToEndSym = pl.atomAddr stdinReadToEndAtom.id := by decide
  sym_default_read_to_end : pl.symAddr defaultReadToEndSym = pl.atomAddr defaultReadToEndAtom.id := by decide
  sym_stdout_lock_write_all : pl.symAddr stdoutLockWriteAllSym = pl.atomAddr lockWriteAllAtom.id := by decide
  sym_print_capture : pl.symAddr printToBufferIfCaptureUsedSym = pl.atomAddr printToBufferIfCaptureUsedAtom.id := by decide
  sym_stdout_write_fmt : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id := by decide
  sym_stdio_print : pl.symAddr stdioPrintSym = pl.atomAddr stdioPrintAtom.id := by decide
  -- Non-veneer direct-branch conditions (`Rt`, `Sync`)
  ven_ls_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none := by decide
  ven_ls_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none := by decide
  ven_ls_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none := by decide
  ven_ls_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none := by decide
  ven_ls_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none := by decide
  ven_ls_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none := by decide
  ven_ls_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none := by decide
  ven_ls_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none := by decide
  ven_ls_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none := by decide
  ven_ls_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none := by decide
  ven_ls_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none := by decide
  ven_ls_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none := by decide
  ven_mk_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none := by decide
  ven_mk_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none := by decide
  ven_mk_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none := by decide
  ven_mk_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none := by decide
  ven_mk_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none := by decide
  ven_drop_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none := by decide
  ven_drop_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none := by decide
  ven_drop_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none := by decide
  ven_drop_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none := by decide
  ven_drop_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none := by decide
  ven_drop_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none := by decide
  ven_drop_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none := by decide
  ven_cl_ec : pl.veneerAt rtCleanupClosureAtom.id 0xec = none := by decide
  ven_cl_138 : pl.veneerAt rtCleanupClosureAtom.id 0x138 = none := by decide
  ven_cl_178 : pl.veneerAt rtCleanupClosureAtom.id 0x178 = none := by decide
  ven_cl_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none := by decide
  ven_cl_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none := by decide
  ven_once_60 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none := by decide
  ven_once_124 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none := by decide
  ven_once_1f4 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none := by decide
  ven_out31_10 : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none := by decide
  -- Non-veneer direct-branch conditions (`Alloc`, `Builtins`, `Fmt`, `Io`)
  ven_rdl_alloc : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none := by decide
  ven_rdl_dealloc : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none := by decide
  ven_rdl_realloc : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none := by decide
  ven_fg_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none := by decide
  ven_fg_shim : pl.veneerAt finishGrowAtom.id 0x68 = none := by decide
  ven_fg_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none := by decide
  ven_do_reserve_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none := by decide
  ven_disp_inner :
    pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none := by decide
  ven_disp_pad :
    pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none := by decide
  ven_pad_wp :
    pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none := by decide
  ven_stdin_init : pl.veneerAt stdinAtom.id 0x24 = none := by decide
  ven_stdin_init_out72 : pl.veneerAt stdinInitializeAtom.id 0x38 = none := by decide
  ven_stdin_init_out31 : pl.veneerAt stdinInitializeAtom.id 0x40 = none := by decide
  ven_stdin_clos_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none := by decide
  ven_stdin_clos_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none := by decide
  ven_sr_cas4 : pl.veneerAt stdinReadToEndAtom.id 0x28 = none := by decide
  ven_sr_br : pl.veneerAt stdinReadToEndAtom.id 0x58 = none := by decide
  ven_sr_swp4 : pl.veneerAt stdinReadToEndAtom.id 0x7c = none := by decide
  ven_br_dr : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none := by decide
  ven_dr_probe : pl.veneerAt defaultReadToEndAtom.id 0x90 = none := by decide
  ven_dr_read : pl.veneerAt defaultReadToEndAtom.id 0x150 = none := by decide
  ven_dr_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none := by decide
  ven_probe_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none := by decide
  ven_probe_mc : pl.veneerAt smallProbeReadAtom.id 0x78 = none := by decide
  ven_probe_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none := by decide
  ven_stdout_init_out72 : pl.veneerAt stdoutInitializeAtom.id 0x38 = none := by decide
  ven_stdout_init_out31 : pl.veneerAt stdoutInitializeAtom.id 0x40 = none := by decide
  ven_stdout_clos_shim : pl.veneerAt stdoutInitClosureAtom.id 0x1c = none := by decide
  ven_stdout_clos_alloc : pl.veneerAt stdoutInitClosureAtom.id 0x28 = none := by decide
  ven_stdout_cl_out72 : pl.veneerAt stdoutCleanupInitializeAtom.id 0x40 = none := by decide
  ven_stdout_cl_once : pl.veneerAt stdoutCleanupInitializeAtom.id 0x54 = none := by decide
  ven_drop_lw_flush : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x20 = none := by decide
  ven_drop_lw_dealloc : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x68 = none := by decide
  ven_flush_wr :
    pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none := by decide
  ven_flush_mm :
    pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none := by decide
  ven_astr_lwa : pl.veneerAt adapterStdoutLockWriteStrAtom.id 0x18 = none := by decide
  ven_lwa_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none := by decide
  ven_lwa_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none := by decide
  ven_lwa_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none := by decide
  ven_lwa_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none := by decide
  ven_lwa_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none := by decide
  ven_lwa_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none := by decide
  ven_uw_wr :
    pl.veneerAt
      rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
      0x64 = none := by decide
  ven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none := by decide
  ven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none := by decide
  ven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none := by decide
  ven_print_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none := by decide
  ven_print_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none := by decide
  ven_print_init : pl.veneerAt stdioPrintAtom.id 0x78 = none := by decide
  ven_init_lse : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none := by decide
  ven_cpu_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none := by decide
  ven_cpu_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none := by decide
  ven_cpu_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none := by decide

/-- Project `LangStartLinked pl` from `RustStdPlacement pl`. -/
theorem RustStdPlacement.toLangStartLinked {pl : LinkPlacement}
    (hpl : RustStdPlacement pl) : LangStartLinked pl :=
  { sym_once_call := hpl.sym_once_call, sym_cas4_acq := hpl.sym_cas4_acq,
    sym_cas8_acq := hpl.sym_cas8_acq, sym_swp4_rel := hpl.sym_swp4_rel,
    cleanup_align := hpl.cleanup_align, stdout_align := hpl.stdout_align,
    stdout_bound := Nat.le_trans hpl.stdout_bound48 (by decide),
    unix_align := hpl.unix_align, unix_bound := Nat.le_trans (by omega) hpl.unix_bound_124,
    ven_ls_560 := hpl.ven_ls_560, ven_ls_3a8 := hpl.ven_ls_3a8, ven_ls_3c0 := hpl.ven_ls_3c0,
    ven_once_60 := hpl.ven_once_60, ven_once_1f4 := hpl.ven_once_1f4,
    ven_once_124 := hpl.ven_once_124, ven_drop_28 := hpl.ven_drop_28,
    ven_drop_58 := hpl.ven_drop_58, ven_drop_64 := hpl.ven_drop_64,
    ven_drop_68 := hpl.ven_drop_68, ven_drop_84 := hpl.ven_drop_84,
    ven_drop_c8 := hpl.ven_drop_c8, ven_drop_2d4 := hpl.ven_drop_2d4,
    ven_cl_ec := hpl.ven_cl_ec, ven_cl_138 := hpl.ven_cl_138, ven_cl_178 := hpl.ven_cl_178,
    ven_cl_18c := hpl.ven_cl_18c, ven_cl_1bc := hpl.ven_cl_1bc,
    sym_lang_start := hpl.sym_lang_start, sym_cas8_relax := hpl.sym_cas8_relax,
    unix_bound_124 := hpl.unix_bound_124, ven_ls_7c := hpl.ven_ls_7c,
    ven_ls_b4 := hpl.ven_ls_b4, ven_ls_248 := hpl.ven_ls_248, ven_ls_258 := hpl.ven_ls_258,
    ven_ls_290 := hpl.ven_ls_290, ven_ls_2d8 := hpl.ven_ls_2d8, ven_ls_308 := hpl.ven_ls_308,
    ven_ls_318 := hpl.ven_ls_318, ven_ls_374 := hpl.ven_ls_374, ven_mk_c8 := hpl.ven_mk_c8,
    ven_mk_dc := hpl.ven_mk_dc, ven_mk_110 := hpl.ven_mk_110, ven_mk_128 := hpl.ven_mk_128,
    ven_mk_148 := hpl.ven_mk_148 }

/-! ## 2. Persistent Code / Read-Only / GOT Context (`RustStdCodeCtx`, `RustStdCtx`) -/

/-- Persistent `CodeAtomLoaded`, `RODataAtomLoaded`, and `GotSlotFrozen` bundle for all verified
    `RustStd` entrypoints (`Rt`, `Alloc`, `Builtins`, `Fmt`, and `Io`). -/
def RustStdCodeCtx (pl : LinkPlacement) : SepProp :=
  langStartCodeCtx pl ∗
  RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_10Atom pl ∗
  -- `Alloc` & outlined prologues
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗
  CodeAtomLoaded finishGrowAtom pl ∗
  CodeAtomLoaded doReserveU8Atom pl ∗
  CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl ∗
  CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl ∗
  -- `Builtins` CPU feature constructors
  CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
  CodeAtomLoaded init_cpu_featuresAtom pl ∗
  CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
  -- `Fmt`
  CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
  CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl ∗
  CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  -- `Io` (`stdin` & `read_to_end`)
  CodeAtomLoaded stdinAtom pl ∗
  CodeAtomLoaded stdinInitializeAtom pl ∗
  CodeAtomLoaded stdinInitClosureAtom pl ∗
  RODataAtomLoaded stdinInitVtableDataAtom pl ∗
  CodeAtomLoaded stdinReadToEndAtom pl ∗
  CodeAtomLoaded bufReaderStdinReadToEndAtom pl ∗
  CodeAtomLoaded defaultReadToEndAtom pl ∗
  CodeAtomLoaded smallProbeReadAtom pl ∗
  -- `Io` (`stdout`, `cleanup`, `write_fmt`, `__print`)
  CodeAtomLoaded stdoutInitializeAtom pl ∗
  CodeAtomLoaded stdoutInitClosureAtom pl ∗
  RODataAtomLoaded stdoutInitVtableDataAtom pl ∗
  CodeAtomLoaded stdoutCleanupInitializeAtom pl ∗
  CodeAtomLoaded stdoutCleanupClosureAtom pl ∗
  RODataAtomLoaded stdoutCleanupVtableDataAtom pl ∗
  CodeAtomLoaded dropGlueLineWriterStdoutAtom pl ∗
  CodeAtomLoaded
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl ∗
  CodeAtomLoaded
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl ∗
  CodeAtomLoaded lockWriteAllAtom pl ∗
  CodeAtomLoaded adapterStdoutLockWriteStrAtom pl ∗
  RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ∗
  GotSlotFrozen pl (.sym osFunctionsSym false) ∗
  CodeAtomLoaded stdoutWriteFmtAtom pl ∗
  CodeAtomLoaded stdioPrintAtom pl ∗
  CodeAtomLoaded printToBufferIfCaptureUsedAtom pl

instance instSepPersistentRustStdCodeCtx (pl : LinkPlacement) :
    SepPersistent (RustStdCodeCtx pl) := by
  unfold RustStdCodeCtx; infer_instance

/-- Combined persistent context for `mkRustStdIface`: `m.Ctx`, `RustStdCodeCtx pl`, and
    caller-supplied persistent context `extraCtx` (for `MuslRust` leaves + binary allocator shims). -/
def RustStdCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (extraCtx : SepProp) : SepProp :=
  m.Ctx ∗ RustStdCodeCtx pl ∗ extraCtx

instance instSepPersistentRustStdCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (extraCtx : SepProp) [SepPersistent extraCtx] :
    SepPersistent (RustStdCtx pl m extraCtx) := by
  unfold RustStdCtx; infer_instance

/-- `.data.rel.ro` vtable slot `+0x20` (`FnMut::call_mut`) for `rt::cleanup` `Once::call_once`. -/
theorem cleanupVtable_fnMut_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_10Atom pl ⊢
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
        (pl.atomAddr rtCleanupClosureAtom.id) :=
  roDataAtomLoaded_abs64_slot
    (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_10Atom) (pl := pl) (off := 0x20)

/-! ## 3. Initial Mutable Globals (`RustStdGlobalsInit`) & Runtime I/O State Aliases -/

/-- Uninitialized/zeroed `.data` and `.bss` globals owned by `RustStd` before runtime startup:
    - `std::io::stdio::stdin::INSTANCE` (`OnceLock`, 56 B `.data`, `Once = 3`),
    - `std::io::stdio::STDOUT` (`OnceLock`, 64 B `.data`, `Once = 3`),
    - `std::rt::cleanup::CLEANUP` (`Once`, 4 B `.data`, `Once = 3`),
    - `std::io::stdio::OUTPUT_CAPTURE_USED` (1 B `.bss`),
    - `std::panicking::panic_count::GLOBAL_PANIC_COUNT` (8 B `.bss`),
    - `std::sys::pal::unix::ON_BROKEN_PIPE_USED` merged runtime `.bss` block (124 B `.bss`),
    - `__aarch64_have_lse_atomics` (1 B `.bss`) and `__aarch64_cpu_features` (8 B `.bss`). -/
def RustStdGlobalsInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit stdinInstanceAtom pl ∗
  RWDataAtomInit stdoutGlobalAtom pl ∗
  RWDataAtomInit rNvNvNtCsiKaSbYLw9fL_3std2rt7cleanup7CLEANUPAtom pl ∗
  BssDataAtomInit outputCaptureUsedAtom pl ∗
  BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
  BssDataAtomInit rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom pl ∗
  BssDataAtomInit aarch64_have_lse_atomicsAtom pl ∗
  BssDataAtomInit aarch64_cpu_featuresAtom pl

/-- Unused padding/slack slices inside `ON_BROKEN_PIPE_USED_0Atom` (`124` B) preserved untouched
    outside `langStartUnixInitGlobals`. -/
def RustStdUnixGlobalsSlack (pl : LinkPlacement) : SepProp :=
  let base := unixGlobalsAddr pl
  ptsTo base .full (List.replicate 4 0#8) ∗
  ptsTo (base + 5#64) .full (List.replicate 11 0#8) ∗
  ptsTo (base + 48#64) .full (List.replicate 16 0#8) ∗
  ptsTo (base + 69#64) .full (List.replicate 3 0#8) ∗
  ptsTo (base + 112#64) .full (List.replicate 12 0#8)

/-- Unpack `RWDataAtomInit rNvNvNtCsiKaSbYLw9fL_3std2rt7cleanup7CLEANUPAtom pl` into `Once = 3#32`. -/
theorem cleanupGlobal_rwInit_ptsToU32 (pl : LinkPlacement) :
    RWDataAtomInit rNvNvNtCsiKaSbYLw9fL_3std2rt7cleanup7CLEANUPAtom pl ⊢
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 := by
  unfold RWDataAtomInit
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  rw [dataAtomRealizesSlice_noRelocs_eq hreal (by rfl) (by decide)]
  exact Entails.rfl

/-- Unpack `BssDataAtomInit ON_BROKEN_PIPE_USED_0Atom pl` + `GLOBAL_PANIC_COUNTAtom` into
    `langStartUnixInitGlobals pl .full .full .full ∗ RustStdUnixGlobalsSlack pl`. -/
theorem unixGlobals_bss_unpack {pl : LinkPlacement}
    (hsym_panic :
      pl.symAddr globalPanicCountSym =
        pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.id) :
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      BssDataAtomInit rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom pl ⊢
      langStartUnixInitGlobals pl .full .full .full ∗ RustStdUnixGlobalsSlack pl := by
  have hpanic :
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl =
        ptsToU64 (pl.symAddr globalPanicCountSym) .full 0#64 := by
    rw [hsym_panic]; rfl
  rw [hpanic]
  have hsplit :
      BssDataAtomInit rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom pl =
        (let b := unixGlobalsAddr pl
         ptsTo b .full (List.replicate 4 0#8) ∗
         ptsToU8 (b + 4#64) .full 0#8 ∗
         ptsTo (b + 5#64) .full (List.replicate 11 0#8) ∗
         ptsToU64 (b + 16#64) .full 0#64 ∗
         ptsToU64 (b + 24#64) .full 0#64 ∗
         ptsToU64 (b + 32#64) .full 0#64 ∗
         ptsToU64 (b + 40#64) .full 0#64 ∗
         ptsTo (b + 48#64) .full (List.replicate 16 0#8) ∗
         ptsToU32 (b + 64#64) .full 0#32 ∗
         ptsToU8 (b + 68#64) .full 0#8 ∗
         ptsTo (b + 69#64) .full (List.replicate 3 0#8) ∗
         ptsToU64 (b + 72#64) .full 0#64 ∗
         ptsToU64 (b + 80#64) .full 0#64 ∗
         ptsToU64 (b + 88#64) .full 0#64 ∗
         ptsToU64 (b + 96#64) .full 0#64 ∗
         ptsToU64 (b + 104#64) .full 0#64 ∗
         ptsTo (b + 112#64) .full (List.replicate 12 0#8)) := by
    unfold BssDataAtomInit
    have hbytes :
        List.replicate
          rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.size (0#8) =
          List.replicate 4 0#8 ++ ([0#8] ++ (List.replicate 11 0#8 ++
          (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++
          (List.replicate 16 0#8 ++ (leBytes32 0#32 ++ ([0#8] ++ (List.replicate 3 0#8 ++
          (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++
          (leBytes64 0#64 ++ List.replicate 12 0#8))))))))))))))) := by decide
    rw [hbytes]
    change ptsTo (unixGlobalsAddr pl) .full _ = _
    iterate 16 rw [ptsTo_append (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  rw [hsplit]
  dsimp only [langStartUnixInitGlobals, langStartThreadInfoGlobals, RustStdUnixGlobalsSlack]
  sep_cancel

/-- Turnkey unpacking of `RustStdGlobalsInit pl` into the exact entry resources consumed by
    `init_have_lse_atomics`, `__init_cpu_features`, `lang_start_internal`, `stdin`, and `__print`. -/
theorem rustStdGlobalsInit_unpack {pl : LinkPlacement} (hpl : RustStdPlacement pl) :
    RustStdGlobalsInit pl ⊢
      RWDataAtomInit stdinInstanceAtom pl ∗
      RWDataAtomInit stdoutGlobalAtom pl ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
      langStartUnixInitGlobals pl .full .full .full ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
      RustStdUnixGlobalsSlack pl := by
  unfold RustStdGlobalsInit
  have hlse :
      BssDataAtomInit aarch64_have_lse_atomicsAtom pl =
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 := by
    rw [hpl.sym_have_lse]; rfl
  have hcpu :
      BssDataAtomInit aarch64_cpu_featuresAtom pl =
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 := rfl
  rw [output_capture_used_bss_ptsToU8, hlse, hcpu]
  have hcl := cleanupGlobal_rwInit_ptsToU32 pl
  have hunix := unixGlobals_bss_unpack hpl.sym_global_panic_count
  let rest :=
    RWDataAtomInit stdinInstanceAtom pl ∗ RWDataAtomInit stdoutGlobalAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
    ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64
  refine Entails.trans ?_
    (Entails.trans (sepConj_mono hcl (sepConj_mono hunix (@Entails.rfl rest))) ?_)
  · dsimp only [rest]; sep_cancel
  · dsimp only [rest]; sep_cancel

/-- Cleanly re-exported runtime representation of an initialized `std::io::stdio::stdin` singleton. -/
abbrev StdinReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  StdinInstanceReady pl m

/-- Cleanly re-exported runtime representation of an initialized `std::io::stdio::STDOUT` singleton
    carrying buffered line bytes `bufBytes`. -/
abbrev StdoutReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : SepProp :=
  StdoutInstanceReady pl m bufBytes

/-- Decompose `StdoutReady pl m bufBytes` into the exact `stdoutReentrantLockUnlocked`,
    `StdoutLineWriterReady`, and `Once = 0#32` components expected by `langStartMainInitPost`. -/
theorem stdoutReady_to_cleanup {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) :
    StdoutReady pl m bufBytes ⊢
      ⌜stdoutGlobalAddr pl ≠ 0#64 ∧
        (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
      stdoutReentrantLockUnlocked pl ∗
      StdoutLineWriterReady pl m bufBytes ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) := by
  dsimp only [StdoutReady, StdoutInstanceReady, StdoutPayloadReady, stdoutReentrantLockUnlocked]
  sep_cancel

/-! ## 4. Shim-Parameterized `LineWriter<StdoutRaw>` Drop Glue & External Dependency Bundles -/

private theorem bwFields_pad7_to_uninit32' (bwPtr cap bufPtr : BitVec 64) :
    (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
      ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) ⊢
      |==> ptsToUninit bwPtr 32 := by
  unfold bufWriterStdoutFields ptsToU64 ptsToU8
  let bs32 := leBytes64 cap ++ (leBytes64 bufPtr ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)))
  have h1 : (leBytes64 cap).length = 8 := rfl
  have h2 : (leBytes64 bufPtr).length = 8 := rfl
  have h3 : (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)).length = 16 := rfl
  have hb1 : (leBytes64 cap).length +
      (leBytes64 bufPtr ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8))).length ≤ 2 ^ 64 := by
    rw [List.length_append, h1, h2, h3]; decide
  have hb2 : (leBytes64 bufPtr).length +
      (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)).length ≤ 2 ^ 64 := by
    rw [h2, h3]; decide
  have hlen : bs32.length = 32 := by
    dsimp only [bs32]; rw [List.length_append, List.length_append, h1, h2, h3]
  have hmerge :
      ptsTo bwPtr .full bs32 =
        ((ptsTo bwPtr .full (leBytes64 cap) ∗
          ptsTo (bwPtr + 0x8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (bwPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
          ptsTo (bwPtr + 0x18#64) .full [0#8]) ∗
          ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) := by
    dsimp only [bs32]
    rw [ptsTo_append hb1, ptsTo_append hb2, ptsTo_append (by decide), ptsTo_append (by decide)]
    simp only [BitVec.add_assoc]; ac_rfl
  refine Entails.trans (Entails.of_eq hmerge.symm) ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full bwPtr bs32

/-- Discharges `dropGlueLineWriterStdoutSpec` via any `AbiCallOk` contract for `__rust_dealloc`
    (supporting 4-byte `b __rdl_dealloc` shims in `rustc` binaries without symbol-address equality). -/
theorem drop_glue_line_writer_stdout_shim_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocStackNeed : Nat)
    (bufBytes outBytes : List (BitVec 8))
    (hbase_al : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (hbase_bnd : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_flush : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x20 = none)
    (hven_dealloc : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x68 = none)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hdealloc : ∀ bufPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        (freeBlockBudgetSpec m.Heap m.Block bufPtr 1024 physAvail slotsAvail deallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) ctx
      (dropGlueLineWriterStdoutSpec pl (48 + Nat.max 144 deallocStackNeed)
        (StdoutLineWriterReady pl m bufBytes ∗
          m.Heap physAvail slotsAvail ∗
          stdoutStream outBytes)
        (m.Heap physAvail slotsAvail ∗
          stdoutStream (outBytes ++ bufBytes))) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueLineWriterStdoutSpec]
  apply Reaches.assert_pure (φ := rb.x0 = stdoutGlobalAddr pl + 24#64) (by sep_frame); intro hx0
  conv =>
    arg 3
    dsimp only [StdoutLineWriterReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun bufPtr => ?_
  apply Reaches.assert_pure
    (φ := bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes)
    (by sep_frame)
  rintro ⟨hbuf_ne, _hbuf_al, _hbuf_va, hbuf_64, hinv⟩
  have hlt24 : (stdoutGlobalAddr pl).toNat + 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) hbase_bnd
  have hadd24 : (stdoutGlobalAddr pl + 24#64).toNat = (stdoutGlobalAddr pl).toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24]
  have hbw_al : (stdoutGlobalAddr pl + 24#64).toNat % 8 = 0 := by omega
  have hbw_25 : (stdoutGlobalAddr pl + 24#64).toNat + 25 ≤ 2 ^ 64 :=
    Nat.le_trans (by omega) hbase_bnd
  have hbuf_len : bufBytes.length ≤ 1024 := hinv.1
  have hbuf_cap64 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  have hcap_err : 1024 < syscallErrThreshold.toNat := by decide
  sym_stack_alloc 48
  rw [show 48 + Nat.max 144 deallocStackNeed - 48 = Nat.max 144 deallocStackNeed by omega]
  dsimp only [bufWriterStdoutFields]
  sym_steps 3
  rw [hx0]
  sym_steps
  refine Reaches.mono_pre
    (P' := bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗ ?_)
    (by dsimp only [bufWriterStdoutFields]; sep_frame; exact Entails.rfl) ?_
  have hflush := buf_writer_flush_buf_atom_ok
    (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes outBytes
    hcode_flush hven_write hven_memmove hwrite hmemmove
  sym_call hflush
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_fl
  rw [hx0_fl]
  dsimp only [bufWriterStdoutFields]
  sym_steps
  have hdealloc0 := hdealloc bufPtr
  dsimp only [Pure.STDOUT_BUF_CAP]
  sym_call hdealloc0
  have hrefund : Mallocng.Pure.freePhysRefund 1024 = 0 := by decide
  rw [hrefund, Nat.add_zero]
  sym_steps
  sym_stack_free
  rw [show Nat.max 144 deallocStackNeed + 48 = 48 + Nat.max 144 deallocStackNeed by omega]
  have h49 : stdoutGlobalAddr pl + 49#64 = (stdoutGlobalAddr pl + 24#64) + 25#64 := by
    simp only [BitVec.add_assoc]; rfl
  rw [h49]
  have huninit := bwFields_pad7_to_uninit32' (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr
  dsimp only [bufWriterStdoutFields] at huninit
  apply Reaches.bupd_left
    (Q := ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗
      (ctx ∗ regsOwn _ ∗ StackBelow rb.sp (48 + Nat.max 144 deallocStackNeed) ∗
        m.Heap physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes)))
  · refine Entails.trans ?_ (Entails.trans (sepConj_mono huninit Entails.rfl) (bupd_frame_r _ _))
    sep_cancel
  · sym_ret

/-- Binary-crate `alloc_shim` contracts (`__rust_alloc`, `__rust_dealloc`, `__rust_realloc`,
    `__rust_no_alloc_shim_is_unstable_v2`) supplied to `mkRustStdIface`. -/
structure RustStdAllocShimDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraCtx : SepProp) (m : MallocngIface onExit pl) where
  allocStackNeed : Nat
  deallocStackNeed : Nat
  reallocStackNeed : Nat
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      extraCtx rustNoAllocShimSpec
  rust_alloc_ok : ∀ (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      extraCtx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  rust_dealloc_block_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      extraCtx (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocStackNeed)
  rust_realloc_ok :
    ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        extraCtx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)

/-- External `MuslRust` leaf contracts (`read`, `write`, `memcpy`, `memmove`, `getauxval`)
    supplied to `mkRustStdIface` for stdio, `RawVec` probe-read, cleanup, and CPU feature init. -/
structure RustStdIoMuslDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraCtx : SepProp) : Prop where
  read_ok : ∀ (rem : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "read") extraCtx (muslStdinReadSpec rem)
  write_ok : ∀ (dq : Dfrac) (bs outBytes : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "write") extraCtx (muslStdoutWriteSpec dq bs outBytes)
  memcpy_ok : ∀ (dq : Dfrac) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") extraCtx (memcpyUninitSpec dq bs)
  memmove_ok :
    AbiCallOk onExit (pl.symAddr "memmove") extraCtx (memmoveSpec .full [] [])
  getauxval_ok : ∀ (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
      (pairs : List (BitVec 64 × BitVec 64)),
    AbiCallOk onExit (pl.symAddr "getauxval") extraCtx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs)

end VerifiedLibraries.RustStd

end
