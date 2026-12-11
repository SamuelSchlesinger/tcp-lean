/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Auxv
public import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Abort
public import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Lock
public import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
public import VerifiedLibraries.MuslRust.Proofs.Leaves.MemmoveBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mremap
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Poll
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Read
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibc
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaltstack
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf
public import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy
public import VerifiedLibraries.MuslRust.Proofs.Leaves.VmaSyscalls
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Write
public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps
public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.ExitFini
public import VerifiedLibraries.MuslRust.Proofs.Startup.Exit
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibc
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartMain
public import VerifiedLibraries.MuslRust.Proofs.Startup.SetThreadArea
public import VerifiedLibraries.MuslRust.Proofs.Startup.Start
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.StdioExit
public import VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit
public import VerifiedLibraries.MuslRust.Proofs.Startup.ExecveBridge

/-!
# Verified Rust-Sysroot Musl Runtime Umbrella (`VerifiedLibraries.MuslRust`)

- **Layer / Role**: Reusable static musl C runtime umbrella for `aarch64-unknown-linux-musl`
  binaries linked against the Rust sysroot (`self-contained/{crt1.o,crti.o,crtbegin.o,crtend.o,crtn.o}`
  and non-allocator `libc.a` objects).
- **Purpose**:
  1. Re-exports all extracted `MuslRust` code/data atoms and verified leaf + startup proof modules
     (`AllocDeps`, `ExecveBridge`, CRT startup/exit, TLS/auxv initialization, stdio, memory,
     `mmap`/`mprotect`/`munmap`/`mremap`, signals, and `poll`).
  2. Verifies `@[fn_spec]` registry completeness across all 89 `MuslRust` `CodeAtom`s via
     `#check_fn_specs`.
  3. Provides turnkey `MuslRustLeavesPlacement` and `MuslRustLeavesCtx` bundles for downstream
     Rust `std` and binary linking proofs.
-/

@[expose] public section

set_option autoImplicit false

-- Verify `@[fn_spec]` coverage across all 98 `MuslRust` code atoms.
-- Ignored external/unreached targets:
--   * `"main"`: caller-supplied binary entry callback invoked by `__libc_start_main`.
--   * `"__cxa_finalize"`, `"__deregister_frame_info"`, `"__register_frame_info"`, `"__lsysinfo"`:
--     optional/weak external hooks (`crtbegin.o` / `defsysinfo.o`, `0` in static Rust musl ELFs).
--   * `"__lockfile"`, `"__unlockfile"`, `"fflush"`, `"__ofl_unlock"`: unreached buffered-`FILE`
--     locking/flushing paths (`__stdio_exit` runs with `ofl_head = NULL`, null `*__stdin_used` /
--     `*__stdout_used`, and untouched `__stderr_FILE`).
--   * `"getrlimit"`, `"__getauxval"`: unreached non-`_SC_PAGESIZE` switch arms in `sysconf`
--     (`getauxval` itself is verified under `@[fn_spec "getauxval"]`).
#check_fn_specs [
  VerifiedLibraries.MuslRust.abortAtom,
  VerifiedLibraries.MuslRust.abort_lock_text_s0Atom,
  VerifiedLibraries.MuslRust.abort_text_s0Atom,
  VerifiedLibraries.MuslRust.block_all_sigsAtom,
  VerifiedLibraries.MuslRust.block_app_sigsAtom,
  VerifiedLibraries.MuslRust.block_text_s0Atom,
  VerifiedLibraries.MuslRust.close_fileAtom,
  VerifiedLibraries.MuslRust.copy_tlsAtom,
  VerifiedLibraries.MuslRust.crtbegin_text_s0Atom,
  VerifiedLibraries.MuslRust.crtend_text_s0Atom,
  VerifiedLibraries.MuslRust.crti_text_s0Atom,
  VerifiedLibraries.MuslRust.crtn_fini_s4Atom,
  VerifiedLibraries.MuslRust.crtn_init_s3Atom,
  VerifiedLibraries.MuslRust.crtn_text_s0Atom,
  VerifiedLibraries.MuslRust.default_attr_text_s0Atom,
  VerifiedLibraries.MuslRust.defsysinfo_text_s0Atom,
  VerifiedLibraries.MuslRust.do_finiAtom,
  VerifiedLibraries.MuslRust.do_initAtom,
  VerifiedLibraries.MuslRust.environ_text_s0Atom,
  VerifiedLibraries.MuslRust.errno_locationAtom,
  VerifiedLibraries.MuslRust.errno_location_text_s0Atom,
  VerifiedLibraries.MuslRust.exitAtom,
  VerifiedLibraries.MuslRust.exit_exitAtom,
  VerifiedLibraries.MuslRust.exit_exit_text_s0Atom,
  VerifiedLibraries.MuslRust.exit_text_s0Atom,
  VerifiedLibraries.MuslRust.fflushAtom,
  VerifiedLibraries.MuslRust.fflush_text_s0Atom,
  VerifiedLibraries.MuslRust.finiAtom,
  VerifiedLibraries.MuslRust.funcs_on_exitAtom,
  VerifiedLibraries.MuslRust.getauxvalAtom,
  VerifiedLibraries.MuslRust.getauxval_text_s0Atom,
  VerifiedLibraries.MuslRust.get_handler_setAtom,
  VerifiedLibraries.MuslRust.initAtom,
  VerifiedLibraries.MuslRust.init_libcAtom,
  VerifiedLibraries.MuslRust.init_sspAtom,
  VerifiedLibraries.MuslRust.init_tlsAtom,
  VerifiedLibraries.MuslRust.init_tls_text_s0Atom,
  VerifiedLibraries.MuslRust.init_tpAtom,
  VerifiedLibraries.MuslRust.libc_exit_finiAtom,
  VerifiedLibraries.MuslRust.libc_sigactionAtom,
  VerifiedLibraries.MuslRust.libc_start_initAtom,
  VerifiedLibraries.MuslRust.libc_start_mainAtom,
  VerifiedLibraries.MuslRust.libc_start_main_initAtom,
  VerifiedLibraries.MuslRust.libc_start_main_stage2Atom,
  VerifiedLibraries.MuslRust.libc_start_main_text_s0Atom,
  VerifiedLibraries.MuslRust.libc_text_s0Atom,
  VerifiedLibraries.MuslRust.lockAtom,
  VerifiedLibraries.MuslRust.lock_text_s0Atom,
  VerifiedLibraries.MuslRust.memcpyAtom,
  VerifiedLibraries.MuslRust.memmoveAtom,
  VerifiedLibraries.MuslRust.memmove_text_s0Atom,
  VerifiedLibraries.MuslRust.memsetAtom,
  VerifiedLibraries.MuslRust.mmapAtom,
  VerifiedLibraries.MuslRust.mmap_text_s0Atom,
  VerifiedLibraries.MuslRust.mprotectAtom,
  VerifiedLibraries.MuslRust.mprotect_text_s0Atom,
  VerifiedLibraries.MuslRust.mremapAtom,
  VerifiedLibraries.MuslRust.mremap_text_s0Atom,
  VerifiedLibraries.MuslRust.mremap_vm_waitAtom,
  VerifiedLibraries.MuslRust.munmapAtom,
  VerifiedLibraries.MuslRust.munmap_text_s0Atom,
  VerifiedLibraries.MuslRust.munmap_vm_waitAtom,
  VerifiedLibraries.MuslRust.ofl_lockAtom,
  VerifiedLibraries.MuslRust.ofl_text_s0Atom,
  VerifiedLibraries.MuslRust.ofl_unlockAtom,
  VerifiedLibraries.MuslRust.pollAtom,
  VerifiedLibraries.MuslRust.poll_text_s0Atom,
  VerifiedLibraries.MuslRust.raiseAtom,
  VerifiedLibraries.MuslRust.raise_text_s0Atom,
  VerifiedLibraries.MuslRust.readAtom,
  VerifiedLibraries.MuslRust.read_text_s0Atom,
  VerifiedLibraries.MuslRust.restoreAtom,
  VerifiedLibraries.MuslRust.restore_sigsAtom,
  VerifiedLibraries.MuslRust.set_thread_areaAtom,
  VerifiedLibraries.MuslRust.sigactionAtom,
  VerifiedLibraries.MuslRust.sigaction_text_s0Atom,
  VerifiedLibraries.MuslRust.sigaltstackAtom,
  VerifiedLibraries.MuslRust.sigaltstack_text_s0Atom,
  VerifiedLibraries.MuslRust.signal_text_s0Atom,
  VerifiedLibraries.MuslRust.startAtom,
  VerifiedLibraries.MuslRust.start_cAtom,
  VerifiedLibraries.MuslRust.stderr_text_s0Atom,
  VerifiedLibraries.MuslRust.stdio_exitAtom,
  VerifiedLibraries.MuslRust.stdio_exit_text_s0Atom,
  VerifiedLibraries.MuslRust.syscallAtom,
  VerifiedLibraries.MuslRust.syscall_cpAtom,
  VerifiedLibraries.MuslRust.syscall_cp_cAtom,
  VerifiedLibraries.MuslRust.syscall_cp_text_s0Atom,
  VerifiedLibraries.MuslRust.syscall_retAtom,
  VerifiedLibraries.MuslRust.syscall_ret_text_s0Atom,
  VerifiedLibraries.MuslRust.syscall_text_s0Atom,
  VerifiedLibraries.MuslRust.sysconfAtom,
  VerifiedLibraries.MuslRust.sysconf_text_s0Atom,
  VerifiedLibraries.MuslRust.sysv_signalAtom,
  VerifiedLibraries.MuslRust.unlockAtom,
  VerifiedLibraries.MuslRust.vm_waitAtom,
  VerifiedLibraries.MuslRust.writeAtom,
  VerifiedLibraries.MuslRust.write_text_s0Atom
] ignoring [
  "main",
  "__cxa_finalize",
  "__deregister_frame_info",
  "__register_frame_info",
  "__lsysinfo",
  "__lockfile",
  "__unlockfile",
  "fflush",
  "__ofl_unlock",
  "getrlimit",
  "__getauxval"
]

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Turnkey `MuslRust` Leaf Placement & Persistent Code Context -/

/-- Pure symbol-resolution, weak-binding, and veneer-absence side conditions for all `MuslRust`
    leaf functions (`AllocDeps` + `read`, `write`, `memmove`, `memset`, `poll`, `sysconf`,
    `getauxval`, `signal`, `sigaction`, `sigaltstack`). Every field defaults to `by decide` so
    concrete linked ELF placements discharge `MuslRustLeavesPlacement pl` via `{}`. -/
structure MuslRustLeavesPlacement (pl : LinkPlacement) : Prop where
  sym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by decide
  sym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  sym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by decide
  ndef_vw : pl.undefWeak "__vm_wait" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by decide
  sym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by decide
  sym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by decide
  sym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by decide
  sym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_poll : pl.symAddr "poll" = pl.atomAddr pollAtom.id := by decide
  sym_sysconf : pl.symAddr "sysconf" = pl.atomAddr sysconfAtom.id := by decide
  sym_getauxval : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  sym_signal : pl.symAddr "signal" = pl.atomAddr sysv_signalAtom.id := by decide
  sym_sigaction : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id := by decide
  sym_dunder_sigaction : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id := by decide
  sym_libc_sigaction : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id := by decide
  sym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id := by decide
  sym_sigaltstack : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id := by decide
  ven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by decide
  ven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by decide
  ven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by decide
  ven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by decide
  ven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by decide
  ven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by decide
  ven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by decide
  ven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x28 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x30 = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by decide
  ven_poll_cp : pl.veneerAt pollAtom.id 0x64 = none := by decide
  ven_poll_ret : pl.veneerAt pollAtom.id 0x68 = none := by decide
  ven_memmove_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none := by decide
  ven_getauxval_errno : pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  ven_signal_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none := by decide
  ven_sigaction_2c : pl.veneerAt sigactionAtom.id 0x2c = none := by decide
  ven_libc_sigaction_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none := by decide
  ven_libc_sigaction_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none := by decide
  ven_libc_sigaction_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none := by decide
  ven_sigaltstack_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none := by decide

/-- Combined persistent code and `.rodata` context for all `MuslRust` leaf functions. -/
def MuslRustLeavesCtx (pl : LinkPlacement) : SepProp :=
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded pollAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded sysconfAtom pl ∗
  RODataAtomLoaded values_4486Atom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  signalCodeCtx pl ∗
  CodeAtomLoaded sigaltstackAtom pl

instance instSepPersistentMuslRustLeavesCtx (pl : LinkPlacement) :
    SepPersistent (MuslRustLeavesCtx pl) := by
  unfold MuslRustLeavesCtx; infer_instance

theorem MuslRustLeavesCtx_allocDeps (pl : LinkPlacement) :
    MuslRustLeavesCtx pl ⊢ MuslAllocDepsCtx pl :=
  sepConj_elim_left _ _

/-- Instantiate `MuslAllocDepsIface onExit pl` from `MuslRustLeavesPlacement pl`. -/
def muslAllocDepsOfPlacement (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MuslRustLeavesPlacement pl) : MuslAllocDepsIface onExit pl :=
  muslAllocDepsIface onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

/-- Instantiate `MuslAllocVmaDepsIface onExit pl` from `MuslRustLeavesPlacement pl`. -/
def muslAllocVmaDepsOfPlacement (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MuslRustLeavesPlacement pl) : MuslAllocVmaDepsIface onExit pl :=
  muslAllocVmaDepsIface onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

theorem muslRust_read_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (read_sym_ok rem hpl.sym_read hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.sym_ret
      hpl.ven_cp_c hpl.ven_read_cp hpl.ven_read_ret)

theorem muslRust_write_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq bs outBytes) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (write_sym_ok dq bs outBytes hpl.sym_write hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.sym_ret
      hpl.ven_cp_c hpl.ven_write_cp hpl.ven_write_ret)

theorem muslRust_memmove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (memmove_sym_ok dq dstBs srcBs hpl.sym_memmove hpl.sym_memcpy hpl.ndef_memcpy
      hpl.ven_memmove_memcpy)

theorem muslRust_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl) :
    AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx; sep_cancel))
    (memset_uninit_sym_ok hpl.sym_memset)

theorem muslRust_poll_stdio_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (ufdsBs rem : List (BitVec 8)) (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) :
    AbiCallOk onExit (pl.symAddr "poll") ctx (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (poll_stdio_sym_ok ufdsBs rem dq1 dq2 e1 e2 hpl.sym_poll hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c
      hpl.sym_ret hpl.ven_cp_c hpl.ven_poll_cp hpl.ven_poll_ret)

theorem muslRust_sysconf_pagesize_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.symAddr "sysconf") ctx
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx; sep_cancel))
    (sysconf_pagesize_sym_ok dqLibc hpl.sym_sysconf)

theorem muslRust_getauxval_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64)) :
    AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (getauxval_sym_ok auxvPtr dqLibc dqAuxv pairs hpl.sym_getauxval hpl.sym_errno_alias
      hpl.ven_getauxval_errno)

theorem muslRust_signal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) :
    AbiCallOk onExit (pl.symAddr "signal") ctx (signalSpec pl dqThr thrByte acts) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx; sep_cancel))
    (signal_sym_ok dqThr thrByte acts hpl.sym_signal hpl.sym_dunder_sigaction
      hpl.sym_libc_sigaction hpl.sym_memcpy hpl.sym_eintr hpl.sym_ret hpl.ven_signal_44
      hpl.ven_sigaction_2c hpl.ven_libc_sigaction_138 hpl.ven_libc_sigaction_170
      hpl.ven_libc_sigaction_1a0)

theorem muslRust_sigaction_query_old_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl) :
    AbiCallOk onExit (pl.symAddr "sigaction") ctx sigactionQueryOldUninitSpec :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx signalCodeCtx; sep_cancel))
    (sigaction_query_old_uninit_sym_ok hpl.sym_sigaction hpl.sym_libc_sigaction hpl.sym_memcpy
      hpl.sym_ret hpl.ven_sigaction_2c hpl.ven_libc_sigaction_170 hpl.ven_libc_sigaction_1a0)

theorem muslRust_sigaction_query_old_own_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (acts : BitVec 32 → SigAction) :
    AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionQueryOldOwnUninitSpec acts) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx signalCodeCtx; sep_cancel))
    (sigaction_query_old_own_uninit_sym_ok acts hpl.sym_sigaction hpl.sym_libc_sigaction
      hpl.sym_memcpy hpl.sym_ret hpl.ven_sigaction_2c hpl.ven_libc_sigaction_170
      hpl.ven_libc_sigaction_1a0)

theorem muslRust_sigaction_set_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "sigaction") ctx
      (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx signalCodeCtx; sep_cancel))
    (sigaction_set_null_sym_ok dqThr dqAct thrByte acts actBs hpl.sym_sigaction
      hpl.sym_libc_sigaction hpl.sym_memcpy hpl.sym_eintr hpl.sym_ret hpl.ven_sigaction_2c
      hpl.ven_libc_sigaction_138 hpl.ven_libc_sigaction_170)

theorem muslRust_sigaltstack_query_uoss_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (sas : SigAltStack) :
    AbiCallOk onExit (pl.symAddr "sigaltstack") ctx (sigaltstackQueryUossSpec sas) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (sigaltstack_query_uoss_sym_ok sas hpl.sym_sigaltstack hpl.sym_ret hpl.ven_sigaltstack_ret)

theorem muslRust_sigaltstack_set_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "sigaltstack") ctx (sigaltstackSetNullSpec sas dq ussBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (sigaltstack_set_null_sym_ok sas dq ussBs hpl.sym_sigaltstack hpl.sym_ret
      hpl.ven_sigaltstack_ret)

theorem muslRust_sigaltstack_disable_pad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustLeavesPlacement pl) (hctx : ctx ⊢ MuslRustLeavesCtx pl)
    (sas : SigAltStack) (stackSz : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "sigaltstack") ctx (sigaltstackDisablePadSpec sas stackSz) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (sigaltstack_disable_pad_sym_ok sas stackSz hpl.sym_sigaltstack hpl.sym_ret
      hpl.ven_sigaltstack_ret)

end VerifiedLibraries.MuslRust

end
