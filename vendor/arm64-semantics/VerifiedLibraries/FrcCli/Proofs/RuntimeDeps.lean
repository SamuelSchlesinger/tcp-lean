/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Start
public import VerifiedLibraries.Musl.Proofs.StaticInitTls
public import VerifiedLibraries.Musl.Proofs.InitDummy
public import VerifiedLibraries.Musl.Proofs.SyscallCp

/-!
# Hybrid `FrcCli` Runtime Leaf & CRT Atom Transport (`VerifiedLibraries.FrcCli.Proofs.RuntimeDeps`)

Establishes `rfl` definitional equalities between `VerifiedLibraries.FrcCli`'s extracted hybrid
static archive (`libfrc_cli_runtime.a`) and:
1. `VerifiedLibraries.Musl.*Atom` for all Zig 0.16.0 CRT, `__syscall_cp`, `read`, `write`, and
   global `.data`/`.bss` atoms (`crt1.o`, `__libc_start_main.o`, `__init_tls.o`, `exit.o`,
   `_Exit.o`, `__set_thread_area.o`, `read.o`, `write.o`, `__syscall_cp.o`, `default_attr.o`,
   `__environ.o`, `defsysinfo.o`, `libc.o`).
2. `VerifiedLibraries.MuslRust.*Atom` for all Rust 1.98.1 `self-contained/libc.a` allocator-dep,
   memory-operation, and `__syscall_ret` leaf atoms (`__errno_location.lo`, `__lock.lo`,
   `memcpy.lo`, `memset.lo`, `memmove.lo`, `mmap.lo`, `mprotect.lo`, `mremap.lo`, `munmap.lo`,
   `syscall_ret.lo`).

Transports `MuslAllocDepsIface`, `memset`, `memmove`, and `__syscall_ret` (`syscallRetOkSpec`,
`stackNeed = 32`) directly onto `VerifiedLibraries.FrcCli` atoms with zero proof duplication.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Definitional Atom Equalities (`rfl`) -/

theorem startAtom_eq_musl : startAtom = VerifiedLibraries.Musl.startAtom := rfl
theorem start_cAtom_eq_musl : start_cAtom = VerifiedLibraries.Musl.start_cAtom := rfl
theorem initAtom_eq_musl : initAtom = VerifiedLibraries.Musl.initAtom := rfl
theorem init_sspAtom_eq_musl : init_sspAtom = VerifiedLibraries.Musl.init_sspAtom := rfl
theorem init_libcAtom_eq_musl : init_libcAtom = VerifiedLibraries.Musl.init_libcAtom := rfl
theorem libc_start_initAtom_eq_musl :
    libc_start_initAtom = VerifiedLibraries.Musl.libc_start_initAtom := rfl
theorem libc_start_mainAtom_eq_musl :
    libc_start_mainAtom = VerifiedLibraries.Musl.libc_start_mainAtom := rfl
theorem libc_start_main_stage2Atom_eq_musl :
    libc_start_main_stage2Atom = VerifiedLibraries.Musl.libc_start_main_stage2Atom := rfl
theorem init_tpAtom_eq_musl : init_tpAtom = VerifiedLibraries.Musl.init_tpAtom := rfl
theorem copy_tlsAtom_eq_musl : copy_tlsAtom = VerifiedLibraries.Musl.copy_tlsAtom := rfl
theorem init_tlsAtom_eq_musl : init_tlsAtom = VerifiedLibraries.Musl.init_tlsAtom := rfl
theorem funcs_on_exitAtom_eq_musl :
    funcs_on_exitAtom = VerifiedLibraries.Musl.funcs_on_exitAtom := rfl
theorem libc_exit_finiAtom_eq_musl :
    libc_exit_finiAtom = VerifiedLibraries.Musl.libc_exit_finiAtom := rfl
theorem exitAtom_eq_musl : exitAtom = VerifiedLibraries.Musl.exitAtom := rfl
theorem exit_exitAtom_eq_musl : exit_exitAtom = VerifiedLibraries.Musl.exit_exitAtom := rfl
theorem set_thread_areaAtom_eq_musl :
    set_thread_areaAtom = VerifiedLibraries.Musl.set_thread_areaAtom := rfl
theorem readAtom_eq_musl : readAtom = VerifiedLibraries.Musl.readAtom := rfl
theorem writeAtom_eq_musl : writeAtom = VerifiedLibraries.Musl.writeAtom := rfl
theorem syscall_cp_cAtom_eq_musl : syscall_cp_cAtom = VerifiedLibraries.Musl.syscall_cp_cAtom := rfl
theorem syscall_cpAtom_eq_musl : syscall_cpAtom = VerifiedLibraries.Musl.syscall_cpAtom := rfl

theorem main_tlsAtom_eq_musl : main_tlsAtom = VerifiedLibraries.Musl.main_tlsAtom := rfl
theorem builtin_tlsAtom_eq_musl : builtin_tlsAtom = VerifiedLibraries.Musl.builtin_tlsAtom := rfl
theorem default_stacksizeAtom_eq_musl :
    default_stacksizeAtom = VerifiedLibraries.Musl.default_stacksizeAtom := rfl
theorem environAtom_eq_musl : environAtom = VerifiedLibraries.Musl.environAtom := rfl
theorem sysinfoAtom_eq_musl : sysinfoAtom = VerifiedLibraries.Musl.sysinfoAtom := rfl
theorem prognameAtom_eq_musl : prognameAtom = VerifiedLibraries.Musl.prognameAtom := rfl
theorem progname_fullAtom_eq_musl :
    progname_fullAtom = VerifiedLibraries.Musl.progname_fullAtom := rfl
theorem libcAtom_eq_musl : libcAtom = VerifiedLibraries.Musl.libcAtom := rfl
theorem hwcapAtom_eq_musl : hwcapAtom = VerifiedLibraries.Musl.hwcapAtom := rfl

theorem errno_locationAtom_eq_muslRust :
    errno_locationAtom = VerifiedLibraries.MuslRust.errno_locationAtom := rfl
theorem lockAtom_eq_muslRust : lockAtom = VerifiedLibraries.MuslRust.lockAtom := rfl
theorem unlockAtom_eq_muslRust : unlockAtom = VerifiedLibraries.MuslRust.unlockAtom := rfl
theorem memcpyAtom_eq_muslRust : memcpyAtom = VerifiedLibraries.MuslRust.memcpyAtom := rfl
theorem memsetAtom_eq_muslRust : memsetAtom = VerifiedLibraries.MuslRust.memsetAtom := rfl
theorem memmoveAtom_eq_muslRust : memmoveAtom = VerifiedLibraries.MuslRust.memmoveAtom := rfl
theorem vm_waitAtom_eq_muslRust : vm_waitAtom = VerifiedLibraries.MuslRust.vm_waitAtom := rfl
theorem mmapAtom_eq_muslRust : mmapAtom = VerifiedLibraries.MuslRust.mmapAtom := rfl
theorem mprotectAtom_eq_muslRust : mprotectAtom = VerifiedLibraries.MuslRust.mprotectAtom := rfl
theorem mremap_vm_waitAtom_eq_muslRust :
    mremap_vm_waitAtom = VerifiedLibraries.MuslRust.mremap_vm_waitAtom := rfl
theorem mremapAtom_eq_muslRust : mremapAtom = VerifiedLibraries.MuslRust.mremapAtom := rfl
theorem munmap_vm_waitAtom_eq_muslRust :
    munmap_vm_waitAtom = VerifiedLibraries.MuslRust.munmap_vm_waitAtom := rfl
theorem munmapAtom_eq_muslRust : munmapAtom = VerifiedLibraries.MuslRust.munmapAtom := rfl
theorem syscall_retAtom_eq_muslRust :
    syscall_retAtom = VerifiedLibraries.MuslRust.syscall_retAtom := rfl

theorem musl_errnoOwn_eq_muslRust :
    VerifiedLibraries.Musl.ErrnoOwn = VerifiedLibraries.MuslRust.ErrnoOwn := rfl

/-! ## 2. `FrcAllocDepsPlacement`, `FrcAllocDepsCtx`, & `MuslAllocDepsIface` Transport -/

/-- Pure symbol-resolution, weak-binding, and veneer-absence side conditions for the 10 `FrcCli`
    allocator-dependency `.lo` atoms consumed by `VerifiedLibraries.Mallocng`. Every field defaults
    to `by decide` so concrete linked ELF placements discharge `{}` in 1 line. -/
structure FrcAllocDepsPlacement (pl : LinkPlacement) : Prop where
  sym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by decide
  sym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by decide
  ndef_vw : pl.undefWeak "__vm_wait" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by decide
  sym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by decide
  sym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by decide
  sym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by decide
  ven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by decide
  ven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by decide
  ven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by decide
  ven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by decide
  ven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by decide
  ven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by decide
  ven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by decide

/-- Persistent loaded-code context for the `FrcCli` allocator-dependency leaf atoms. -/
def FrcAllocDepsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded lockAtom pl ∗
  CodeAtomLoaded unlockAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded vm_waitAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded mmapAtom pl ∗
  CodeAtomLoaded mprotectAtom pl ∗
  CodeAtomLoaded munmapAtom pl ∗
  CodeAtomLoaded mremapAtom pl

instance instSepPersistentFrcAllocDepsCtx (pl : LinkPlacement) :
    SepPersistent (FrcAllocDepsCtx pl) := by
  unfold FrcAllocDepsCtx
  infer_instance

theorem frcAllocDepsCtx_eq_muslRust (pl : LinkPlacement) :
    FrcAllocDepsCtx pl = VerifiedLibraries.MuslRust.MuslAllocDepsCtx pl := rfl

/-- Instantiate `MuslAllocVmaDepsIface onExit pl` directly from `FrcCli`'s allocator-dependency atoms. -/
def frcAllocDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcAllocDepsPlacement pl) :
    VerifiedLibraries.MuslRust.MuslAllocVmaDepsIface onExit pl :=
  VerifiedLibraries.MuslRust.muslAllocVmaDepsIface onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

@[simp] theorem frcAllocDepsIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcAllocDepsPlacement pl) :
    (frcAllocDepsIface onExit pl hpl).Ctx = FrcAllocDepsCtx pl := by
  unfold frcAllocDepsIface
  exact VerifiedLibraries.MuslRust.muslAllocVmaDepsIface_ctx onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

/-! ## 3. Transported `memset`, `memmove`, & `__syscall_ret` Leaf Contracts -/

/-- `FrcCli`'s `memsetAtom` (`stackNeed = 0`) satisfies `MuslRust.memsetUninitSpec`. -/
theorem frc_memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) VerifiedLibraries.MuslRust.memsetUninitSpec :=
  VerifiedLibraries.MuslRust.memset_uninit_sym_ok hsym

/-- `FrcCli`'s `memsetAtom` (`stackNeed = 0`) satisfies `MuslRust.memsetSpec oldBs`. -/
theorem frc_memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (VerifiedLibraries.MuslRust.memsetSpec oldBs) :=
  VerifiedLibraries.MuslRust.memset_sym_ok oldBs hsym

/-- `FrcCli`'s `memmoveAtom` satisfies `MuslRust.memmoveSpec` (disjoint buffers). -/
theorem frc_memmove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (VerifiedLibraries.MuslRust.memmoveSpec dq dstBs srcBs) :=
  VerifiedLibraries.MuslRust.memmove_sym_ok dq dstBs srcBs
    hsym hsym_memcpy hndef_memcpy hven_memcpy

/-- `FrcCli`'s `memmoveAtom` satisfies `MuslRust.memmoveInBufSpec` (overlapping in-buffer slices). -/
theorem frc_memmove_in_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (VerifiedLibraries.MuslRust.memmoveInBufSpec base bufBs dstOff srcOff) :=
  VerifiedLibraries.MuslRust.memmove_in_buf_sym_ok base bufBs dstOff srcOff
    hsym hsym_memcpy hndef_memcpy hven_memcpy

/-- `FrcCli`'s `memmoveAtom` satisfies `MuslRust.memmoveUninitNeSpec` (destination `ptsToUninit`). -/
theorem frc_memmove_uninit_ne_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (VerifiedLibraries.MuslRust.memmoveUninitNeSpec dq srcBs) :=
  VerifiedLibraries.MuslRust.memmove_uninit_ne_sym_ok dq srcBs
    hsym hsym_memcpy hndef_memcpy hven_memcpy

/-- `FrcCli`'s `syscall_retAtom` (`stackNeed = 32`) satisfies `MuslRust.syscallRetOkSpec`. -/
theorem frc_syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) VerifiedLibraries.MuslRust.syscallRetOkSpec :=
  VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hsym

end VerifiedLibraries.FrcCli

end
