/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.Leaves.Lock
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect
import VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mremap
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmaSyscalls

/-!
# `AllocDeps` (`MuslAllocDepsIface` Instantiation for `VerifiedLibraries.Mallocng`)

Packages the verified `MuslRust` leaf contracts (`__errno_location`, `__lock`, `__unlock`,
`memcpy`, `__vm_wait`, `__syscall_ret`, `mmap`, `mprotect`, `munmap`, `mremap`) into a
layout-generic `MuslAllocDepsIface onExit pl` bundle over `MuslAllocDepsCtx pl`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code-loading context for all `MuslRust` leaf atoms required by
    `MuslAllocDepsIface`. -/
@[expose] def MuslAllocDepsCtx (pl : LinkPlacement) : SepProp :=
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

instance instSepPersistentMuslAllocDepsCtx (pl : LinkPlacement) :
    SepPersistent (MuslAllocDepsCtx pl) := by
  unfold MuslAllocDepsCtx
  infer_instance

/-- Instantiate `MuslAllocDepsIface onExit pl` from the verified `MuslRust` leaf contracts.
    All symbol-resolution and veneer-absence hypotheses carry `:= by rfl` defaults so concrete
    `LinkPlacement` tables discharge them automatically. -/
def muslAllocDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias :
      pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocDepsIface onExit pl where
  Ctx := MuslAllocDepsCtx pl
  errno_location_ok tp :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (errno_location_sym_ok tp hsym_errno)
  lock_ok dqLibc :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (lock_sym_ok dqLibc hsym_lock)
  unlock_ok dqLock :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (unlock_sym_ok dqLock hsym_unlock)
  memcpy_uninit_ok dq srcBs :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
  memcpy_ok dq dstBs srcBs :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)
  mmap_anon_rw_ok :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_anon_rw_sym_ok hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_ok :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_anon_rw_zero_sym_ok hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_protNone_ok :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_anon_protNone_sym_ok hsym_mmap hsym_ret hven_mmap_ret)
  mmap_fixed_protNone_ok P refund :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_fixed_protNone_sym_ok P refund hsym_mmap hsym_vw hndef_vw hsym_ret
        hven_mmap_vw hven_mmap_ret)
  mprotect_uninit_to_protNone_ok dqLibc :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mprotect_uninit_to_protNone_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  mprotect_protNone_to_uninit_ok dqLibc :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mprotect_protNone_to_uninit_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  munmap_ok P refund :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (munmap_sym_ok P refund hsym_munmap hsym_vw hndef_vw hsym_ret
        hven_munmap_vw hven_munmap_ret)
  mremap_maymove_ok bs :=
    AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
      (mremap_maymove_sym_ok bs hsym_mremap hsym_ret hsym_errno_alias
        hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocDepsIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    (muslAllocDepsIface onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
      hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
      hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret
      hven_syscall_ret_errno).Ctx = MuslAllocDepsCtx pl := by
  unfold muslAllocDepsIface
  rfl

/-- Instantiate `MuslAllocVmaDepsIface onExit pl` (with redeemable-`vmaToken` `mmap`, `munmap`,
    and `mremap` contracts) from the verified `MuslRust` leaf contracts. -/
def muslAllocVmaDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias :
      pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocVmaDepsIface onExit pl where
  toMuslAllocDepsIface :=
    muslAllocDepsIface onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
      hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
      hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret
      hven_syscall_ret_errno
  mmap_anon_rw_vma_ok :=
    AbiCallOk.mono_ctx (by rw [muslAllocDepsIface_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_anon_rw_vma_sym_ok hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_vma_ok :=
    AbiCallOk.mono_ctx (by rw [muslAllocDepsIface_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
      (mmap_anon_rw_zero_vma_sym_ok hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_ok P_mem refund :=
    AbiCallOk.mono_ctx (by rw [muslAllocDepsIface_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
      (munmap_vma_sym_ok P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret
        hven_munmap_vw hven_munmap_ret)
  mremap_maymove_vma_ok bs :=
    AbiCallOk.mono_ctx (by rw [muslAllocDepsIface_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
      (mremap_maymove_vma_sym_ok bs hsym_mremap hsym_ret hsym_errno_alias
        hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocVmaDepsIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    (muslAllocVmaDepsIface onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
      hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
      hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret
      hven_syscall_ret_errno).Ctx = MuslAllocDepsCtx pl := by
  unfold muslAllocVmaDepsIface muslAllocDepsIface
  rfl

end VerifiedLibraries.MuslRust

end
