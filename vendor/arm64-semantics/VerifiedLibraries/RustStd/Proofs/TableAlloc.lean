/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.TablePool
public import VerifiedLibraries.RustStd.Proofs.TableAllocBase

/-!
# Turnkey `HashbrownHeapPoolOps` & `HashbrownHeapPoolInit` (`VerifiedLibraries.RustStd.Proofs.TableAlloc`)

Bridges allocator-level `TablePool` (`VerifiedLibraries.Mallocng.Proofs.TablePool`) to
`HashbrownHeapPoolOps` (`TableAllocBase`) and provides the existential `HashbrownHeapPoolInit`
record + `mkHashbrownHeapPoolInit` constructor for `SwissTable` binary linking proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-- Assemble `HashbrownHeapPoolOps` over `(mkPoolMallocngIface ... γm γh)` from `TablePool.lean`. -/
def mkHashbrownHeapPoolOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γm γh : GName) :
    HashbrownHeapPoolOps onExit pl
      (mkPoolMallocngIface hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte γm γh) where
  InitHeap := PoolInitHeap γm γh pl
  InitHeapCore := PoolInitHeapCore γm γh pl
  Pool := TablePool γm γh pl
  PoolCore := TablePoolCore γm γh pl
  StdoutBorrow := TableStdoutBorrow γm
  initHeap_eq_errno_sep := PoolInitHeap_eq_errno_sep γm γh pl
  InitHeapCore_mono := PoolInitHeapCore_mono
  InitHeapCore_step12 := PoolInitHeapCore_step12 γm γh pl
  heapCore_of_initHeapCore := PoolInitHeapCore_to_modeHeapCore γm γh pl
  malloc_init_step_ok := fun k pa sa hk =>
    malloc_init_step_sym_ok hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte γm γh k pa sa hk
  realloc_init2_ok := fun ptr bs oldReq pa sa =>
    realloc_init2_sym_ok hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte γm γh ptr bs oldReq pa sa
  pool_eq_errno_sep := TablePool_eq_errno_sep γm γh pl
  PoolCore_mono := TablePoolCore_mono
  poolCore_of_initHeapCore := fun nb _ => poolCore_of_initHeapCore γm γh pl nb
  heapCore_of_poolCore := modeHeapCore_of_tablePoolCore γm γh pl
  borrow_stdout_heapCore := borrow_stdout_modeHeapCore γm γh pl
  return_stdout_heapCore := return_stdout_modeHeapCore γm γh pl
  malloc_table_ok :=
    malloc_table_sym_ok hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte γm γh
  free_table_ok :=
    free_table_sym_ok hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte γm γh

/-- Existential `MallocngIface` + `HashbrownHeapPoolOps` initializer over `MallocngGlobalsInit pl`,
    supplied by `VerifiedLibraries.Mallocng` (`TablePool.lean`). -/
structure HashbrownHeapPoolInit (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) where
  Idx : Type
  mkIface : Idx → MallocngIface onExit pl
  mkOps : ∀ idx : Idx, HashbrownHeapPoolOps onExit pl (mkIface idx)
  ctx_of_loaded :
    ∀ idx : Idx,
      (MallocngLoadedAtoms pl ∗
        MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs randPtr rand16 secureByte ∗
        muslDeps.Ctx) ⊢ (mkIface idx).Ctx
  init_heapCore0 :
    ∀ (brk0 : BitVec 64) (physInit slotsInit : Nat),
      MMAP_MIN_ADDR ≤ brk0.toNat →
      brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT →
      physInit ≤ Mallocng.Pure.MAX_HEAP_PHYS_INIT →
      slotsInit ≤ 16384 →
      (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlots slotsInit) ⊢
        |==> ∃ₛ idx : Idx, (mkOps idx).InitHeapCore 0 physInit slotsInit

/-- Turnkey constructor for `HashbrownHeapPoolInit` backed by `(γm, γh) : GName × GName`. -/
def mkHashbrownHeapPoolInit (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    HashbrownHeapPoolInit onExit hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte where
  Idx := GName × GName
  mkIface := fun idx =>
    mkPoolMallocngIface hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte idx.1 idx.2
  mkOps := fun idx =>
    mkHashbrownHeapPoolOps hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte idx.1 idx.2
  ctx_of_loaded := fun idx =>
    mkPoolMallocngIface_ctx_of_loaded hpl muslDeps auxvPtr auxPairs randPtr rand16 secureByte
      idx.1 idx.2
  init_heapCore0 := fun brk0 physInit slotsInit hmin hbrk hphys _ => by
    refine Entails.trans (mkPoolMallocngIface_init_heapCore0 pl brk0 physInit slotsInit hmin hbrk hphys) ?_
    refine bupd_mono (sepExists_elim fun γm => sepExists_elim fun γh => ?_)
    exact sepExists_intro
      (fun idx : GName × GName => PoolInitHeapCore idx.1 idx.2 pl 0 physInit slotsInit)
      (γm, γh)

end VerifiedLibraries.RustStd

end
