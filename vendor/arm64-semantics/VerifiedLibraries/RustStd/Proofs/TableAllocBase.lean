/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPool
public import VerifiedLibraries.RustStd.Proofs.Iface

/-!
# Multi-Resize `SwissTable` Allocator Pool Bundle (`TableAllocBase`)

Defines `IsSwissTableReq`, `mallocTablePoolSpec`, `freeTablePoolSpec`, `rustAllocTablePoolSpec`,
and the existential `HashbrownTableAlloc` bundle (plus `__rdl_alloc` / `__rdl_dealloc` table
contracts and turnkey builder `mkHashbrownTableAllocOfHeap`) in `VerifiedLibraries.RustStd`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. `SwissTable` Backing-Allocation Predicate & `malloc` / `free` Pool Specs -/

/-- Valid `SwissTable` backing-allocation byte size (`17 * 2^k + 8` for `2 ≤ k ≤ 30`, ranging from
    `76` B up to `18,253,611,016` B `< 20 GiB = MAX_MALLOC_REQ`). -/
abbrev IsSwissTableReq (req : Nat) : Prop := Pure.IsSwissTableReq req

theorem tableAllocCost_of_ge_mmap {req : Nat} (hge : Mallocng.Pure.MMAP_THRESHOLD ≤ req) :
    Pure.tableAllocCost req = Arm64.Process.pageAlignUp (req + 20) :=
  Pure.tableAllocCost_of_ge_mmap hge

theorem isSwissTableReq_bounds {req : Nat} (h : IsSwissTableReq req) :
    76 ≤ req ∧ req ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
  Pure.isSwissTableReq_bounds h

/-- Non-OOM `malloc(req)` contract over `HashbrownTableAlloc.Pool` for a `SwissTable` backing
    allocation (`IsSwissTableReq req`, `liveTables < 2`, `liveUsed + tableAllocCost req ≤ netBudget`). -/
def mallocTablePoolSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜IsSwissTableReq req ∧ liveTables < 2 ∧ liveUsed + Pure.tableAllocCost req ≤ netBudget⌝ ∗
    pool netBudget liveUsed liveTables sc
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTables + 1) sc

#derive_abi_frames mallocTablePoolSpec

/-- Non-OOM `free(ptr)` contract over `HashbrownTableAlloc.Pool` for a live `SwissTable` block
    `(ptr, req)`, refunding `Pure.tableAllocCost req` back from `liveUsed` and decrementing
    `liveTables` across arbitrarily many `with_capacity` / `resize` / `drop` cycles. -/
def freeTablePoolSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat := 0) :
    AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      IsSwissTableReq req ∧
      1 ≤ liveTables ∧
      Pure.tableAllocCost req ≤ liveUsed ∧
      liveUsed ≤ netBudget⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool netBudget liveUsed liveTables sc
  post := fun _rb _rb' =>
    pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc

#derive_abi_frames freeTablePoolSpec

/-- Non-OOM `__rdl_alloc(size, align)` / `__rust_alloc(size, align)` contract over
    `HashbrownTableAlloc.Pool` for a `SwissTable` backing allocation (`IsSwissTableReq req`,
    `align ≤ 16`, `liveTables < 2`, `liveUsed + tableAllocCost req ≤ netBudget`). -/
def rustAllocTablePoolSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜IsSwissTableReq req ∧
      align ≤ 16 ∧
      liveTables < 2 ∧
      liveUsed + Pure.tableAllocCost req ≤ netBudget⌝ ∗
    pool netBudget liveUsed liveTables sc
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTables + 1) sc

#derive_abi_frames rustAllocTablePoolSpec

/-! ## 2. Existential `HashbrownTableAlloc` Bundle & Derived Helpers -/

/-- Reusable `SwissTable` multi-resize / `with_capacity` allocator pool extension over an existing
    `m : MallocngIface onExit pl`:
    - `InitHeap k physAvail slotsAvail` (`k ∈ {0, 1, 2}`) tracks the startup phase (`liveUserAllocs ≤ k`)
      across `OnceLock<Stdin>` (`0 → 1`) and `Stdin::read_to_end` (`1 → 2`) so that upon entering
      `PoolCore`, total live user allocations across the entire process stays `≤ 5 < 7` (`Stdin` `≤ 2` +
      `Stdout` `≤ 1` + `SwissTable` `≤ 2`) and total dynamic VMAs stays bounded (`vaSlots` replenishment);
    - `Pool netBudget liveUsed liveTables stdoutCredit` (`ErrnoOwn ∗ PoolCore ...`) tracks the net
      physical table budget `netBudget`, currently live table bytes `liveUsed`, live backing-table
      count `liveTables` (`0`, `1`, or transiently `2` tables during `resize`), and a one-shot
      `stdoutCredit : Bool` reservation (`180,224` B + `32` `vaSlots`) for lazy `Stdout`
      `LineWriter` initialization inside the CLI loop;
    - `malloc_table_ok` and `free_table_ok` allocate and refund `Pure.tableAllocCost req` across
      unboundedly many `with_capacity` / `resize` / `drop` cycles without depleting `vaSlots` or
      slotted-pool `physMem`. -/
structure HashbrownTableAlloc (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (m : MallocngIface onExit pl) where
  StdinCtx : SepProp
  [stdinCtx_pers : SepPersistent StdinCtx]
  allocStackNeed : Nat
  reallocStackNeed : Nat
  allocStackNeed_le : allocStackNeed ≤ 8192
  reallocStackNeed_le : reallocStackNeed ≤ 8192
  InitHeap : Nat → Nat → Nat → SepProp
  InitHeapCore : Nat → Nat → Nat → SepProp
  Pool : Nat → Nat → Nat → Bool → SepProp
  PoolCore : Nat → Nat → Nat → Bool → SepProp
  StdoutBorrow : Nat → Nat → Nat → Nat → Nat → SepProp
  initHeap_eq_errno_sep : ∀ (k pa sa : Nat),
    InitHeap k pa sa = (MuslRust.ErrnoOwn ∗ InitHeapCore k pa sa)
  InitHeapCore_mono : ∀ {k pa pa' sa sa' : Nat},
    pa' ≤ pa → sa' ≤ sa → InitHeapCore k pa sa ⊢ InitHeapCore k pa' sa'
  heapCore_of_initHeapCore : ∀ (k pa sa : Nat),
    InitHeapCore k pa sa ⊢ m.HeapCore pa sa
  stdin_first_init_ok : ∀ (dqLse : Dfrac) (lseFlag : BitVec 8) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr stdinSym) StdinCtx
      (stdinFirstPoolInitSpec pl m InitHeap dqLse lseFlag physAvail slotsAvail allocStackNeed)
  stdin_read_init_ok :
    ∀ (selfPtr vecPtr oldPtr : BitVec 64) (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
      (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr stdinReadToEndSym) StdinCtx
        (stdinReadPoolInitSpec pl m InitHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
          origStdin physAvail slotsAvail allocStackNeed reallocStackNeed)
  pool_eq_errno_sep : ∀ (nb lu lt : Nat) (sc : Bool),
    Pool nb lu lt sc = (MuslRust.ErrnoOwn ∗ PoolCore nb lu lt sc)
  PoolCore_mono : ∀ {nb nb' lu lt : Nat} {sc : Bool},
    nb' ≤ nb → PoolCore nb lu lt sc ⊢ PoolCore nb' lu lt sc
  poolCore_of_initHeapCore : ∀ (netBudget : Nat),
    netBudget ≤ 80 * (2 ^ 30) →
    InitHeapCore 2 (Pure.HASHBROWN_POOL_OVERHEAD + netBudget) 2048 ⊢ |==> PoolCore netBudget 0 0 true
  heapCore_of_poolCore : ∀ (netBudget : Nat) (sc : Bool),
    PoolCore netBudget 0 0 sc ⊢ |==> m.HeapCore netBudget 64
  borrow_stdout_heapCore : ∀ (nb lu lt : Nat),
    PoolCore nb lu lt true ⊢ |==> ∃ₛ pa sa,
      ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
      m.HeapCore pa sa ∗
      StdoutBorrow nb lu lt pa sa
  return_stdout_heapCore : ∀ (nb lu lt pa sa : Nat),
    m.HeapCore (pa - Mallocng.Pure.mallocPhysCost 1024) (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
      StdoutBorrow nb lu lt pa sa ⊢ |==> PoolCore nb lu lt false
  malloc_table_ok : ∀ (netBudget liveUsed liveTables : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "malloc") m.Ctx
      (mallocTablePoolSpec Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed)
  free_table_ok : ∀ (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "free") m.Ctx
      (freeTablePoolSpec Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed)

attribute [instance] HashbrownTableAlloc.stdinCtx_pers

namespace HashbrownTableAlloc

theorem Pool_mono {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ta : HashbrownTableAlloc onExit pl m)
    {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb) :
    ta.Pool nb lu lt sc ⊢ ta.Pool nb' lu lt sc := by
  rw [ta.pool_eq_errno_sep, ta.pool_eq_errno_sep]
  exact sepConj_mono_right MuslRust.ErrnoOwn (ta.PoolCore_mono hle)

theorem borrow_stdout_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ta : HashbrownTableAlloc onExit pl m)
    (nb lu lt : Nat) :
    ta.Pool nb lu lt true ⊢ |==> ∃ₛ pa sa,
      ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
      m.Heap pa sa ∗
      ta.StdoutBorrow nb lu lt pa sa := by
  rw [ta.pool_eq_errno_sep]
  refine Entails.trans
    (Entails.trans (sepConj_mono_right MuslRust.ErrnoOwn (ta.borrow_stdout_heapCore nb lu lt))
      (bupd_frame_l MuslRust.ErrnoOwn _)) ?_
  apply bupd_mono
  rw [sepExists_sepConj_right]
  apply sepExists_mono; intro pa
  rw [sepExists_sepConj_right]
  apply sepExists_mono; intro sa
  rw [m.heap_eq_errno_sep]
  sep_cancel

theorem return_stdout_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ta : HashbrownTableAlloc onExit pl m)
    (nb lu lt pa sa : Nat) :
    m.Heap (pa - Mallocng.Pure.mallocPhysCost 1024) (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
      ta.StdoutBorrow nb lu lt pa sa ⊢ |==> ta.Pool nb lu lt false := by
  rw [m.heap_eq_errno_sep, ta.pool_eq_errno_sep, sepConj_assoc]
  exact Entails.trans
    (sepConj_mono_right MuslRust.ErrnoOwn (ta.return_stdout_heapCore nb lu lt pa sa))
    (bupd_frame_l MuslRust.ErrnoOwn _)

end HashbrownTableAlloc

/-! ## 3. `__rdl_alloc` / `__rdl_dealloc` Pool Shims & Turnkey `HashbrownTableAlloc` Builder -/

attribute [local simp]
  mallocTablePoolSpec_frameX16 mallocTablePoolSpec_frameX30
  freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
  rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30

/-- `__rdl_alloc(size, align)` (`align ≤ 16`, `IsSwissTableReq size`) takes the direct `malloc`
    fast path (`76 ≤ size`) and satisfies `rustAllocTablePoolSpec` via `ta.malloc_table_ok`. -/
theorem rdl_alloc_table_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
      (rdlAllocCtx pl m)
      (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed) := by
  have hm_ctx : rdlAllocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hcode : rdlAllocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    sepConj_elim_left _ _
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rustAllocTablePoolSpec]
  have hpure_front :
      (rdlAllocCtx pl m ∗
        regsOwn rb ∗
        StackBelow rb.sp m.mallocStackNeed ∗
        (⌜IsSwissTableReq rb.x0.toNat ∧
          rb.x1.toNat ≤ 16 ∧
          liveTables < 2 ∧
          liveUsed + Pure.tableAllocCost rb.x0.toNat ≤ netBudget⌝ ∗
        ta.Pool netBudget liveUsed liveTables sc)) =
      (⌜IsSwissTableReq rb.x0.toNat ∧
          rb.x1.toNat ≤ 16 ∧
          liveTables < 2 ∧
          liveUsed + Pure.tableAllocCost rb.x0.toNat ≤ netBudget⌝ ∗
        (rdlAllocCtx pl m ∗
          regsOwn rb ∗
          StackBelow rb.sp m.mallocStackNeed ∗
          ta.Pool netBudget liveUsed liveTables sc)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hreq, halign16, hlt2, hbudget⟩ => ?_
  have ⟨hreq76, _hreqMax⟩ := isSwissTableReq_bounds hreq
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hmalloc := AbiCallOk.mono_ctx hm_ctx (ta.malloc_table_ok netBudget liveUsed liveTables sc)
      sym_call hmalloc

theorem rdl_alloc_table_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc")
      (rdlAllocCtx pl m)
      (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed) := by
  rw [hsym]
  exact rdl_alloc_table_atom_ok m ta netBudget liveUsed liveTables sc hven

/-- `__rdl_dealloc(ptr, size, align)` (`b free`) satisfies `freeTablePoolSpec` via `ta.free_table_ok`. -/
theorem rdl_dealloc_table_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
      (rdlDeallocCtx pl m)
      (freeTablePoolSpec ta.Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed) := by
  have hcode : rdlDeallocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
    sepConj_elim_left _ _
  have hm_ctx : rdlDeallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hfree := AbiCallOk.mono_ctx hm_ctx (ta.free_table_ok ptr req netBudget liveUsed liveTables sc)
  have hrel :
      relocSiteAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.relocs 0 =
        some { offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 } := by
    decide
  have htgt :
      pl.callTarget rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0 (.sym "free" false) =
        pl.symAddr "free" := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  rw [← htgt] at hfree
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc :
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id =
        pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  rw [hpc]
  exact step_atom_tail_jump26 hcode hrel (hndef := rfl) (hsp := hsp) (hcap := Nat.le_refl _)
    (hok := hfree)

theorem rdl_dealloc_table_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
      (rdlDeallocCtx pl m)
      (freeTablePoolSpec ta.Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed) := by
  rw [hsym]
  exact rdl_dealloc_table_atom_ok m ta ptr req netBudget liveUsed liveTables sc hven

/-- Allocator-level staged-heap and table-pool operations supplied by `Mallocng` (`TablePool.lean`)
    over `m : MallocngIface onExit pl`, kept completely free of `RustStd` code/data obligations so
    `mkHashbrownTableAllocOfHeap` can assemble `HashbrownTableAlloc onExit pl m` cleanly. -/
structure HashbrownHeapPoolOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (m : MallocngIface onExit pl) where
  InitHeap : Nat → Nat → Nat → SepProp
  InitHeapCore : Nat → Nat → Nat → SepProp
  Pool : Nat → Nat → Nat → Bool → SepProp
  PoolCore : Nat → Nat → Nat → Bool → SepProp
  StdoutBorrow : Nat → Nat → Nat → Nat → Nat → SepProp
  initHeap_eq_errno_sep : ∀ (k pa sa : Nat),
    InitHeap k pa sa = (MuslRust.ErrnoOwn ∗ InitHeapCore k pa sa)
  InitHeapCore_mono : ∀ {k pa pa' sa sa' : Nat},
    pa' ≤ pa → sa' ≤ sa → InitHeapCore k pa sa ⊢ InitHeapCore k pa' sa'
  InitHeapCore_step12 : ∀ (pa sa : Nat),
    InitHeapCore 1 pa sa ⊢ InitHeapCore 2 pa sa
  heapCore_of_initHeapCore : ∀ (k pa sa : Nat),
    InitHeapCore k pa sa ⊢ m.HeapCore pa sa
  malloc_init_step_ok : ∀ (k pa sa : Nat), k < 2 →
    AbiCallOk onExit (pl.symAddr "malloc") m.Ctx
      (mallocInitStepSpec InitHeap m.Block k pa sa m.mallocStackNeed)
  realloc_init2_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
    AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocGrowSpec (InitHeap 2) m.Block ptr bs oldReq pa sa m.reallocStackNeed)
  pool_eq_errno_sep : ∀ (nb lu lt : Nat) (sc : Bool),
    Pool nb lu lt sc = (MuslRust.ErrnoOwn ∗ PoolCore nb lu lt sc)
  PoolCore_mono : ∀ {nb nb' lu lt : Nat} {sc : Bool},
    nb' ≤ nb → PoolCore nb lu lt sc ⊢ PoolCore nb' lu lt sc
  poolCore_of_initHeapCore : ∀ (netBudget : Nat),
    netBudget ≤ 80 * (2 ^ 30) →
    InitHeapCore 2 (Pure.HASHBROWN_POOL_OVERHEAD + netBudget) 2048 ⊢ |==> PoolCore netBudget 0 0 true
  heapCore_of_poolCore : ∀ (netBudget : Nat) (sc : Bool),
    PoolCore netBudget 0 0 sc ⊢ |==> m.HeapCore netBudget 64
  borrow_stdout_heapCore : ∀ (nb lu lt : Nat),
    PoolCore nb lu lt true ⊢ |==> ∃ₛ pa sa,
      ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
      m.HeapCore pa sa ∗
      StdoutBorrow nb lu lt pa sa
  return_stdout_heapCore : ∀ (nb lu lt pa sa : Nat),
    m.HeapCore (pa - Mallocng.Pure.mallocPhysCost 1024) (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
      StdoutBorrow nb lu lt pa sa ⊢ |==> PoolCore nb lu lt false
  malloc_table_ok : ∀ (netBudget liveUsed liveTables : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "malloc") m.Ctx
      (mallocTablePoolSpec Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed)
  free_table_ok : ∀ (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "free") m.Ctx
      (freeTablePoolSpec Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed)

/-- Turnkey constructor assembling `HashbrownTableAlloc onExit pl m` from allocator-level
    `HashbrownHeapPoolOps`, `RustStdPlacement`, `RustStdAllocShimFwd`, and `RustStdIoMuslDeps`. -/
def mkHashbrownTableAllocOfHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (m : MallocngIface onExit pl)
    (ops : HashbrownHeapPoolOps onExit pl m)
    (hpl : RustStdPlacement pl)
    (hfwd : RustStdAllocShimFwd onExit pl extraCtx)
    (hmusl : RustStdIoMuslDeps onExit pl extraCtx) :
    HashbrownTableAlloc onExit pl m :=
  have hcode_rs : RustStdCtx pl m extraCtx ⊢ RustStdCodeCtx pl := by
    dsimp only [RustStdCtx]; sep_cancel
  have hm_ctx : RustStdCtx pl m extraCtx ⊢ m.Ctx := by
    dsimp only [RustStdCtx]; sep_cancel
  have hextra : RustStdCtx pl m extraCtx ⊢ extraCtx := by
    dsimp only [RustStdCtx]; sep_cancel
  have hmono12 : ∀ pa sa : Nat, ops.InitHeap 1 pa sa ⊢ ops.InitHeap 2 pa sa := fun pa sa => by
    rw [ops.initHeap_eq_errno_sep, ops.initHeap_eq_errno_sep]
    exact sepConj_mono_right MuslRust.ErrnoOwn (ops.InitHeapCore_step12 pa sa)
  have hmono2 : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa →
      ops.InitHeap 2 pa sa ⊢ ops.InitHeap 2 pa' sa' := fun hpa hsa => by
    rw [ops.initHeap_eq_errno_sep, ops.initHeap_eq_errno_sep]
    exact sepConj_mono_right MuslRust.ErrnoOwn (ops.InitHeapCore_mono hpa hsa)
  { StdinCtx := RustStdCtx pl m extraCtx
    allocStackNeed := m.mallocStackNeed
    reallocStackNeed := Nat.max 64 m.reallocStackNeed
    allocStackNeed_le := m.mallocStackNeed_le
    reallocStackNeed_le := Nat.max_le.mpr ⟨by decide, m.reallocStackNeed_le⟩
    InitHeap := ops.InitHeap
    InitHeapCore := ops.InitHeapCore
    Pool := ops.Pool
    PoolCore := ops.PoolCore
    StdoutBorrow := ops.StdoutBorrow
    initHeap_eq_errno_sep := ops.initHeap_eq_errno_sep
    InitHeapCore_mono := ops.InitHeapCore_mono
    heapCore_of_initHeapCore := ops.heapCore_of_initHeapCore
    stdin_first_init_ok := fun dqLse lseFlag physAvail slotsAvail =>
      stdin_first_pool_init_sym_ok m ops.InitHeap dqLse lseFlag
        physAvail slotsAvail m.mallocStackNeed hpl hcode_rs hextra hfwd
        (fun pa sa => AbiCallOk.mono_ctx hm_ctx (ops.malloc_init_step_ok 0 pa sa (by decide)))
    stdin_read_init_ok := fun selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
        origStdin physAvail slotsAvail =>
      stdin_read_pool_init_sym_ok m ops.InitHeap selfPtr vecPtr oldPtr
        dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail m.mallocStackNeed m.reallocStackNeed
        hpl hcode_rs hextra hfwd hmusl hmono12 hmono2
        (fun pa sa => AbiCallOk.mono_ctx hm_ctx (ops.malloc_init_step_ok 1 pa sa (by decide)))
        (fun ptr bs oldReq pa sa =>
          AbiCallOk.mono_ctx hm_ctx (ops.realloc_init2_ok ptr bs oldReq pa sa))
    pool_eq_errno_sep := ops.pool_eq_errno_sep
    PoolCore_mono := ops.PoolCore_mono
    poolCore_of_initHeapCore := ops.poolCore_of_initHeapCore
    heapCore_of_poolCore := ops.heapCore_of_poolCore
    borrow_stdout_heapCore := ops.borrow_stdout_heapCore
    return_stdout_heapCore := ops.return_stdout_heapCore
    malloc_table_ok := ops.malloc_table_ok
    free_table_ok := ops.free_table_ok }

end VerifiedLibraries.RustStd

end
