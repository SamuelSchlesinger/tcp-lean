# `VerifiedLibraries.Mallocng` Proof Map

Reusable separation-logic proofs for static `aarch64-unknown-linux-musl` `musl` `mallocng` (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `posix_memalign`, `free`) under `VerifiedLibraries/Mallocng/Proofs/`.

## Pure Models (`Proofs/Pure/`)

- `Constants.lean`, `SizeClass.lean`, `Enframe.lean`, `Model.lean`, `OpenPoolPure.lean`: core `mallocng` state machine, size classes, group descriptors, and open-pool stepping.
- `TablePool.lean`, `TablePoolInv.lean`: `.gib64` table-pool budget model.
- `SlabPool.lean`, `SlabPoolBudget.lean`, `SlabPoolIds.lean`, `SlabPoolStep.lean`, `SlabPoolSlab.lean`, `SlabPoolPaid.lean`, `SlabPoolInv.lean`, `SlabPoolTransitions.lean`, `SlabPoolLiveInv.lean`, `SlabPoolLiveTransitions.lean`: generic `SlabPoolBounds`-parametric `.gib2` slab-pool pure budget, conservation, and live-allocation state invariants (`SlabPoolStateInv`, `LiveSlabPoolStateInv`, `DEFAULT_SLAB_BOUNDS`).

## Separation-Logic Contracts (`Proofs/`)

- `Deps.lean`, `Inv.lean`, `Iface.lean`, `HeapP.lean`: core `MallocngHeapCorePAt`, `MallocngHeapPAt`, and existential `MallocngIface`.
- `AllocMeta*.lean`, `AllocSlot*.lean`, `Malloc*.lean`, `NontrivialFree*.lean`, `Free*.lean`, `Realloc*.lean`, `Allzerop.lean`, `Calloc*.lean`, `AlignedAlloc*.lean`: per-function `AbiCallOk` proofs registered via `@[fn_spec]`. Trimmed single-slot root-`mmap` groups (`isTrimmedSingleMmapGroup`: `sc < 48 ∧ lastIdx = 0 ∧ 0 < mapPages ∧ mapPages * 4096 - 16 < sizeClassStride sc`) preserve zero pages through `AllocSlotNewMmapPrep`/`AllocSlotFast`/`MallocImplEnframe`/`MallocImplSlottedCore`, closing `Calloc` + `CallocMmap` into full-range zeroed `calloc` contracts (`calloc_slotted_*`, `calloc_full_pq_sym_ok_at`, `calloc_pq_fullrange_sym_ok_at`, `calloc_full_ok_at`, `calloc_full_sym_ok`, `MallocngCallocIface.calloc_full_ok`, `calloc_slabPool_zeroed_sym_ok`, `calloc_liveSlabPool_zeroed_sym_ok`).
- `TablePoolBase.lean`, `TablePoolStep.lean`, `TablePool.lean`: `.gib64` table-pool adapter.
- `SlabPoolBase.lean`, `SlabPoolAlloc.lean`, `SlabPoolRealloc.lean`, `SlabPoolLive.lean`, `SlabPoolIface.lean`: canonical `.gib2` `SlabPool`, `CompactSlabPool`, zero-`γTemp` `LiveSlabPool`, and two-phase `MallocngIface` wrapper (`PrePhaseBudgetInv`, `SlabPoolWrapHeap`, `mkSlabPoolMallocngIface`) handing off cleanly to `Gib2IfacePred` (`SlabGib2IfacePred`).

## Conventions

- All files start with `module`, `set_option autoImplicit false`, and plain `public section` (attaching `@[expose]` only on non-`private` `def`s whose bodies callers unfold).
- Pure modules under `Proofs/Pure/` import only `ProofLib.Pure` and sibling `Pure.*` modules.
- Subsystem proofs are parameterized over abstract `pl : LinkPlacement` (`MallocngPlacement pl`) and `cfg : Pure.SlabPoolBounds`.
