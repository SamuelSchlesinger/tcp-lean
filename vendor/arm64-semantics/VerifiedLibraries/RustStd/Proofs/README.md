# `VerifiedLibraries.RustStd` Proof Map

Reusable separation-logic proofs for static `aarch64-unknown-linux-musl` Rust `libcore` / `liballoc` / `libstd` / `compiler_builtins` sysroot functions, higher-order `elemRep` generic containers, ramified-frame mutable borrows, immediate-parametric `RawVec` / `drop_glue` templates, and higher-order iterator proof reuse under `VerifiedLibraries/RustStd/Proofs/`.

## Pure Models (`Proofs/Pure/`)

- `Decimal.lean`, `StdinPure.lean`, `StdoutPure.lean`, `Memrchr.lean`, `MemchrPure.lean`: decimal formatting, buffered stdio, and SWAR forward/reverse byte search models.
- `Utf8Pure.lean`, `DriftPure.lean`: UTF-8 validation (with `ByteArray.validateUTF8` equivalence) and `drift::sqrt_approx` pure model.
- `RawVecPure.lean`, `RawVecHelpersPure.lean`: `RawVec` capacity growth, alignment, and bitvector overflow algebra.
- `HashbrownPool.lean`, `SwissTableControl.lean`, `SwissTableControlOps.lean`, `SwissTableModel.lean`: hash-independent SwissTable control-group algebra, NEON bitmask evaluators, layout-parametric table sizing, and triangular-probe completeness.
- `IterPure.lean`: `ControlFlow B C`, `listTryFold` / `listTryRFold`, zero-cost adapter-fusion laws (`map`, `filter`, `filterMap`, `flatMap`, `zipIdx`/`enumerate`, `zip`, `reverse`, `take`, `drop`, `chain`, `chunks`, `windows`), and consumer specializations (`fold`/`for_each`, `find?`, `any`, `all`, `position`, `count`, `collect`, `tryCollect` for `Option`/`Except`).

## Generic Containers, Mutable Focus, & Higher-Order Iterators

### 1. Ramified-Frame Focus (`Proofs/Focus.lean`)
- `ContainerFocus` (`elemRep p x ∗ (∀ₛ x', elemRep p x' -∗ containerRep (update x'))`), `ContainerFocusBupd`, and disjoint two-hole `ContainerFocus2`.
- Core combinators: `.intro`, `.close`, `.close_self`, `.close_read`, `.compose` (transitive nesting, e.g. `map.get_mut(k).get_mut(i)`), `.reaches_update`, `.reaches_update_exists`, `.reaches_read`, `ContainerFocus2.swap`.
- Bridges from `ProofLib/Sep/Array.lean`: `ptsToArray_to_containerFocus`, `ptsToArrayBelow_to_containerFocus`, `ptsToArray_to_containerFocus2`.

### 2. Higher-Order `elemRep` Containers & Callbacks (`Proofs/Containers/ElemRep.lean`)
- `RustElemsAt elemSize elemRep ptr xs`: higher-order contiguous element array generalizing `PtsToArray` and `RustElemArrayOwn` to arbitrary `elemRep : BitVec 64 → T → SepProp`, with `rustElemsAt_lookup_acc` (`ContainerFocus`), `rustElemsAt_lookup2_acc` (`ContainerFocus2`), flat-byte bridges (`RustElemsAt_flatBytes_eq_ptsToArray`, `RustElemsAt_flatBytes_eq_ptsTo`), and ZST (`elemSize = 0`) support.
- `RustHOVecBufOwn`, `RustHORawVecAt`, `RustHOVecAtPtr`, `RustHOVecAt`, `RustHOVecAtLayout` (reusing `RustVecFieldOffsets`), and `RustZstVecAt`.
- `RustBoxAt`, `RustBoxZstAt`, `RustArcInnerAt`, `RustArcUniqueAt` (with `ContainerFocus` accessors).
- Callback contracts: `DropAtomContract`, `HashAtomContract`, `EqAtomContract`, `OrdAtomContract`.

### 3. Higher-Order `SwissTableAt` (`Proofs/Collections/SwissTableAt.lean`)
- `SwissBucketAt`, `kvEntryRep`, `SwissBucketsBelowAt` (downward buckets below `ctrl`), and `SwissTableAt` over `SwissTableState K V` (`Inv hash`).
- `swissTableAt_val_lookup_acc` (Iris `big_sepM_lookup_acc` for `HashMap::get_mut` / `OccupiedEntry`, keeping keys, control bytes, mirror invariant, and `Inv` inside the wand).
- `swissTableAt_focus_vacant_slot` / `swissTableAt_insert_vacant` (`VacantEntry`), `swissTableAt_focus_occupied_slot` / `swissTableAt_remove_occupied` (`OccupiedEntry::remove`), and `swissTableAt_reclaim_uninit`.

### 4. Higher-Order Iterators (`Proofs/Iter/`)
- `Iter/Cursor.lean`:
  - Shared/read-only cursors: `SliceIterAt` (forward `split_head`, double-ended `split_last`, exact-size `exact_len`), `SliceIterLenAt` (`(ptr, len)` countdown), `SliceIterZstAt` (ZST pointer-counter cursor).
  - Owning cursor: `VecIntoIterAt` (`of_vecBufOwn`, `split_head`, `split_last`, `reclaim_empty`, `reclaim_all_bupd`).
  - Concrete zero-wand mutable zippers: `SliceIterMutAt` (`prefix ∗ rem`) and `SliceIterMutDEAt` (`leftDone ∗ rem ∗ rightDone`).
  - Chunked cursor: `ChunksIterAt` (`split_chunk`).
- `Iter/LoopRules.lean`:
  - Universal `reaches_iter_try_fold`, `reaches_iter_try_fold_at`, `reaches_iter_try_fold_abi` (threading `AbiLoopPreserved`), and reverse `reaches_iter_try_rfold`.
  - Consumer corollaries: `reaches_iter_fold`, `reaches_iter_for_each`, `reaches_iter_find`, `reaches_iter_any`, `reaches_iter_all`, `reaches_iter_position`, plus adapter-fusion bridges (`_map`, `_filter`, `_filterMap`).
  - Container-coupled corollaries: `reaches_iter_map_mut` (zero-wand `SliceIterMutAt`), `reaches_iter_collect_vec`, `reaches_iter_try_collect_vec`, `reaches_iter_drop_elems`, and `reaches_iter_drop_elems_of_contract`.
- `Iter/Outlined.lean`:
  - AAPCS64 return encodings (`iterRetOptionNonNull64`, `iterRetOptionSlice`, `iterRetOptionU64/U32/U8`, `iterRetResultU64/U32/U8`).
  - Outlined `Iterator::next` / `DoubleEndedIterator::next_back` / `x8` `sret` `AbiSpec` combinators (`iterNextAbiSpec`, `iterNextBackAbiSpec`, `iterNextSretAbiSpec`), contract bundles (`OutlinedIterContract`, `OutlinedDoubleEndedIterContract`, `OutlinedIterSretContract`), and `reaches_outlined_iter_try_fold` / `_try_rfold` / `_sret_try_fold`.

### 5. Immediate-Parametric `RawVec` & `drop_glue<Vec<T>>` Templates (`Proofs/Alloc/`)
- `Alloc/RawVecTemplates.lean`:
  - Generalized `.call26`/`.jump26` lifting (`codeAtomLoaded_branch26_map_eq`).
  - Kernel-checked parametric encoders/decoders/steppers (`movzWWord`, `cmpXImm12Word`, `lslXImmWord`).
  - `RawVecGrowOneParams`, crate-local `104 B` `crateGrowOneTemplateBytes` + `crate_grow_one_template_atom_ok`, and `libstd` `104 B` `stdGrowOneTemplateBytes` + `std_grow_one_template_atom_ok` (proved once for all valid `(elemSize, elemAlign, minCap)`).
- `Alloc/VecDropTemplates.lean`:
  - Pool-polymorphic `rustDeallocPoolSpec` / `RawVecDeallocOps`.
  - Non-`Drop` `24 B` `drop_glue<Vec<u8>>` (`vec_drop_u8_atom_ok`) and parametric `28 B` power-of-two `drop_glue<Vec<T>>` (`VecDropPow2Params`, `vec_drop_pow2_template_atom_ok`), plus `DropAtomContract` adapters (`vec_drop_u8_to_dropContract`, `vec_drop_pow2_to_dropContract`) for nested `Vec<Vec<T>>` drops.
  - Higher-order `RustHORawVecAt` growth lifters: `crate_grow_one_template_ho_{flat,fresh}_atom_ok` and `std_grow_one_template_ho_{flat,fresh}_atom_ok`.

## Adoption Quickstart

1. **Sequential inlined loops (`for x in slice`, `map`/`filter`/`find`/`any`/`all`/`fold`)**:
   Use `SliceIterAt` or `SliceIterLenAt` with `reaches_iter_try_fold` (or its specialized corollary `reaches_iter_fold` / `reaches_iter_find` / `reaches_iter_any` / `reaches_iter_all`), and discharge fused source adapters via `Pure.listTryFold_map` / `listTryFold_filter` / `listTryFold_zipIdx`.
2. **Sequential mutable loops (`for x in slice.iter_mut()`)**:
   Use `SliceIterMutAt` (or `SliceIterMutDEAt` for `.rev()`) with `reaches_iter_map_mut` — zero magic-wand intro/elim per step.
3. **Random-access or keyed mutable borrows (`slice::get_mut`, `HashMap::get_mut`, nested `map.get_mut(k).get_mut(i)`)**:
   Use `rustElemsAt_lookup_acc` / `swissTableAt_val_lookup_acc` to obtain a `ContainerFocus`, compose nested borrows with `ContainerFocus.compose`, mutate via `ContainerFocus.reaches_update`, and close with `ContainerFocus.close`.
4. **Monomorphized `RawVec<T>::grow_one` and non-`Drop` `drop_glue<Vec<T>>`**:
   Check your carved atom bytes against `crateGrowOneTemplateBytes p` / `stdGrowOneTemplateBytes p` or `vecDropU8TemplateBytes` / `vecDropPow2TemplateBytes p` with `by decide`, and apply `crate_grow_one_template_atom_ok` / `std_grow_one_template_atom_ok` / `vec_drop_u8_atom_ok` / `vec_drop_pow2_template_atom_ok` directly.
5. **Nested `Drop` containers (`Vec<Vec<T>>`, `Vec<String>`, `IntoIter<T>`)**:
   Wrap the element drop atom in `DropAtomContract` (e.g. `vec_drop_u8_to_dropContract`), run `reaches_iter_drop_elems_of_contract` over `RustElemsAt`, and free the outer buffer with `RawVecDeallocOps`.

## Other Machine-Code Proofs (`Proofs/`)

- `Builtins/`: AArch64 outline atomics (`cas4_acq`, `cas8_acq`, `cas8_relax`, `swp4_rel`) and CPU feature constructors.
- `Fmt/`: `core::fmt::{write, pad_integral, Formatter::write_str, Formatter::pad, <str as Display>::fmt}`, `<u64/usize/u32 as Display>::fmt`, `memrchr`, and `memchr_aligned`.
- `Str/`: `core::str::converts::from_utf8` and `<str>::from_utf8` (`FromUtf8Base.lean`, `FromUtf8NonAscii.lean`, `FromUtf8.lean`).
- `Sort/`: `core::slice::sort::stable::drift::sqrt_approx` (`SqrtApprox.lean`).
- `Random/`: `std::sys::random::linux::{getrandom, hashmap_random_keys}` static-musl `SYS_getrandom` fast path (`Getrandom.lean`).
- `Alloc/`: `__rdl_*` shims, `RawVecInner::{finish_grow, do_reserve_and_handle}`, layout-parametric `RustVecBufOwn`/`RustRawVecAt`/`RustVecAt` (`RawVecOwn.lean`), pool-polymorphic `RawVecPoolOps` adapters (`DoReservePool.lean`), canonical `RawVec<u8>::grow_one` (`RawVecGrowOne.lean`), and parametric `RawVecTemplates.lean` / `VecDropTemplates.lean`.
- `Collections/`: reusable 8-lane NEON steppers (`CMLT .8B #0`, `CMGE .8B #0`, `UMAXV Bd, Vn.8B`) in `SwissTableSimd.lean` and higher-order `SwissTableAt.lean`.
- `Io/`: `Error`, `Stdin::read_to_end`, `StdinLock::{lock, fill_buf, consume}` (`StdinBuf.lean`), `Stdout`/`BufWriter` (`StdoutLock*.lean`, `StdoutBufBase.lean`, `StdoutBuf.lean`), and `print!`.
- `Sync/`, `Env/`, `Rt/`: futex `Once`, `args_os`, `lang_start_internal`, stack-overflow handler, panic abort, and canonical 20-byte `__rust_begin_short_backtrace` (`ShortBacktrace.lean`).
- `Testing/`: `GenericsIterSmoke.lean` end-to-end composition & template byte-match smoke tests.
- `IfaceBase.lean`, `Iface.lean`, `TableAllocBase.lean`, `TableAlloc.lean`: existential `RustStdIface` and table allocator helpers.

## Conventions

- Optional sysroot roots are listed only in `[[sysroot_objects]] roots` in `Implementation/translation.toml` (never added to `[atoms] exports`), so binaries that omit unused sysroot functions link without required-export failures.
- All files start with `module`, `set_option autoImplicit false`, and plain `public section` (`@[expose]` only on non-`private` `def`s whose bodies callers unfold).
- Pure modules under `Proofs/Pure/` import only `ProofLib.Pure` and sibling `Pure.*` modules.
