# `VerifiedLibraries.MuslRust`: Rust-Sysroot Static Musl Runtime

`VerifiedLibraries.MuslRust` verifies the static `aarch64-unknown-linux-musl` C runtime shipped in the Rust sysroot (`self-contained/{crt1,crti,crtbegin,crtend,crtn}.o` and non-allocator `libc.a` objects): `ErrnoOwn`, memory/string routines, stdio/`poll`, virtual-memory syscalls (with redeemable `vmaToken` and `VaGranularity`-parametric `.gib2` support), POSIX signals/`abort`, and full `PT_TLS` + `.init_array`/`.fini_array` startup.

- **Leaf / allocator contracts (no generated atoms)**: `public import VerifiedLibraries.MuslRust.Proofs.Contracts` (plus `VmaContracts` for redeemable `vmaToken` specs)
- **Full runtime linking (98 verified `CodeAtom`s)**: `public import VerifiedLibraries.MuslRust`
- **Build**: `timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.MuslRust`

---

## 1. Module Map

| Module / Directory | Role | Key Exports |
|---|---|---|
| [`Proofs/Contracts.lean`](Proofs/Contracts.lean) | Core leaf `AbiSpec`s & non-VMA allocator dependency bundles (no atom imports) | `ErrnoOwn`, `LibcPostInitCtx`, memory/stdio/signal/`abort`/VM `AbiSpec`s, `MuslAllocDepsIface{,At}` |
| [`Proofs/VmaContracts.lean`](Proofs/VmaContracts.lean) | Redeemable-`vmaToken` VM contracts (`.gib64` & `VaGranularity`-parametric) | `mmapAnonRw{,Zero}VmaSpec{,At}`, `munmapVmaSpec{,At}`, `mremapMaymoveVmaSpec{,At}`, `MuslAllocVmaDepsIface{,At}` |
| `Proofs/Pure/{Auxv,Mem,Tls}.lean` | Pure models for `auxv`, overlapping byte copies, and `PT_TLS` (`copyTlsTp8`) | `Pure.copyTlsTp8`, byte-slice copy lemmas |
| `Proofs/Leaves/AllocDeps.lean`, `AllocDepsAt.lean` | Concrete `MuslAlloc{,Vma}DepsIface{,At}` instantiations for `Mallocng` | `MuslAllocDepsCtx`, `muslAlloc{,Vma}DepsIface{,At}`, `mkMuslAlloc{,Vma}DepsAt` |
| `Proofs/Leaves/*.lean` | Verified `@[fn_spec]` leaves: `Memcpy`, `Memmove`, `Memset`, `Mmap`, `Mprotect`, `Munmap`, `Mremap`, `VmaSyscalls`, `Read`, `Write`, `Poll`, `Getauxval`, `Sysconf`, `Lock`, `ErrnoLocation`, `SyscallCp`, `SyscallRet`, `Sigaction*`, `Sigaltstack`, `Abort` | Per-symbol `*_atom_ok` / `*_sym_ok`, `pollStdioSpec`, `MuslSigactionGlobals` |
| [`Proofs/Startup/ExecveBridge.lean`](Proofs/Startup/ExecveBridge.lean) (+ `Proofs/Startup/*.lean`) | End-to-end `_start → __init_libc` (`PT_TLS`) → `.init_array` → `main` → `.fini_array` → `exit` | `MuslRustStartupPlacement`, `MuslRustStartupCtx`, `MuslRustStartupGlobalsInit`, `MuslRustTlsPhdrLayout`, `MuslRustPostInitState`, `MuslRustExecveHooks`, `muslRust_execve_start_reaches{,_of_initLibc}` |
| [`../MuslRust.lean`](../MuslRust.lean) | Umbrella (`#check_fn_specs` on all 98 `CodeAtom`s) + turnkey leaf placement/ctx | `MuslRustLeavesPlacement`, `MuslRustLeavesCtx`, `muslAlloc{,Vma}DepsOfPlacement`, `muslRust_*_ok` |

---

## 2. Core State & Leaf `AbiSpec`s ([`Contracts.lean`](Proofs/Contracts.lean))

- **Thread-local `errno` & post-init `__libc`**:
  - `ErrnoOwn`: `∃ₛ tp errnoVal, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal`.
  - `LibcPostInitCtx libcAddr auxvPtr (secureByte := 0#8)`: persistent (`SepPersistent`) read-only bytes of `__libc` established by `__init_libc` and consumed by `getauxval`, `sysconf`, `mprotect`, and `RustStd`.
- **Leaf `AbiSpec` families** (each with `*_frameX16` and `*_frameX30`):
  - **Helpers & single-threaded locks**: `dummyNoopSpec`, `initFiniNoopSpec`, `setThreadAreaSpec`, `errnoLocationSpec`, `syscallRetOkSpec`, `syscallRetSpec` (`stackNeed := 32`), `lockNoopSpec`, `unlockNoopSpec`, `getauxvalSpec`, `sysconfPagesizeSpec`.
  - **Memory**: `memsetUninitSpec`, `memsetSpec`, `memcpyUninitSpec`, `memcpySpec`, `memmoveUninitSpec`, `memmoveSpec`.
  - **Stdio & `poll`**: `muslStdinReadSpec`, `muslStdoutWriteSpec`, and `pollStdioSpec` (in `Leaves/Poll.lean`).
  - **Signals & `abort`**: `blockAppSigsUninitSpec`, `blockAllSigsNullSpec`, `restoreSigsSpec`, `restoreSigsDeliverSigabrtSpec`, `raiseSigabrtSpec`, `abortSpec`, plus `libcSigaction{QueryNull,QueryOldUninit,QueryOldOwnUninit}Spec` (`Leaves/SigactionBase.lean`) and `sigaltstack` specs (`Leaves/Sigaltstack.lean`).
    - Signal handlers require `MuslSigactionGlobals pl` (initialized from `.bss` via `muslSigactionGlobals_init`) and initial kernel signal state from `world_init_with_sigs_of_carve_static`.

---

## 3. Virtual Memory, `vmaToken` Contracts, & Allocator Dependencies

| Variant | `mmap` / `munmap` / `mremap` Specs | Existential Bundle | Concrete Constructors (`Leaves/AllocDeps{,At}.lean`) |
|---|---|---|---|
| **`.gib64` non-VMA** | `mmapAnonRwSpec`, `mmapAnonRwZeroSpec`, `mmapAnonProtNoneSpec`, `mmapFixedProtNoneSpec`, `mprotect*Spec`, `munmapSpec`, `mremapMaymoveSpec` | `MuslAllocDepsIface onExit pl` | `muslAllocDepsIface`, `muslAllocDepsOfPlacement` |
| **`.gib64` redeemable `vmaToken`** | `mmapAnonRwVmaSpec`, `mmapAnonRwZeroVmaSpec`, `munmapVmaSpec`, `mremapMaymoveVmaSpec` | `MuslAllocVmaDepsIface onExit pl` | `muslAllocVmaDepsIface`, `muslAllocVmaDepsOfPlacement` |
| **`vg : VaGranularity` (`.gib2` / `.gib64`)** | `mmapAnonRwSpecAt vg`, `mmapAnonRwZeroSpecAt vg`, `mmapAnonProtNoneSpecAt vg`, `mremapMaymoveSpecAt vg` | `MuslAllocDepsIfaceAt vg onExit pl` | `muslAllocDepsIfaceAt`, `mkMuslAllocDepsAt` |
| **`vg : VaGranularity` + `vmaToken`** | `mmapAnonRwVmaSpecAt vg`, `mmapAnonRwZeroVmaSpecAt vg`, `munmapVmaSpecAt vg`, `mremapMaymoveVmaSpecAt vg` | `MuslAllocVmaDepsIfaceAt vg onExit pl` | `muslAllocVmaDepsIfaceAt`, `mkMuslAllocVmaDepsAt` |

- Redeemable-`vmaToken` contracts return `vmaTokenAt vg addr pgLen` from `mmap` and refund `vaSlotsAt vg 2` on `munmap`, enabling bounded-VA slab allocators (`Mallocng` `SlabPoolIface` over `vg = .gib2`).
- Every constructor exports a matching `*_ctx` lemma (`muslAllocDepsIface_ctx`, `muslAllocVmaDepsIface_ctx`, `mkMuslAllocDepsAt_ctx`, `mkMuslAllocVmaDepsAt_ctx`) reducing `.Ctx` to `MuslAllocDepsCtx pl`.

---

## 4. Turnkey Leaf Bundles & Startup Bridge

- **Leaf bundle (`VerifiedLibraries.MuslRust`)**:
  - `MuslRustLeavesPlacement pl` (all symbol & veneer fields default to `by decide`) + `MuslRustLeavesCtx pl` (`MuslRustLeavesCtx_allocDeps : MuslRustLeavesCtx pl ⊢ MuslAllocDepsCtx pl`).
  - Turnkey leaf theorems given `hpl : MuslRustLeavesPlacement pl`: `muslRust_read_ok`, `muslRust_write_ok`, `muslRust_memmove_ok`, `muslRust_memset_uninit_ok`, `muslRust_poll_stdio_ok`, `muslRust_sysconf_pagesize_ok`, `muslRust_getauxval_ok`, `muslRust_signal_ok`, `muslRust_sigaction_{query_old_uninit,query_old_own_uninit,set_null}_ok`, and `muslRust_sigaltstack_{query_uoss,set_null,disable_pad}_ok`.
- **Startup bridge ([`Proofs/Startup/ExecveBridge.lean`](Proofs/Startup/ExecveBridge.lean))**:
  - `MuslRustStartupPlacement pl`, `MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0`, `MuslRustStartupGlobalsInit pl`, and `MuslRustStdioGlobalsInit pl` (`unpack_muslRustStdioGlobalsInit`).
  - `MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes` certifies the `48`-byte `.tdata` / `80`-byte `PT_TLS` header (all fields default to `by decide`).
  - `MuslRustPostInitState` holds the initialized `TPIDR_EL0` (`Pure.copyTlsTp8`), `ErrnoOwn`, copied `.tdata` + zeroed `.tbss`, and post-init `__libc` globals handed into `.init_array`.
  - `MuslRustExecveHooks` threads three `.init_array` hooks (`fn0..fn2`, `P0 → P1 → P2 → P3`), one `.fini_array` hook (`fnFini0`, `QFini0 → QFini1`), and `stage2StackNeed` into `muslRust_execve_start_reaches` (or `muslRust_execve_start_reaches_of_initLibc` for a custom `__init_libc` proof).
  - `main` receives `ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)` as its persistent context.

```lean
open VerifiedLibraries.MuslRust

-- 1. Build allocator dependencies from a single `by decide` placement record:
let hleaves : MuslRustLeavesPlacement widgetPl := {}
let vmaDeps := muslAllocVmaDepsOfPlacement onExit widgetPl hleaves
-- For `.gib2` 2-MiB VMA slots (e.g. `SlabPool`), use `mkMuslAllocVmaDepsAt .gib2 onExit widgetPl ...`

-- 2. Drive `_start → __init_libc → .init_array → main → .fini_array → exit`:
exact muslRust_execve_start_reaches
  ({} : MuslRustStartupPlacement widgetPl) ({} : MuslRustTlsPhdrLayout ...)
  hooks hctx hcap hmemset hmemcpy hinit_post hmain hmain_x30 hmain_pre hmain_post
```
