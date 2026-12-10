# `VerifiedLibraries`: Reusable Verified C & Rust Static Runtime Libraries

`VerifiedLibraries` is a standalone Lake package sitting between `ProofLib` and per-campaign case studies:

```text
Arm64  <  ProofLib  <  VerifiedLibraries  <  CaseStudies/<Campaign>
```

Each subdirectory verifies position-independent `CodeAtom` / `ObjDataAtom` proofs once over abstract `pl : LinkPlacement` (zero concrete binary addresses) so downstream C and Rust binaries link static `musl`, `mallocng`, `libstd`, and CLI drivers via `elab_static_carve` with zero libc hooks and zero re-proving.

---

## 1. Building & Import Convention

### Building `VerifiedLibraries`

```bash
# Build all five default library targets (Musl, MuslRust, Mallocng, RustStd, FrcCli):
timeout 600 lake -d VerifiedLibraries build --no-ansi

# Build a single runtime library target:
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.Musl
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.MuslRust
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.Mallocng
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.RustStd
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.FrcCli
```

### Import Convention (Keep `.olean` Cones Small)

| Where You Are | What to Import | Why |
|---|---|---|
| **Leaf / application proofs** (`Proofs/*.lean`) | Specific interface or contract modules (`VerifiedLibraries.<Lib>.Proofs.{Interfaces,Contracts,VmaContracts,Iface}`) | Gives `AbiSpec`s and existential `*Iface` records without pulling in generated `*Atoms.lean` tables or runtime proof cones. |
| **Whole-binary linkers** (`Proofs/ExecveLink.lean`, `Proofs/Link.lean`) | Umbrella module (`VerifiedLibraries.<Lib>`) | Brings in turnkey `*Placement`, `*Ctx`, `*GlobalsInit`, `mk*Iface` constructors, and whole-process `_start → main → exit` bridges. |

All files in `VerifiedLibraries/` follow the repository's `module` isolation rules (`set_option autoImplicit false`, plain `public section`, `@[expose]` only on non-`private` `def`s whose bodies callers unfold).

---

## 2. Libraries in This Package

| Library | Umbrella Module | Guide | Scope & Key Exports |
|---|---|---|---|
| **Musl (C)** | [`Musl.lean`](Musl.lean) | [`Musl/README.md`](Musl/README.md) | Minimal static C `musl` runtime: `memset`/`memcpy`, `ErrnoOwn`, `read`/`write` (`MuslStdioIface`), CRT startup (`_start → __init_libc → main → exit`), and turnkey `musl_crt_elfRunsTo*` adequacy bridges. |
| **MuslRust** | [`MuslRust.lean`](MuslRust.lean) | [`MuslRust/README.md`](MuslRust/README.md) | Rust-sysroot static `musl` runtime: memory/string ops (`memset`/`memcpy`/`memmove`), `mmap`/`mprotect`/`munmap`/`mremap` (including redeemable `vmaToken` & `VaGranularity` `.gib2` contracts), signals/`abort`, `poll`, `getauxval`/`sysconf`, `PT_TLS` + `.init_array`/`.fini_array` startup (`muslRust_execve_start_reaches`). |
| **Mallocng** | [`Mallocng.lean`](Mallocng.lean) | [`Mallocng/Proofs/README.md`](Mallocng/Proofs/README.md) | Static `musl` `mallocng` allocator (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `posix_memalign`, `free`): existential `MallocngIface`, `MallocngCallocIface`, `.gib64` `TablePool`, and `.gib2` `SlabPoolIface` (`mkSlabPoolMallocngIface`). |
| **RustStd** | [`RustStd.lean`](RustStd.lean) | [`RustStd/Proofs/README.md`](RustStd/Proofs/README.md) | Static Rust `libcore`/`liballoc`/`libstd`/`compiler_builtins` runtime: `RustStdIface`, `lang_start_internal`, `RawVec` & `drop_glue` templates, `Fmt`, `Io` (`Stdin`/`Stdout`), `SwissTableAt`, `ContainerFocus`, and higher-order `Iter` rules. |
| **FrcCli** | [`FrcCli.lean`](FrcCli.lean) | [`FrcCli/README.md`](FrcCli/README.md) | Turnkey bidirectional C codec CLI driver (`main`, `frc_read_all`, `frc_write_all`, `frc_streq`): `FrcCCodecIface`, `frcCodecSpec`, `FrcWorldInitOk`, and `frc_c_{decode,encode,codec}_stmt` discharging `Specs.Codec.CodecSpec`. |

---

## 3. Quick Lookup: "I Need `AbiSpec` / `Iface` for X → Import Y"

| Need | Primary Symbols | Leaf / Interface Import | Linker / Umbrella Import |
|---|---|---|---|
| `memset`, `memcpy` (C binary) | `memsetSpec`, `memsetUninitSpec`, `memcpySpec`, `memcpyUninitSpec` | `VerifiedLibraries.Musl.Proofs.Interfaces` | `VerifiedLibraries.Musl` |
| `memset`, `memcpy`, `memmove` (Rust binary) | `memsetSpec`, `memcpySpec`, `memmoveSpec`, `muslRust_memmove_ok` | `VerifiedLibraries.MuslRust.Proofs.Contracts` | `VerifiedLibraries.MuslRust` |
| `malloc`, `realloc`, `free` (existential) | `MallocngIface`, `mallocNonOomSpec`, `reallocFullSpec`, `freeBudgetSpec`, `HasBlockVaLimit` | `VerifiedLibraries.Mallocng.Proofs.Iface` | `VerifiedLibraries.Mallocng` (`mkMallocngIface`, `mkMallocngIfaceGib2`) |
| `calloc` / `.gib2` slab pool | `MallocngCallocIface`, `SlabPoolWrapHeap`, `mkSlabPoolMallocngIface` | `VerifiedLibraries.Mallocng.Proofs.SlabPoolIface` | `VerifiedLibraries.Mallocng` (`mkMallocngCallocIface{,Gib2}`) |
| `mmap`, `mprotect`, `munmap`, `mremap` | `mmapAnonRwSpec{,At}`, `munmapSpec`, `mremapMaymoveSpec{,At}`, `MuslAllocDepsIface{,At}` | `VerifiedLibraries.MuslRust.Proofs.Contracts` | `VerifiedLibraries.MuslRust` (`muslAllocDepsOfPlacement`, `mkMuslAllocDepsAt`) |
| Redeemable-`vmaToken` `mmap`/`munmap`/`mremap` | `mmapAnonRwVmaSpec{,At}`, `munmapVmaSpec{,At}`, `mremapMaymoveVmaSpec{,At}`, `MuslAllocVmaDepsIface{,At}` | `VerifiedLibraries.MuslRust.Proofs.VmaContracts` | `VerifiedLibraries.MuslRust` (`muslAllocVmaDepsOfPlacement`, `mkMuslAllocVmaDepsAt`) |
| `stdin` / `stdout` / `errno` (C binary) | `ErrnoOwn`, `muslStdinReadSpec`, `muslStdoutWriteSpec`, `MuslStdioIface` | `VerifiedLibraries.Musl.Proofs.Interfaces` | `VerifiedLibraries.Musl` (`muslRuntimeStdioIface`) |
| `stdin` / `stdout` / `poll` / `errno` / `getauxval` / `sysconf` (Rust) | `ErrnoOwn`, `LibcPostInitCtx`, `muslStdinReadSpec`, `muslStdoutWriteSpec`, `pollStdioSpec`, `getauxvalSpec`, `sysconfPagesizeSpec` | `VerifiedLibraries.MuslRust.Proofs.Contracts` (+ `Leaves.Poll`) | `VerifiedLibraries.MuslRust` (`MuslRustLeavesPlacement`) |
| Signals & `abort` (`signal`, `sigaction`, `sigaltstack`) | `abortSpec`, `raiseSigabrtSpec`, `muslRust_sigaction_*`, `muslRust_sigaltstack_*` | `VerifiedLibraries.MuslRust.Proofs.Contracts` (+ `Leaves.SigactionBase`) | `VerifiedLibraries.MuslRust` (`MuslRustLeavesPlacement`) |
| `lang_start_internal`, `Stdin`/`Stdout`, `RawVec` | `RustStdIface`, `mkRustStdIface`, `lang_start_internal_*_at_sym_ok` | `VerifiedLibraries.RustStd.Proofs.Iface` (+ `Alloc.RawVecOwn`) | `VerifiedLibraries.RustStd` |
| Generic Rust containers, focus, & iterators | `ContainerFocus`, `RustElemsAt`, `SwissTableAt`, `SliceIterAt`, `reaches_iter_try_fold` | `VerifiedLibraries.RustStd.Proofs.{Focus,Containers.ElemRep,Collections.SwissTableAt,Iter.LoopRules}` | `VerifiedLibraries.RustStd` |
| C CRT `_start → main → exit` & `ElfRunsTo` | `MuslCrtPlacement`, `musl_crt_execve_start_reaches`, `musl_crt_elfRunsTo{,_at,_brk}` | `VerifiedLibraries.Musl.Proofs.StartupStandalone` | `VerifiedLibraries.Musl` (`musl_execve_start_reaches`) |
| Rust CRT `_start → __init_libc → main → exit` | `MuslRustStartupPlacement`, `MuslRustTlsPhdrLayout`, `MuslRustExecveHooks`, `muslRust_execve_start_reaches` | `VerifiedLibraries.MuslRust.Proofs.Startup.ExecveBridge` | `VerifiedLibraries.MuslRust` |
| Bidirectional C codec CLI (`CodecSpec`) | `FrcCCodecIface`, `frcCodecSpec`, `FrcCodecSuccessPost`, `frc_c_{decode,encode,codec}_stmt` | `VerifiedLibraries.FrcCli.Proofs.Iface` | `VerifiedLibraries.FrcCli` (`FrcCWholeElfPlacement`) |

---

## 4. Dependency Graph Between Libraries

```text
VerifiedLibraries.Musl         (standalone C musl CRT, stdio, memset/memcpy)
VerifiedLibraries.MuslRust     (standalone Rust-sysroot musl leaves + startup)
  ├──► VerifiedLibraries.Mallocng  (depends on MuslRust.Proofs.{Contracts,VmaContracts})
  │      ├──► VerifiedLibraries.RustStd  (depends on MuslRust + Mallocng)
  │      └──► VerifiedLibraries.FrcCli   (hybrid C CLI driver over Musl + MuslRust + Mallocng)
```

For inspecting extracted symbols in any `VerifiedLibraries/<Lib>/Generated/*Atoms.lean` without reading generated files directly, use:

```bash
./tools/dev/lean-sig/lean-sig disasm VerifiedLibraries/<Lib>/Generated/<Lib>Atoms.lean <sym>
./tools/dev/lean-sig/lean-sig lookup <pattern> VerifiedLibraries/<Lib>/Generated/<Lib>Atoms.lean
```

---

## 5. Practical Linking Notes & Related Guides

- **Two-stage linking**: Keep layout-generic runtime wiring (`Musl*Placement`, `MallocngPlacement`, `RustStdIface`, `FrcCWholeElfPlacement`) in `Proofs/ExecveLink.lean` and import concrete `*BinPlacement` only in `Proofs/Link.lean` alongside `elab_static_carve`.
- **Granularity choice (`VaGranularity`)**: Use `.gib64` (`fullStateWorld`, `3998` VMA slots) by default (`mkMallocngIface`, `muslAllocDepsOfPlacement`); switch to `.gib2` (`fullStateWorldAt .gib2`, `2 MiB` slots) via `mkMuslAllocVmaDepsAt .gib2` + `mkSlabPoolMallocngIface` / `mkMallocngIfaceGib2` for arena-heavy heaps.
- **Signal-capable binaries**: Whenever any reachable path calls `rt_sigaction`, `rt_sigprocmask`, `sigaltstack`, or `abort()`/`rust_panic`, initialize the world with `world_init_with_sigs_of_carve_static`.
- **Related guides**: [`ProofLib/README.md`](../ProofLib/README.md), [`ProofLib/Process/README.md`](../ProofLib/Process/README.md), and `docs/dev/guides/README.md`.
