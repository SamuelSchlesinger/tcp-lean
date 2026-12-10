# `VerifiedLibraries.Musl`: Minimal Static C Musl Runtime

`VerifiedLibraries.Musl` provides position-independent separation-logic proofs for static `aarch64-linux-musl` C binaries: thread-local `errno`, `memset`/`memcpy`, `read`/`write` stdio, and the full CRT entry/exit chain (`_start → _start_c → __libc_start_main → __init_libc → __init_tls → main → exit → _Exit`).

- **Leaf / application proofs**: `public import VerifiedLibraries.Musl.Proofs.Interfaces`
- **Standalone CRT linking (no stdio wrappers required)**: `public import VerifiedLibraries.Musl.Proofs.StartupStandalone`
- **Full runtime linking (CRT + `read`/`write` stdio)**: `public import VerifiedLibraries.Musl`
- **Build**: `timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.Musl`

---

## 1. Module Map

| Module | Role | Key Exports |
|---|---|---|
| [`Proofs/Interfaces.lean`](Proofs/Interfaces.lean) | Lightweight leaf contracts & existential stdio interface (no generated atom imports) | `ErrnoOwn`, leaf `AbiSpec`s, `muslStdinReadSpec`, `muslStdoutWriteSpec`, `MuslStdioIface` |
| [`Proofs/Pure/Auxv.lean`](Proofs/Pure/Auxv.lean), [`Proofs/Pure/Tls.lean`](Proofs/Pure/Tls.lean) | Pure `auxv` scanning & `PT_TLS` / `TPIDR_EL0` layout helpers | `Pure.syscallErrThreshold`, auxv & TLS offset models |
| [`Proofs/StartupStandalone.lean`](Proofs/StartupStandalone.lean) | Standalone CRT startup & whole-process `ElfRunsTo` adequacy (decoupled from stdio & allocators) | `MuslCrtCtx`, `MuslCrtGlobalsInit`, `MuslCrtPlacement`, `MuslCrtInitialResources{,At,Brk}`, `musl_crt_execve_start_reaches`, `musl_crt_elfRunsTo{,_at,_brk}` |
| [`../Musl.lean`](../Musl.lean) | Umbrella re-exporting all 24 verified `CodeAtom`s (`#check_fn_specs`) + turnkey full runtime bundles | `MuslRuntimeCtx`, `MuslRuntimeGlobalsInit`, `MuslRuntimePlacement`, `muslRuntimeStdioIface`, `musl_execve_start_reaches` |
| `Proofs/{Start,LibcStartMain,InitLibc,StaticInitTls,CopyTls,InitTp,LibcStartInit,Exit,ExitFini,UnderExit,InitDummy,SetThreadArea,ErrnoLocation,SyscallCp,SyscallRet,Read,Write,Memset,Memcpy}.lean` | Individual `@[fn_spec]` machine-code proofs over `pl : LinkPlacement` | Per-atom `*_atom_ok` and `*_sym_ok` theorems |

---

## 2. `ErrnoOwn`, Leaf `AbiSpec`s, & `MuslStdioIface`

All leaf contracts in [`Proofs/Interfaces.lean`](Proofs/Interfaces.lean) carry `*_frameX16` and `*_frameX30` proofs:

| Export | Kind | Meaning |
|---|---|---|
| `ErrnoOwn` | `SepProp` | Existential `tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal` |
| `dummyNoopSpec`, `setThreadAreaSpec oldTp`, `errnoLocationSpec tp` | `AbiSpec` | No-op init/fini hooks, `__set_thread_area`, and `__errno_location` |
| `syscallRetOkSpec`, `syscallRetSpec` | `AbiSpec` | `__syscall_ret` fast non-error (`x0 < Pure.syscallErrThreshold`) and general `ErrnoOwn`-updating path |
| `memsetUninitSpec`, `memsetSpec oldBs` | `AbiSpec` | `memset(dst, c, n)` over `ptsToUninit` or initialized `ptsTo` (`stackNeed := 16`) |
| `memcpyUninitSpec dq srcBs`, `memcpySpec dq dstBs srcBs` | `AbiSpec` | `memcpy(dst, src, n)` into uninitialized or initialized destination (`stackNeed := 16`) |
| `libcStartInitEmptySpec`, `libcExitFiniEmptySpec` | `AbiSpec` | Empty `.init_array` / `.fini_array` hooks |
| `muslStdinReadSpec rem`, `muslStdoutWriteSpec dq bs outBytes` | `AbiSpec` | `read(0, buf, count)` on `stdinStream rem` and `write(1, buf, count)` appending to `stdoutStream outBytes` |
| `MuslStdioIface onExit readAddr writeAddr` | `structure` | Existential bundle (`Ctx`, `[SepPersistent Ctx]`, `read_ok`, `write_ok`) decoupled from musl atoms; instantiated via `muslRuntimeStdioIface onExit pl hpl` |

---

## 3. Placement, Context Bundles, & Whole-Process Bridges

Choose between the **standalone CRT** entry points (when `--gc-sections` drops `read`/`write` or you use raw `svc #0` / `SYS_brk`) and the **full runtime** entry points (when `main` calls musl `read`/`write`):

| Bundle / Bridge | Standalone CRT (`StartupStandalone.lean`) | Full Runtime (`VerifiedLibraries.Musl`) |
|---|---|---|
| Persistent code/GOT ctx | `MuslCrtCtx pl` (`MuslCrtCtx_start`, `MuslCrtCtx_initLibc`) | `MuslRuntimeCtx pl` (entails `MuslCrtCtx`, `muslStdioCtx`, `muslStartCtx`, `initLibcCtx`) |
| Writable `.data`/`.bss` | `MuslCrtGlobalsInit pl` | `MuslRuntimeGlobalsInit pl` |
| Placement obligations | `MuslCrtPlacement pl` (all fields `:= by decide`) | `MuslRuntimePlacement pl` (`.toMuslCrtPlacement`, extends startup + initLibc + `read`/`write`) |
| `_start → main → exit` `Reaches` | `musl_crt_execve_start_reaches` | `musl_execve_start_reaches` |
| Whole-ELF `ElfRunsTo` adequacy | `musl_crt_elfRunsTo`, `musl_crt_elfRunsTo_at g`, `musl_crt_elfRunsTo_brk` | Compose `musl_crt_elfRunsTo*` with `hpl.toMuslCrtPlacement` and `muslRuntimeStdioIface` |

- `MuslCrtInitialResourcesAt g img.brkStart inputs AppWritableInit` (default `g = .gib64` via `MuslCrtInitialResources`) delivers `vaSlotsAt g`, `brkOwn`, `physMem`, `fdCredit`, standard streams, and `AppWritableInit` to `main`.
- `musl_crt_elfRunsTo_brk` additionally carves `brkUnmapped img.brkStart.toNat STACK_BASE_MIN` into `MuslCrtInitialResourcesBrk` for deterministic zero-filled `SYS_brk` allocation.
- **Common proof obligations** shared across `musl_execve_start_reaches` and `musl_crt_elfRunsTo*`:
  - Stack budget: `max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤ 0x5ff000` (inside Linux's `6 MiB` runtime stack floor).
  - Non-TLS ELF header check: `hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32` (no `PT_TLS` segment; binaries with `PT_TLS` use [`VerifiedLibraries.MuslRust`](../MuslRust/README.md)).
  - Frame preservation: `(mainSpec inputs).FrameX30` so `_start → __libc_start_main_stage2` returns cleanly into `exit(ret)`.
  - Stdio wiring: obtain `stdio := muslRuntimeStdioIface onExit pl hpl` and discharge `ctx ⊢ stdio.Ctx` via `MuslRuntimeCtx_stdio` / `muslRuntimeStdioIface_ctx`.

---

## 4. Copy-Pasteable Linking Snippet

```lean
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

-- After `elab_static_carve widget from widgetElfBytes using widgetStaticConfig`:
theorem widget_elfRunsTo : WidgetStmt := by
  obtain ⟨img, hparse, _, hentry, hphdr, hphent, hphnum, hbrk⟩ := widget_parse_ok
  exact musl_crt_elfRunsTo
    (pl := widgetBinPl)
    (AppWritableInit := widgetAppGlobalsInit)
    (R_main := fun inputs => ...)
    (outBytes := fun inputs => ...) (errBytes := fun _ => [])
    (dq := fun _ => .full) (entries := fun inputs => (initFsState inputs).entries)
    hparse hentry hphdr hphent hphnum hbrk
    (fun hp hl => widget_carve_static hp hl)
    ({} : MuslCrtPlacement widgetBinPl)
    (by dsimp only [MuslCrtCtx]; extract_loaded_ctx)
    (by dsimp only [MuslCrtGlobalsInit, widgetAppGlobalsInit]; extract_writable_init)
    (by decide) widgetPhdrBytes_length (by decide) widgetPhdrBytes_no_pt_tls
    hvalid hstack hmain hmain_x30 hmain_pre hmain_post
```
