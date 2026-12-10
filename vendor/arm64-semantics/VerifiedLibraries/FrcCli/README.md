# `VerifiedLibraries.FrcCli`: Turnkey C Codec & Multi-Subcommand CLI Driver

`VerifiedLibraries.FrcCli` verifies a reusable static C CLI driver and helper library ([`Implementation/frc_cli.h`](Implementation/frc_cli.h), [`Implementation/frc_cmd_helpers.h`](Implementation/frc_cmd_helpers.h), [`Implementation/frc_handles.h`](Implementation/frc_handles.h), [`Implementation/frc_utf8.h`](Implementation/frc_utf8.h), `libfrc_cli_runtime.a`) for both bidirectional `Specs.Codec.CodecSpec` CLIs (`argv[1]` = `"decode"` or `"encode"`) and multi-subcommand API-script CLIs:

- Exit codes: `FRC_OK = 0`, `FRC_REJECT = 1` (codec/script rejection or OOM), `FRC_STDIN_TOO_LONG = 2` (`stdin.length > max_in`), `FRC_USAGE = 64` (bad `argv` or unmatched subcommand).
- **Bidirectional codec binaries**: supply `frc_codec`, `frc_max_in`, and `frc_max_out`, prove `FrcCCodecIface` once, and discharge whole-ELF `S.DecodeStmt`, `S.EncodeStmt`, or `S.CodecStmt` in one theorem call (`frc_cli.o` stays self-contained and unchanged).
- **Multi-subcommand binaries**: define `main` invoking `frc_cli_run_subcmds(argc, argv, cmds, n_cmds, max_in, max_out)` over a `struct frc_subcmd` table (`{ const char *name; frc_codec_fn fn; }`) and discharge whole-ELF theorems via `frc_c_subcmds_stmt`, `frc_c_subcmds_decode_stmt`, and `frc_c_subcmds_usage_stmt`.
- **Reusable C driver helpers**: verified table-driven command-script dispatcher (`frc_cmd_dispatch`), typed argument extractors (`frc_cmd_arg_{i32le,opt_u32le,cstr}`), single-call response frame emitters (`frc_cmd_resp_{empty,u8,bool,u32le,i32le,opt_u32le,bytes,opt_cstr}`), growable pointer handle table (`struct frc_handles`), and 9-state RFC 3629 UTF-8 DFA + NUL-free C-string validator (`frc_utf8_{step,valid,valid_cstr}`).
- **Codec leaf proofs**: `public import VerifiedLibraries.FrcCli.Proofs.Iface`
- **Whole-ELF linking**: `public import VerifiedLibraries.FrcCli`
- **Build**: `timeout 600 lake -d VerifiedLibraries build --no-ansi --wfail VerifiedLibraries.FrcCli`

---

## 1. Module Map

| Module | Role | Key Exports |
|---|---|---|
| [`Proofs/Iface.lean`](Proofs/Iface.lean) | Per-codec verification obligation (imports `Mallocng` only) | `FrcCodecSuccessPost`, `frcCodecSpec`, `frcCodecSpec_frameX{16,30}`, `FrcCCodecIface` |
| [`Proofs/CodecBridge.lean`](Proofs/CodecBridge.lean) | Whole-ELF placement, world init, and `Specs.Codec.CodecSpec` theorems | `FrcCWholeElfPlacement`, `FrcCDriverLoadedCtx`, `FrcCDriverWritableInit`, `FrcWorldInitOk`, `frcWorldInit_of_carve`, `Frc{Decode,Encode}{Accept,Reject}`, `frc_c_{decode,encode,codec}_stmt` |
| [`Proofs/Subcmds.lean`](Proofs/Subcmds.lean) | Multi-subcommand router (`frc_cli_run_subcmds`) & zero-stepping I/O transports | `FrcSubcmdsPlacement`, `FrcSubcmdsCtx`, `frcSubcmdFnSpec`, `FrcSubcmdEntry`, `FrcSubcmdTableOwn`, `frc_cli_run_subcmds_{match,usage}_{atom,sym}_ok` |
| [`Proofs/SubcmdsBridge.lean`](Proofs/SubcmdsBridge.lean) | Whole-ELF multi-subcommand `ElfRunsTo` theorems | `FrcCSubcmdsWholeElfPlacement`, `FrcCSubcmdsDriverLoadedCtx`, `frcSubcmdsMainSpec`, `frcSubcmdsMainUsageSpec`, `frc_c_subcmds_{stmt,decode_stmt,usage_stmt}` |
| [`Proofs/CmdPure.lean`](Proofs/CmdPure.lean) | Pure wire framing, typed arg/resp codecs, & counted-script parser | `u32leBytes`, `frameBytes`, `resp*Bytes`, `decodeArg{I32le,OptU32le,Cstr}`, `parseCmdOne`, `parseCmdCount`, `parseCountedScript` |
| [`Proofs/CmdBuf.lean`](Proofs/CmdBuf.lean) | Growing `struct frc_buf` & all 8 single-call `frc_cmd_resp_*` emitters | `FrcBufOwn`, `frcBufOwn_to_successPost`, `FrcCmdBufPlacement`, `FrcCmdBufCtx`, `frc_cmd_buf_{put,frame}_sym_ok`, `frc_cmd_resp_{empty,u8,bool,u32le,i32le,opt_u32le,bytes,opt_cstr}_sym_ok` |
| [`Proofs/CmdArgs.lean`](Proofs/CmdArgs.lean) | `struct frc_cmd_reader` / `struct frc_cmd` parser & typed arg extractors | `FrcCmdReaderOwn`, `FrcCmdOwn`, `FrcCmdFullOwn`, `FrcCmdArgsPlacement`, `FrcCmdArgsCtx`, `frc_cmd_{parse_next,arg_i32le,arg_opt_u32le,arg_cstr}_sym_ok` |
| [`Proofs/CmdDispatch.lean`](Proofs/CmdDispatch.lean) | Table-driven `[n_cmds: u32le]` command-script dispatcher (`frc_cmd_dispatch`) | `FrcCmdOpEntry`, `FrcCmdOpTableOwn`, `FrcDispatchTrace`, `FrcDispatchReject`, `FrcCmdDispatchPlacement`, `FrcCmdDispatchCtx`, `frcCmdHandlerSpec`, `frc_cmd_dispatch_sym_ok` |
| [`Proofs/Handles.lean`](Proofs/Handles.lean) | Growable monotonic `uint32_t` pointer handle table (`struct frc_handles`) | `FrcHandlesOwn`, `FrcHandleSlotsInv`, `FrcHandlesPlacement`, `FrcHandlesCtx`, `frc_handles_{init,get,free_slot,alloc,clear_all,clear_all_null}_sym_ok` |
| [`Proofs/Utf8Pure.lean`](Proofs/Utf8Pure.lean) | 9-state RFC 3629 UTF-8 DFA pure model & scalar-value equivalence | `utf8Step`, `utf8Fold`, `utf8Valid`, `utf8ValidCstr`, `isUnicodeScalar`, `encodeUtf8Scalar`, `utf8Valid_iff_exists_scalars` |
| [`Proofs/Utf8.lean`](Proofs/Utf8.lean) | Verified VDec-lifted `frc_utf8_step` + `frc_utf8_{valid,valid_cstr}` proofs | `FrcUtf8Placement`, `FrcUtf8Ctx`, `frc_utf8_{step,valid,valid_cstr}_sym_ok` |
| [`../FrcCli.lean`](../FrcCli.lean) | Umbrella re-exporting all 89 driver/helper/runtime `CodeAtom`s (`#check_fn_specs`) | All `FrcCli` driver, helper, runtime, and bridge modules |
| `Proofs/{Pure,Streq,ReadAll,WriteAll,Main}.lean` | Bidirectional driver proofs (`frc_streq`, `frc_read_all`, `frc_write_all`, `main`) | `Pure.MAX_FRC_IN`, `Pure.readAllPhysReserve`, `Pure.readAllSlotsReserve` |
| `Proofs/{RuntimeDeps,ReadWrite,InitLibc}.lean` | Hybrid `musl` CRT / stdio / `mallocng`-dependency transports | `FrcAllocDepsPlacement`, `FrcStdioPlacement`, `FrcInitLibcPlacement` |

---

## 2. Codec Contract (`Proofs/Iface.lean`)

The bidirectional C entry point has signature:

```c
int frc_codec(int mode, const unsigned char *in, size_t in_len, size_t max_out,
              unsigned char **out, size_t *out_len);
```

- **`FrcCodecSuccessPost m maxOut outSlot outLenSlot acceptPred`**: On return `0` (`FRC_OK`), either `*out = NULL ∧ *out_len = 0 ∧ acceptPred []`, or `*out` points to a non-null `m.Block outPtr outCap` holding `outBytes` (`outBytes.length ≤ maxOut`, `acceptPred outBytes`) plus trailing uninitialized capacity (`outCap - outBytes.length`).
- **`frcCodecSpec m mode inPtr inBytes inCap maxOut codecPhys codecSlots sCodec acceptPred rejectAllowed`**: Full AAPCS64 `AbiSpec` threading `m.Heap`, preserving `inPtr` (`inBytes`), and returning either `0#32` with `FrcCodecSuccessPost` or `1#32` under `rejectAllowed` (with `*out`/`*out_len` safely freed/cleared).
- **`FrcCCodecIface onExit pl maxIn maxOut`**: Record bundling:
  - `Ctx` (`[SepPersistent Ctx]`) and `.rodata` proof `maxOut_loaded` for `frc_max_out`,
  - Resource budgets: `codecStackNeed ≤ 1048576`, `codecPhysNeed`, `codecSlotsNeed`,
  - Relational predicates: `decodeAccept`, `decodeReject`, `encodeAccept`, `encodeReject`,
  - `decode_ok` (`mode = 0#32`) and `encode_ok` (`mode = 1#32`) parameterized over any `m : MallocngIface onExit pl` satisfying `HasBlockVaLimit m` and `m.reallocStackNeed ≤ 4960`.

---

## 3. Multi-Subcommand Router (`Proofs/Subcmds.lean`, `Proofs/SubcmdsBridge.lean`)

For CLIs exposing multiple `argv[1]` subcommands, link `frc_subcmds.o` (without `frc_cli.o`) and define a small `main` calling `frc_cli_run_subcmds`:

```c
typedef int (*frc_codec_fn)(const unsigned char *in, size_t in_len, size_t max_out,
                            unsigned char **out, size_t *out_len);

struct frc_subcmd {
  const char *name;
  frc_codec_fn fn;
};

int frc_cli_run_subcmds(int argc, char **argv, const struct frc_subcmd *cmds, size_t n_cmds,
                        size_t max_in, size_t max_out);
```

- `Subcmds.lean` transports `frc_streq`, `frc_read_all`, and `frc_write_all` onto `frc_subcmds.o` without re-stepping them, and proves both matched-subcommand execution (`frc_cli_run_subcmds_match_sym_ok`) and `FRC_USAGE = 64` rejection (`frc_cli_run_subcmds_usage_sym_ok`).
- `SubcmdsBridge.lean` lifts any verified `main` invoking `frc_cli_run_subcmds` directly into whole-binary `ElfRunsTo` via `frc_c_subcmds_stmt`, `frc_c_subcmds_decode_stmt`, and `frc_c_subcmds_usage_stmt`.

---

## 4. Reusable C Driver Helpers (`CmdBuf`, `CmdArgs`, `CmdDispatch`, `Handles`, `Utf8`)

- **Command dispatcher (`frc_cmd_dispatch`)**: Parses `[n_cmds: u32le]` followed by `n_cmds` byte-framed commands (`op:u8, nargs:u8, nargs × (len:u32le, bytes)`), looks up `op` in `const struct frc_cmd_op ops[]` (`{ op, min_args, max_args, handler }`), validates `min_args ≤ nargs ≤ max_args`, runs each handler against a growing `struct frc_buf`, rejects trailing input bytes, and yields a `FrcCodecSuccessPost`-compatible `(out, out_len)` pair on success (freeing partial output on rejection).
- **Typed argument extractors & response emitters**: `frc_cmd_arg_{i32le,opt_u32le,cstr}` decode signed 32-bit integers, tagged optional `u32le` values (`[0]` vs `[1] || u32le`), and NUL-free `malloc`ed C strings; `frc_cmd_resp_{empty,u8,bool,u32le,i32le,opt_u32le,bytes,opt_cstr}` emit length-prefixed response frames into `struct frc_buf` in a single call.
- **Growable handle table (`struct frc_handles`)**: Monotonic non-reused `uint32_t` handle IDs with verified `init`, `alloc(&id)`, `get(id)`, `free_slot(id)`, and `clear_all(dtor, ctx)` (supporting both `dtor = NULL` and arbitrary per-slot destructor invariants `FrcHandleSlotsInv`).
- **UTF-8 validator (`frc_utf8_*`)**: 9-state RFC 3629 UTF-8 DFA (`FRC_UTF8_ACCEPT = 0`, `FRC_UTF8_REJECT = 8`) with VDec-lifted `frc_utf8_step`, whole-buffer `frc_utf8_valid`, NUL-free C-string `frc_utf8_valid_cstr`, and bidirectional equivalence to Unicode scalar-value encoding (`Utf8Pure.utf8Valid_iff_exists_scalars`).

---

## 5. Whole-ELF Bridge (`Proofs/CodecBridge.lean`) & Linking Snippet

| Export | Purpose |
|---|---|
| `FrcCWholeElfPlacement pl` | Aggregates `MuslStartupPlacement`, `FrcInitLibcPlacement`, `FrcRuntimeDepsPlacement`, `FrcReadWritePlacement`, `MallocngPlacement`, `FrcMainPlacement`, and `_start` bounds (default `:= by exact {}`). |
| `FrcCDriverLoadedCtx pl`, `FrcCDriverWritableInit pl` | Persistent driver/runtime code context and writable `.data`/`.bss` atoms, discharged automatically via `extract_loaded_ctx` / `extract_writable_init`. |
| `FrcWorldInitOk elfBytes LoadedCtx WritableInit`, `frcWorldInit_of_carve` | Bridges `elab_static_carve`'s `<stem>_carve_static` lemma into `fullStateWorld s0` extraction. |
| `FrcDecodeAccept`, `FrcDecodeReject`, `FrcEncodeAccept`, `FrcEncodeReject` | Canonical `Specs.Codec.CodecSpec` acceptance/rejection shorthands matching `FrcCCodecIface` predicates (so default `hdec_acc`/`hdec_rej`/`henc_acc`/`henc_rej` arguments close by `exact h`). |
| `frc_c_decode_stmt`, `frc_c_encode_stmt`, `frc_c_codec_stmt` | Discharge `S.DecodeStmt elfBytes`, `S.EncodeStmt elfBytes`, and `S.CodecStmt elfBytes` (`S : Specs.Codec.CodecSpec α`); placement, `extract_loaded_ctx`, `extract_writable_init`, `Pure.MAX_FRC_IN`, and physical/slot budget defaults discharge automatically. |

### Default-Discharged Arguments & Linking Snippet

In `frc_c_codec_stmt` (and single-direction `frc_c_decode_stmt` / `frc_c_encode_stmt`), `hloaded_max_in`, `hpl`, `hentry_sym`, `hphdr_bnd`, `hloaded_driver`, `hloaded_phdr`, `hwritable`, `hmax_in`, `hphys_budget`, and `hslots_budget` all carry `by decide` / `by extract_loaded_ctx` / `by extract_writable_init` defaults:

```lean
open Arm64.Process AtomSep.ObjLink VerifiedLibraries.FrcCli

-- After `elab_static_carve widget from widgetElfBytes using widgetStaticConfig`:
theorem widget_codec_ok : widgetSpec.CodecStmt widgetElfBytes :=
  frc_c_codec_stmt
    widgetSpec widgetElfBytes widgetPl widgetPhdrBytes
    widgetLoadedCtx widgetWritableInit
    (fun onExit => widgetCodecIface onExit widgetPl)
    widgetSpec_covers
    widget_parse_ok
    (frcWorldInit_of_carve (fun hp hl => widget_carve_static hp hl))
    widgetPhdrBytes_length
    widgetPhdrBytes_no_pt_tls
    (fun _ => by dsimp only [widgetCodecIface]; extract_loaded_ctx)
```
