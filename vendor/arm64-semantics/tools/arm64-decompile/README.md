# `arm64-decompile`

Deterministic AArch64-to-`LowIR` decompiler for **ProofLib V2** (`ProofLib.VDec.V2` + `ProofLib.ABI.V2` + `ProofLib.IPM`) and `ProofLib.VDec`.

Reads an extracted `AtomSep.ObjLink` `*Atoms.lean` (+ companion `.bin`) file, automatically infers module paths, GPR + FP/SIMD (`v0..v7`) ABI signatures, callee/indirect call arities, cold/panic blocks, and stack-frame layout (using DWARF/`.elf`/`.o`/`.a`/`*Index.json` plus static inter-procedural and dataflow analysis), lifts functions into `VDec.IR.IRFn`, and emits standalone Lean 4 `*Decomp.lean` modules with kernel-checked `decide +kernel` translation certificates.

**ProofLib V2 guides:** [`ProofLib/VDec/V2/README.md`](../../ProofLib/VDec/V2/README.md) · [`ProofLib/VDec/V2/COOKBOOK.md`](../../ProofLib/VDec/V2/COOKBOOK.md) · [`ProofLib/VDec/V2/AGENT_MEMORY.md`](../../ProofLib/VDec/V2/AGENT_MEMORY.md)

---

## ProofLib V2 Quickstart (Recommended Default)

### 1. Discover & Inspect Atoms (Read-Only, Zero Files Written)

```bash
# List all atoms in *Atoms.lean (or configured targets in decompile.toml) with insn count & ABI summary:
./tools/target/release/arm64-decompile --list \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean

# Inspect one atom: prints inferred entry args/rets (GPR + FP/SIMD), detected callees + ready-to-paste
# `call_sigs`, jump tables, cold/panic blocks + `unreachable_blocks`, and a `v2 = true` [[fn]] stanza:
./tools/target/release/arm64-decompile --inspect \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean \
  --atom widget_process
```

### 2. Declare Out-of-Source V2 Generation in `decompile.toml`

Packages commit a small `Proofs/Build/decompile.toml` and generate `*Decomp.lean` files **out-of-source into `Generated/`** (gitignored, excluded from Proof LOC measurements) during `lake build` (`ensureDecompiles` in `scripts/LakeExports.lean`).

Setting **`v2 = true`** suppresses unused V1 `VDec.Extract.*` emission by default (`emit_pure = false`, `emit_monadic = false`, `emit_high = false`) for compact, fast-elaborating `*Decomp.lean` certificates, and switches `emit_skeleton` / `split_arms` to emit **ProofLib V2** (`CallSpec`, `FnSpecAt`, `v2_start`, `wp_steps`, `liftFn_abiCallOk_decompiled*`):

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v2 = true

[[fn]]
atom = "widget_process"
fn_name = "widgetProcess"
out = "WidgetProcessDecomp.lean"
call_sigs = { "my_libc_memcpy" = [3, 1], "widget_helper" = [2, 1] }

[[fn]]
atom = "format_f64"
fn_name = "formatF64"
out = "FormatF64Decomp.lean"
args = ["x0", "d0"]
ret = ["x0"]
# FP/SIMD callee signatures: `[gpr_args, gpr_rets, v_args, v_rets]` or table `{ args, rets, vargs, vrets, sret }`
call_sigs = { "scale_f64" = [0, 0, 2, 1], "round_f64" = { args = 1, rets = 1, vargs = 1, vrets = 0 } }
unreachable_blocks = [7, 8]

[[fn]]
atom = "big_loop"
fn_name = "bigLoop"
out = "BigLoopDecomp.lean"
max_block_insns = 128
shards = 4
```

Run batch generation (or filter with `--only <atom|fn_name|stem>`), or generate a starter V2 proof skeleton directly:

```bash
./tools/target/release/arm64-decompile \
  --config CaseStudies/<Campaign>/Proofs/Build/decompile.toml

# Generate a ready-to-compile ProofLib V2 proof skeleton for one atom:
./tools/target/release/arm64-decompile --v2 \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean \
  --atom widget_process \
  --out CaseStudies/<Campaign>/Generated/WidgetProcessDecomp.lean \
  --skeleton-out CaseStudies/<Campaign>/Proofs/WidgetProcess.lean
```

Import the generated `*Decomp.lean` **privately** inside your `module`:

```lean
import CaseStudies.<Campaign>.Generated.WidgetProcessDecomp
```

---

## TOML Schema (`decompile.toml`)

- **Top-level defaults** (inherited by every `[[fn]]` entry unless overridden):
  - Paths & mode: `base_dir` (default `"."`, relative to the TOML file's directory), `out_dir` (default `"Generated"`), `atoms`, `mode` (`"fn"` | `"leaf"`), `atom_import`, `dwarf`, `no_dwarf`, `extra_imports`, `open`, `max_block_insns`, `noreturn_syms`.
  - **V2 & skeleton controls**: **`v2`** (default `false`; when `true`, defaults `emit_pure`/`emit_monadic`/`emit_high` to `false` and makes `emit_skeleton` & `split_arms` emit ProofLib V2 proofs), **`emit_skeleton`**, **`skeleton_out`** (relative to `out_dir`).
  - V1 extraction & lens controls: `emit_pure` (omit = auto or `false` when `v2 = true`, `true` = require, `false` = disable), `emit_monadic`, `emit_high`, `typed_calls`, `emit_lenses`, `shared_lenses`, `shared_lenses_namespace`, `layout_json`, `struct_specs`.
  - Scaling: `shards`, `split_arms` (`true` = `<Stem>Arms` next to `out`, `false` = off, or path relative to `out_dir`), `max_arms` (default `8`).
- **Per-target `[[fn]]` fields**:
  - `atom` (required), `out` (optional; defaults to `<UpperCamel(fn_name)>Decomp.lean` under `out_dir`), `fn_name`, `namespace`, `atom_expr`, `entry_offset`.
  - **ABI & FP/SIMD registers**: `args` and `ret` accept GPRs (`x0..x30`, `w0..w30`) and FP/SIMD (`v0..v7`, `d0..d7`, `s0..s7`, `q0..q7`, canonicalized to `VReg 0..7`) as arrays (`["x0", "d0"]`, `[]`) or comma-separated strings (`"x0,d0"`, `""`).
  - **Callee signatures (`call_sigs`)**: accepts either the **map form** `{ "<sym>" = [a, r] | [a, r, va, vr] | { args = ..., rets = ..., vargs = ..., vrets = ..., sret = ... } }` or the legacy string list `["sym:a:r[:va:vr][:sret|:nosret]", ...]`.
  - Additional per-target fields: `indirect_sigs`, `unreachable_blocks` (list of cold/panic block indices lifted to `Term.unreachable`), `noreturn_syms`, `max_callee_stack`, `allocas`, `dwarf_fn`, `names`, `param_structs`, plus any top-level default override (`v2`, `emit_skeleton`, `skeleton_out`, `shards`, `split_arms`, ...).
- **Batch flags**: `--config <path>`, `--base-dir <dir>` (override `base_dir`), `--out-manifest <path>` (write sorted relative output paths for Lake), `--only <atom|fn_name|stem>` (repeatable filter). Unchanged files preserve mtimes (`write_if_changed`) and obsolete shard files are cleaned automatically.

---

## Direct Single-Function CLI

```bash
./tools/target/release/arm64-decompile --v2 \
  --atoms MyPkg/Generated/WidgetAtoms.lean \
  --atom widget \
  --out MyPkg/Generated/WidgetDecomp.lean
```

With `--v2` (and default `--mode fn`), `arm64-decompile` prints a compact inference summary to `stderr` (silence with `-q`) — including **actionable hints** whenever a 0-arg inferred callee has live argument-register writes (suggesting a `call_sigs` override) or when cold panic/abort blocks are detected (suggesting `unreachable_blocks = [...]`) — and automatically infers:
- **`--atom-import`, `--namespace`, & `--open`**: derived from `--atoms`, `--out`, and the `namespace` declared in `*Atoms.lean`.
- **`--args` & `--ret`**: inferred from DWARF (auto-discovered nearby or supplied via `--dwarf <path>`) combined with static upward-exposed liveness and dead-under-void return analysis (`x0..x7`, FP/SIMD `v0..v7`/`d0..d7`/`s0..s7`/`q0..q7`, `x8` `sret`, void, and 2-register `(x0, x1)` returns).
- **`--call-sig` & `--indirect-sig`**: resolved per callee via DWARF → sibling atoms in the same `*Atoms.lean` → built-in C/libc table → caller-site static dataflow (including FP/SIMD `vargs`/`vrets`).
- **`--allocas`**: inferred from escaped `sp`/`x29` addresses (promoting directly-stored escaped buffers from private slots) and refined with DWARF local variable sizes when available.

### Key CLI Flags

- **Discovery & planning**: `--list` (summary table of atoms/configs), `--inspect` (single-atom or filtered-config diagnostics + ready-to-paste `v2 = true` stanza), `--plan [--roots ...] [--emit-toml <path>]` (whole-crate SCC call-graph planner), `--census`.
- **V2 & skeleton controls**: `--v2`, `--emit-skeleton`, `--skeleton-out <path>`, `--split-arms <DIR> [--max-arms N]`, `--bv-oracle`, `--synth-invariants`.
- **Modes & DWARF**: `--mode fn` (default) or `--mode leaf`, `--dwarf <path>` (repeatable; `.elf`/`.o`/`.a`/`*Index.json`), `--no-dwarf`, `--oracle <path>`.
- **ABI & CFG overrides**: `--args x0,d0` (`--args ""` for 0 args), `--ret x0` / `--ret d0` / `--ret x0,x1` (`--ret ""` for void), `--call-sig name:a:r[:va:vr][:sret|:nosret]` / `atom:id_expr:a:r...`, `--indirect-sig <off>:a:r[:sret|:nosret]` / `default:a:r` / `tail:<off>:a` / `tail-default:a`, `--unreachable-block <idx,...>`, `--noreturn-sym <sym>`, `--allocas off:sz,...`, `--max-callee-stack <N>`, `--entry-offset <off>`.
- **Output & V1 extraction controls**: `--fn-name <id>`, `--atom-import <Mod>`, `--namespace <Ns>`, `--extra-import <Mod>`, `--open <Ns>`, `--emit-pure`, `--no-pure`, `--emit-monadic`, `--emit-high`, `--typed-calls`, `--emit-lenses`, `--emit-shared-lenses`, `--shards <N>`, `-q` / `--quiet`.

---

## High-IR & Lens/Codec Passes (V1 Extraction)

When `--emit-high` or `--emit-lenses` / `--emit-shared-lenses` is enabled (typically for V1 `VDec.Extract` or `--prove-equiv` cross-opt transfer), `arm64-decompile` runs five deterministic passes paired with `ProofLib/VDec/High/` (auto-importing only referenced Lean modules):

- **Expression & guard normalization (`src/norm.rs` → `ProofLib.VDec.High.Norm`)**: Fixpoint normalizer over High-IR expressions and branch guards discharged in Lean via `vdec_norm`.
- **Static `.rodata` inlining (`src/rodata_inline.rs` → `ProofLib.VDec.High.Rodata`)**: Inlines relocation-free scalar constants and contiguous indexed lookup tables into `roTableLookup{8,16,32,64}` and `RodataTablesOk`.
- **Counted `Nat`-loop lifting (`src/nat_loops.rs` → `ProofLib.VDec.High.NatLoops`)**: Lowers counted SSA natural loops into `forRange` / `valForLoop` / `valFind` with `whileFuel_eq_forRange_{nat,affine}` bridge lemmas.
- **Contiguous & SIMD store coalescing (`src/coalesce.rs` → `ProofLib.VDec.High.StoreCoalesce`)**: Coalesces scalar/SIMD store runs into ascending byte payloads or 8-byte word-patch windows (`writeRWRegions_coalesce_*`).
- **DWARF5 enum/niche & `[T; N]` array recovery (`src/dwarf_enum.rs` → `ProofLib.VDec.High.EnumLens`)**: Recovers DWARF5 enums, niche ADTs, and fixed `[T; N]` arrays into `CEnumCodec` / `SingleWordNicheCodec` / `ArrayFieldLens` declarations.

## Build & Test

```bash
cargo test --locked --manifest-path tools/Cargo.toml --package arm64-decompile
cargo build --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile
```
