// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic AArch64-to-LowIR decompiler CLI (`arm64-decompile`).

use arm64_decompile::*;

use anyhow::{Context, Result, bail};
use clap::{Parser, ValueEnum};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Mode {
    Leaf,
    Fn,
}

fn parse_usize_auto(s: &str) -> std::result::Result<usize, String> {
    let trimmed = s.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        usize::from_str_radix(hex, 16).map_err(|e| format!("invalid hex offset `{s}`: {e}"))
    } else {
        trimmed
            .parse::<usize>()
            .map_err(|e| format!("invalid offset `{s}`: {e}"))
    }
}

#[derive(Parser, Debug)]
#[command(
    name = "arm64-decompile",
    about = "Deterministic AArch64 CodeAtom -> ProofLib.VDec LowIR decompiler"
)]
struct Cli {
    /// Declarative TOML configuration file (`decompile.toml`) specifying one or more `[[fn]]`
    /// decompilation targets for out-of-source generation into `Generated/`.
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override `base_dir` for `--config` path resolution (defaults to `base_dir` in TOML or the
    /// config file's parent directory).
    #[arg(long)]
    base_dir: Option<PathBuf>,
    /// Write the sorted list of generated output paths (relative to `base_dir`, one per line)
    /// when running with `--config`.
    #[arg(long)]
    out_manifest: Option<PathBuf>,
    /// Filter `--config` targets by `atom`, `fn_name`, or output stem (repeatable).
    #[arg(long)]
    only: Vec<String>,
    /// Lifting mode: `fn` (default: stack frames, spills, allocas, calls, SIMD) or `leaf` (frameless zero-reloc).
    #[arg(long, value_enum, default_value_t = Mode::Fn)]
    mode: Mode,
    /// Path to generated `*Atoms.lean` file.
    #[arg(long)]
    atoms: Option<PathBuf>,
    /// Atom identifier (with or without `Atom` suffix), exported symbol name, or debugName.
    #[arg(long)]
    atom: Option<String>,
    /// Lean import path for the `*Atoms.lean` module (auto-inferred from `--atoms` when omitted).
    #[arg(long)]
    atom_import: Option<String>,
    /// Fully qualified Lean expression for the CodeAtom (default: `<ident>Atom`).
    #[arg(long)]
    atom_expr: Option<String>,
    /// Output Lean namespace (auto-inferred from `--out` when omitted, or `VDec.Decompiled` for stdout).
    #[arg(long)]
    namespace: Option<String>,
    /// Base Lean identifier prefix for emitted defs/theorems (default: atom ident).
    #[arg(long)]
    fn_name: Option<String>,
    /// Comma-separated ABI entry argument registers (e.g. `x0,x1`, or `--args ""` for 0 args).
    /// Auto-inferred from DWARF + static liveness when omitted.
    #[arg(long, num_args = 0..=1, default_missing_value = "")]
    args: Option<String>,
    /// Comma-separated ABI return registers (e.g. `x0`, `x0,x1`, or `--ret ""` / bare `--ret` for void).
    /// Auto-inferred from DWARF + static return analysis when omitted.
    #[arg(long, num_args = 0..=1, default_missing_value = "")]
    ret: Option<String>,
    /// Direct callee ABI override for `--mode fn`: `name:args:rets`, `atom:id_expr:args:rets`,
    /// or `atom:id_expr:sec_off:args:rets` (repeatable). Omitted callees are auto-inferred.
    #[arg(long = "call-sig")]
    call_sigs: Vec<String>,
    /// Indirect call / tail-branch ABI override for `--mode fn`: `<off>:args:rets`,
    /// `default:args:rets`, `tail:<off>:args`, or `tail-default:args` (repeatable).
    /// Omitted indirect call sites are auto-inferred.
    #[arg(long = "indirect-sig")]
    indirect_sigs: Vec<String>,
    /// Extra symbol/atom name to treat as a cold noreturn callee (repeatable).
    #[arg(long = "noreturn-sym")]
    noreturn_syms: Vec<String>,
    /// Non-zero entry byte offset within a merged multi-entry section atom (decimal or `0x...` hex).
    #[arg(long = "entry-offset", value_parser = parse_usize_auto, default_value_t = 0)]
    entry_offset: usize,
    /// Mark a basic block index as cold `Term.unreachable` and prune orphaned successors (repeatable).
    #[arg(long = "unreachable-block", value_delimiter = ',')]
    unreachable_blocks: Vec<usize>,
    /// Optional DWARF ELF/object/archive (`.elf`/`.o`/`.a`) or `*Index.json` sidecar for ABI &
    /// stack-local inference (repeatable). Auto-discovers nearby DWARF sources unless `--no-dwarf` is set.
    #[arg(long = "dwarf")]
    dwarf_paths: Vec<PathBuf>,
    /// Disable automatic discovery of nearby DWARF binaries / `*Index.json` files.
    #[arg(long, default_value_t = false)]
    no_dwarf: bool,
    /// Optional LLVM-22 compiler-oracle sidecar files or directories (`.ll`, `.mir`, `.opt.yaml`,
    /// Clang `-fdump-record-layouts` / `-fdump-vtable-layouts`, or `rustc -C remark=all` logs)
    /// for exact ABI, `sret`, `noreturn`, indirect-call, and pointer-vs-int inference (repeatable).
    #[arg(long = "oracle")]
    oracle_paths: Vec<PathBuf>,
    /// Extra Lean `public import` module(s) for emitted files (repeatable).
    #[arg(long = "extra-import")]
    extra_imports: Vec<String>,
    /// Extra Lean namespace(s) to `open` in emitted files (repeatable).
    #[arg(long = "open")]
    extra_opens: Vec<String>,
    /// Maximum callee stack requirement in bytes (16-byte aligned, `--mode fn`).
    #[arg(long, default_value_t = 0)]
    max_callee_stack: usize,
    /// Optional explicit escaped allocas `off:sz,off:sz,...` relative to frame bottom (`--mode fn`).
    /// Auto-inferred from escaped SP offsets (+ DWARF local sizes when available) when omitted.
    #[arg(long, default_value = "")]
    allocas: String,
    /// Maximum instructions per basic block before inserting synthetic NZCV-dead fallthrough
    /// splits (`--mode fn`; `0` disables synthetic splitting).
    #[arg(long, default_value_t = 64)]
    max_block_insns: usize,
    /// Enable ProofLib V2 mode: suppress unused V1 `VDec.Extract.*` emission by default (unless
    /// explicitly opted in with `--emit-pure`/`--emit-monadic`/`--emit-high`), emit ProofLib V2
    /// proof skeletons (`--emit-skeleton`), and emit V2 `wpBlock` arm splits (`--split-arms`).
    #[arg(long, default_value_t = false)]
    v2: bool,
    /// Read-only listing of atoms in `--atoms <file>` (or configured targets in `--config <toml>`)
    /// with instruction count and quick ABI summary.
    #[arg(long, default_value_t = false)]
    list: bool,
    /// Read-only inspection of one atom (`--atoms <file> --atom <sym>`) or `--config <toml> [--only ...]`:
    /// prints frame/alloca/ABI/callee/unreachable-block diagnostics and a ready-to-paste `[[fn]]` stanza.
    #[arg(long, default_value_t = false)]
    inspect: bool,
    /// Require emitting a shallow Lean 4 `VDec.Extract` view (`<fn>Pure*`/`<fn>PureFuel*`);
    /// errors if the function is ineligible (`--mode fn`). By default, pure/state extraction is
    /// emitted automatically whenever the function is eligible.
    #[arg(long, default_value_t = false, conflicts_with = "no_pure")]
    emit_pure: bool,
    /// Disable automatic `VDec.Extract` shallow Lean emission even when the function is eligible.
    #[arg(long, default_value_t = false, conflicts_with = "emit_pure")]
    no_pure: bool,
    /// Emit a readable shallow Lean 4 monadic `MProg` view (`<fn>MonadicBlk*`/`<fn>Monadic` or
    /// fuel-indexed `<fn>MonadicFuelBlk*`/`<fn>MonadicFuel`) plus O(N) translation-validation
    /// theorems for functions with escaped stack `allocas` and/or calls (`--mode fn`).
    #[arg(long, default_value_t = false)]
    emit_monadic: bool,
    /// Emit a high-level fused Lean 4 view (`<fn>High` / `<fn>HighFuel` + structured
    /// `VDec.High.whileFuel` loops + `<fn>High_eq_pure` on pure/state functions, or unified
    /// `<fn>MonadicHigh` / `<fn>MonadicHighFuel` + `<fn>MonadicHigh_eq` layered above
    /// `--emit-monadic` for functions with calls, tail calls, allocas, or `undef64`) (`--mode fn`).
    #[arg(long, default_value_t = false)]
    emit_high: bool,
    /// Emit clean typed `VDec.Extract.doCall{0,1,2}` calls and `<fn>MonadicHigh_eval_refines`
    /// (`MProgTypedRefines`) without `ops.drop` fallback arms on `MonadicHigh` blocks (`--mode fn`;
    /// implies `--emit-high` when combined with `--emit-monadic`).
    #[arg(long, default_value_t = false)]
    typed_calls: bool,
    /// Emit typed `structure`, `VDec.High.FieldLens`, pairwise disjointness lemmas, and
    /// `VDec.High.StructCodec` declarations for known struct layouts (`--mode fn`).
    #[arg(long, default_value_t = false)]
    emit_lenses: bool,
    /// Emit a ready-to-compile Lean 4 proof skeleton module (`--mode fn`).
    #[arg(long, default_value_t = false)]
    emit_skeleton: bool,
    /// Write the generated Lean 4 proof skeleton module to `<PATH>` (implies `--emit-skeleton`).
    #[arg(long)]
    skeleton_out: Option<PathBuf>,
    /// Partition a large switch/dispatcher CFG into parallel-provable Lean 4 `module` arm
    /// scaffolds (`Common.lean`, `Arm0.lean`..`ArmK.lean`, `Dispatch.lean`) under `<DIR>`.
    #[arg(long)]
    split_arms: Option<PathBuf>,
    /// Maximum number of parallel arm modules emitted by `--split-arms` (default: 8).
    #[arg(long, default_value_t = arm_split::DEFAULT_MAX_ARMS)]
    max_arms: usize,
    /// Emit `bv_oracle` placeholders (`import ProofLib.BV.SmtOracle`) and the 2-step
    /// `lean-ide check` / `bv-smt bv-discharge --vdec --workers 4 --apply` workflow header
    /// in generated proof skeletons (`--mode fn`, requires `--emit-skeleton` or `--skeleton-out`).
    #[arg(long, default_value_t = false)]
    bv_oracle: bool,
    /// Run concrete `IrFn` trace mining + Z3 Houdini loop-invariant synthesis (`--mode fn`).
    /// When combined with `--emit-skeleton` / `--skeleton-out`, injects surviving Z3-inductive
    /// invariants and termination measures into the emitted proof skeleton; when passed standalone
    /// (without `--out` / `--emit-skeleton`), prints the Markdown synthesis report.
    #[arg(long, default_value_t = false)]
    synth_invariants: bool,
    /// Write machine-readable JSON loop-invariant synthesis report to `<PATH>`
    /// (implies `--synth-invariants`).
    #[arg(long)]
    synth_json: Option<PathBuf>,
    /// Disable Z3 Houdini pre-filtering in `--synth-invariants` (trace-only mode).
    #[arg(long, default_value_t = false)]
    no_z3: bool,
    /// Function symbol / source name to match inside `--dwarf` (default: atom debugName / ident).
    #[arg(long)]
    dwarf_fn: Option<String>,
    /// Comma-separated parameter binder names overriding DWARF (e.g. `ptr,len`).
    #[arg(long)]
    names: Option<String>,
    /// Path to a `spec-oracle` `LayoutProbeReport` JSON file for struct layouts.
    #[arg(long)]
    layout_json: Option<PathBuf>,
    /// Lightweight inline struct layout spec: `StructName:field1@0:u32,field2@4:u64` (repeatable).
    #[arg(long = "struct-spec")]
    struct_specs: Vec<String>,
    /// Associate parameter index with a struct layout for `--emit-high` lens rewrites:
    /// `<paramIdx>:<StructName>` (repeatable).
    #[arg(long = "param-struct")]
    param_structs: Vec<String>,
    /// Number of parallel per-block shard modules (`--mode fn`, requires `--out`).
    /// `1` emits a single standalone file; `N >= 2` writes `<stem>/{Meta,Shard0..Shard{K-1}}.lean`
    /// plus `<out>` so Lake builds shards in parallel with bounded per-process RSS.
    #[arg(long, default_value_t = 1)]
    shards: usize,
    /// Output `.lean` file path (stdout if omitted).
    #[arg(long)]
    out: Option<PathBuf>,
    /// Suppress the stderr auto-inference summary.
    #[arg(short = 'q', long, default_value_t = false)]
    quiet: bool,
    /// Run deterministic multi-suite Wave 4 census (Gates G0, G2, G4, G6) and emit Markdown.
    #[arg(long, default_value_t = false)]
    census: bool,
    /// `*Atoms.lean` suite path(s) to analyze in `--census` mode (repeatable).
    #[arg(long = "census-atoms")]
    census_atoms: Vec<PathBuf>,
    /// Include the built-in 9 production `*Atoms.lean` suites in `--census` mode.
    #[arg(long, default_value_t = false)]
    census_default: bool,
    /// Emit detailed Gate G2 atom list and full pure/RO/RW caller list in `--census` mode.
    #[arg(long, default_value_t = false)]
    census_detail: bool,
    /// Run automated cross-optimization / source-to-binary equivalence analysis and emit a
    /// zero-TCB Lean 4 transfer certificate (`*Equiv.lean`) via `ProofLib.VDec.Transfer.AutoEquiv`.
    #[arg(long, default_value_t = false)]
    prove_equiv: bool,
    /// Path to source / reference `*Atoms.lean` file for `--prove-equiv` (defaults to `--atoms`).
    #[arg(long)]
    src_atoms: Option<PathBuf>,
    /// Source / reference atom identifier, exported symbol name, or debugName for `--prove-equiv`.
    #[arg(long)]
    src_atom: Option<String>,
    /// Lean import path for `--src-atoms` (auto-inferred when omitted).
    #[arg(long)]
    src_import: Option<String>,
    /// Lean import path for the source decompiled module (`*Decomp`) in `--prove-equiv`.
    #[arg(long)]
    src_decomp_import: Option<String>,
    /// Lean import path for the target binary decompiled module (`*Decomp`) in `--prove-equiv`.
    #[arg(long)]
    bin_decomp_import: Option<String>,
    /// Override source Lean identifier prefix (`<src_fn>Pure`/`<src_fn>Monadic`) in `--prove-equiv`.
    #[arg(long)]
    src_fn_name: Option<String>,
    /// Override binary Lean identifier prefix (`<bin_fn>Pure`/`<bin_fn>Monadic`) in `--prove-equiv`.
    #[arg(long)]
    bin_fn_name: Option<String>,
    /// Run off-kernel Z3 SMT-LIB2 equivalence pre-check before emitting a `--prove-equiv` certificate.
    #[arg(long, default_value_t = false)]
    z3_check: bool,
    /// Run whole-crate SCC call-graph planner, interprocedural region/stack summary inference,
    /// and monomorphized clone clustering on `--atoms`. Emits Markdown to `--out` (or stdout).
    #[arg(long, default_value_t = false)]
    plan: bool,
    /// Entry root symbols/atoms for dead/cold reachability pruning in `--plan` (repeatable or comma-separated).
    #[arg(long, value_delimiter = ',')]
    roots: Vec<String>,
    /// Write machine-readable JSON schedule in `--plan` mode.
    #[arg(long)]
    plan_json: Option<PathBuf>,
    /// Write ready-to-run declarative `decompile.toml` in `--plan` mode.
    #[arg(long)]
    emit_toml: Option<PathBuf>,
    /// Filename (relative to `out_dir`) for shared crate-level lenses in `--emit-toml`
    /// (default: `<CrateStem>Lenses.lean` whenever `plan.shared_structs` is non-empty).
    #[arg(long)]
    shared_lenses: Option<String>,
    /// Emit standalone crate-level shared struct lenses module to `--out` (or stdout) from
    /// `--dwarf` / auto-discovered DWARF / `--layout-json` / `--struct-spec`.
    #[arg(long, default_value_t = false)]
    emit_shared_lenses: bool,
    /// Optional shared crate lenses Lean module import for single-atom `--emit-skeleton` / `--emit-high`.
    #[arg(long)]
    shared_lenses_import: Option<String>,
    /// Optional Lean namespace opened for `--shared-lenses-import` when it differs from the module path.
    #[arg(long)]
    shared_lenses_namespace: Option<String>,
}

fn parse_u64_or_hex(s: &str) -> Result<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn parse_call_sigs(raw: &[String]) -> Result<Vec<fn_lift::CallSig>> {
    let parse_sret_flag = |flag: &str| -> Option<bool> {
        match flag.trim() {
            "sret" => Some(true),
            "nosret" => Some(false),
            _ => None,
        }
    };
    let mut out = Vec::with_capacity(raw.len());
    for (idx, s) in raw.iter().enumerate() {
        let mut parts: Vec<&str> = s.split(':').collect();
        let sret_override = if let Some(last) = parts.last().copied() {
            if let Some(flag) = parse_sret_flag(last) {
                parts.pop();
                Some(flag)
            } else {
                None
            }
        } else {
            None
        };
        let (target, arg_str, ret_str, varg_str, vret_str) = match parts.as_slice() {
            ["atom", id_expr, args, rets] => (
                atoms::TargetRef::Atom {
                    id_expr: id_expr.trim().to_string(),
                    sec_off: 0,
                },
                args.trim(),
                rets.trim(),
                "0",
                "0",
            ),
            ["atom", id_expr, sec_off, args, rets] => (
                atoms::TargetRef::Atom {
                    id_expr: id_expr.trim().to_string(),
                    sec_off: parse_u64_or_hex(sec_off.trim())
                        .with_context(|| format!("invalid sec_off in --call-sig `{}`", s))?,
                },
                args.trim(),
                rets.trim(),
                "0",
                "0",
            ),
            ["atom", id_expr, args, rets, vargs, vrets] => (
                atoms::TargetRef::Atom {
                    id_expr: id_expr.trim().to_string(),
                    sec_off: 0,
                },
                args.trim(),
                rets.trim(),
                vargs.trim(),
                vrets.trim(),
            ),
            ["atom", id_expr, sec_off, args, rets, vargs, vrets] => (
                atoms::TargetRef::Atom {
                    id_expr: id_expr.trim().to_string(),
                    sec_off: parse_u64_or_hex(sec_off.trim())
                        .with_context(|| format!("invalid sec_off in --call-sig `{}`", s))?,
                },
                args.trim(),
                rets.trim(),
                vargs.trim(),
                vrets.trim(),
            ),
            [name, args, rets] => (
                atoms::TargetRef::Sym {
                    name: name.trim().to_string(),
                    weak: false,
                },
                args.trim(),
                rets.trim(),
                "0",
                "0",
            ),
            [name, args, rets, vargs, vrets] => (
                atoms::TargetRef::Sym {
                    name: name.trim().to_string(),
                    weak: false,
                },
                args.trim(),
                rets.trim(),
                vargs.trim(),
                vrets.trim(),
            ),
            _ => bail!(
                "invalid --call-sig `{}` (expected name:args:rets[:vargs:vrets][:sret|:nosret], atom:id_expr:args:rets[:vargs:vrets][:sret|:nosret], or atom:id_expr:sec_off:args:rets[:vargs:vrets][:sret|:nosret])",
                s
            ),
        };
        let arg_count: usize = arg_str
            .parse()
            .with_context(|| format!("invalid arg count in --call-sig `{}`", s))?;
        let ret_count: usize = ret_str
            .parse()
            .with_context(|| format!("invalid ret count in --call-sig `{}`", s))?;
        let varg_count: usize = varg_str
            .parse()
            .with_context(|| format!("invalid varg count in --call-sig `{}`", s))?;
        let vret_count: usize = vret_str
            .parse()
            .with_context(|| format!("invalid vret count in --call-sig `{}`", s))?;
        if arg_count > 8 || ret_count > 2 || varg_count > 8 || vret_count > 8 {
            bail!(
                "--call-sig `{}` out of AAPCS64 range (args<=8, rets<=2, vargs<=8, vrets<=8)",
                s
            );
        }
        out.push(fn_lift::CallSig {
            sym_id: idx,
            target,
            arg_count,
            ret_count,
            varg_count,
            vret_count,
            uses_sret: sret_override.unwrap_or(false),
            sret_override,
        });
    }
    Ok(out)
}

fn parse_indirect_sigs(raw: &[String]) -> Result<fn_lift::IndirectSigs> {
    let mut cfg = fn_lift::IndirectSigs::default();
    for s in raw {
        let parts: Vec<&str> = s.split(':').collect();
        match parts.as_slice() {
            ["default", args, rets] | ["default", args, rets, _] => {
                let sret_override = if parts.len() == 4 {
                    match parts[3].trim() {
                        "sret" => Some(true),
                        "nosret" => Some(false),
                        other => bail!(
                            "invalid sret tag `{}` in --indirect-sig `{}` (expected `sret` or `nosret`)",
                            other,
                            s
                        ),
                    }
                } else {
                    None
                };
                let arg_count: usize = args
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid arg count in --indirect-sig `{}`", s))?;
                let ret_count: usize = rets
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid ret count in --indirect-sig `{}`", s))?;
                if arg_count > 8 || ret_count > 2 {
                    bail!(
                        "--indirect-sig `{}` out of AAPCS64 range (args<=8, rets<=2)",
                        s
                    );
                }
                if cfg.blr_default.replace((arg_count, ret_count)).is_some() {
                    bail!("duplicate default --indirect-sig `{}`", s);
                }
                cfg.blr_default_sret = sret_override;
            }
            ["tail-default", args] => {
                let arg_count: usize = args
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid arg count in --indirect-sig `{}`", s))?;
                if arg_count > 8 {
                    bail!("--indirect-sig `{}` out of AAPCS64 range (args<=8)", s);
                }
                if cfg.tail_br_default.replace(arg_count).is_some() {
                    bail!("duplicate tail-default --indirect-sig `{}`", s);
                }
            }
            ["tail", off_str, args] => {
                let off_u64 = parse_u64_or_hex(off_str.trim())
                    .with_context(|| format!("invalid offset in --indirect-sig `{}`", s))?;
                let off = usize::try_from(off_u64)
                    .with_context(|| format!("offset overflow in --indirect-sig `{}`", s))?;
                if off % 4 != 0 {
                    bail!("--indirect-sig `{}` offset +{:#x} is not 4-byte aligned", s, off);
                }
                let arg_count: usize = args
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid arg count in --indirect-sig `{}`", s))?;
                if arg_count > 8 {
                    bail!("--indirect-sig `{}` out of AAPCS64 range (args<=8)", s);
                }
                if cfg.tail_br_by_off.insert(off, arg_count).is_some() {
                    bail!("duplicate tail --indirect-sig for offset +{:#x}", off);
                }
            }
            [off_str, args, rets] | [off_str, args, rets, _] => {
                let sret_override = if parts.len() == 4 {
                    match parts[3].trim() {
                        "sret" => Some(true),
                        "nosret" => Some(false),
                        other => bail!(
                            "invalid sret tag `{}` in --indirect-sig `{}` (expected `sret` or `nosret`)",
                            other,
                            s
                        ),
                    }
                } else {
                    None
                };
                let off_u64 = parse_u64_or_hex(off_str.trim())
                    .with_context(|| format!("invalid offset in --indirect-sig `{}`", s))?;
                let off = usize::try_from(off_u64)
                    .with_context(|| format!("offset overflow in --indirect-sig `{}`", s))?;
                if off % 4 != 0 {
                    bail!("--indirect-sig `{}` offset +{:#x} is not 4-byte aligned", s, off);
                }
                let arg_count: usize = args
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid arg count in --indirect-sig `{}`", s))?;
                let ret_count: usize = rets
                    .trim()
                    .parse()
                    .with_context(|| format!("invalid ret count in --indirect-sig `{}`", s))?;
                if arg_count > 8 || ret_count > 2 {
                    bail!(
                        "--indirect-sig `{}` out of AAPCS64 range (args<=8, rets<=2)",
                        s
                    );
                }
                if cfg.blr_by_off.insert(off, (arg_count, ret_count)).is_some() {
                    bail!("duplicate --indirect-sig for offset +{:#x}", off);
                }
                if let Some(flag) = sret_override {
                    cfg.blr_sret_by_off.insert(off, flag);
                }
            }
            _ => bail!(
                "invalid --indirect-sig `{}` (expected <off>:args:rets[:sret|:nosret], default:args:rets[:sret|:nosret], tail:<off>:args, or tail-default:args)",
                s
            ),
        }
    }
    Ok(cfg)
}

fn parse_allocas(s: &str) -> Result<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        let parts: Vec<&str> = t.split(':').collect();
        if parts.len() != 2 {
            bail!("invalid --allocas entry `{}` (expected off:sz)", t);
        }
        let off: usize = parts[0].trim().parse()?;
        let sz: usize = parts[1].trim().parse()?;
        out.push((off, sz));
    }
    Ok(out)
}

fn parse_reg_list(s: &str) -> Result<config::ParsedRegList> {
    config::parse_reg_list(s)
}

#[derive(Default)]
struct BatchCache {
    atoms: BTreeMap<
        PathBuf,
        (
            Vec<atoms::ParsedCodeAtom>,
            BTreeMap<String, String>,
            atoms::RodataStore,
        ),
    >,
    dwarfs: BTreeMap<(PathBuf, Vec<PathBuf>, bool), dwarf::DwarfIndex>,
    oracles: BTreeMap<Vec<PathBuf>, llvm_oracle::OracleIndex>,
}

impl BatchCache {
    fn load_atoms(
        &mut self,
        atoms_path: &std::path::Path,
    ) -> Result<&(
        Vec<atoms::ParsedCodeAtom>,
        BTreeMap<String, String>,
        atoms::RodataStore,
    )> {
        let key = config::normalize_path(atoms_path);
        if !self.atoms.contains_key(&key) {
            let atoms_src = fs::read_to_string(atoms_path)
                .with_context(|| format!("failed to read `{}`", atoms_path.display()))?;
            let parsed = atoms::parse_atoms_str(&atoms_src)?;
            let data_atoms = atoms::parse_data_atoms_str(&atoms_src)?;
            let export_offsets = atoms::parse_export_offsets(&atoms_src);
            let export_map = atoms::parse_export_sym_map(&atoms_src);
            let lean_dir = atoms_path
                .parent()
                .unwrap_or_else(|| std::path::Path::new("."));
            let rodata = atoms::RodataStore::from_parsed(&data_atoms, &export_offsets, lean_dir);
            self.atoms
                .insert(key.clone(), (parsed, export_map, rodata));
        }
        Ok(self.atoms.get(&key).unwrap())
    }

    fn load_dwarf(
        &mut self,
        atoms_path: &std::path::Path,
        dwarf_paths: &[PathBuf],
        no_dwarf: bool,
    ) -> Result<&dwarf::DwarfIndex> {
        let key = (
            config::normalize_path(atoms_path),
            dwarf_paths
                .iter()
                .map(|p| config::normalize_path(p))
                .collect(),
            no_dwarf,
        );
        if !self.dwarfs.contains_key(&key) {
            let mut idx = dwarf::DwarfIndex::default();
            if !dwarf_paths.is_empty() {
                for p in dwarf_paths {
                    let part = dwarf::DwarfIndex::load_path(p)?;
                    idx.merge(part);
                }
            } else if !no_dwarf {
                for p in dwarf::discover_dwarf_sources(atoms_path) {
                    if let Ok(part) = dwarf::DwarfIndex::load_path(&p) {
                        idx.merge(part);
                    }
                }
            }
            self.dwarfs.insert(key.clone(), idx);
        }
        Ok(self.dwarfs.get(&key).unwrap())
    }

    fn load_oracle(
        &mut self,
        atoms_path: &std::path::Path,
        oracle_paths: &[PathBuf],
    ) -> Result<&llvm_oracle::OracleIndex> {
        let effective: Vec<PathBuf> = if oracle_paths.is_empty() {
            llvm_oracle::discover_oracle_sources(atoms_path)
        } else {
            oracle_paths.to_vec()
        };
        let key: Vec<PathBuf> = effective.iter().map(|p| config::normalize_path(p)).collect();
        if !self.oracles.contains_key(&key) {
            let idx = if effective.is_empty() {
                llvm_oracle::OracleIndex::default()
            } else {
                llvm_oracle::OracleIndex::load_paths(&effective)?
            };
            self.oracles.insert(key.clone(), idx);
        }
        Ok(self.oracles.get(&key).unwrap())
    }
}

fn target_matches_only(t: &config::ResolvedTarget, only: &[String]) -> bool {
    if only.is_empty() {
        return true;
    }
    let out_stem = t
        .out
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    only.iter().any(|f| {
        f == &t.atom
            || t.fn_name.as_deref() == Some(f.as_str())
            || f == out_stem
    })
}

fn target_to_cli(
    t: config::ResolvedTarget,
    shared_lenses: Option<&config::ResolvedSharedLenses>,
    oracle_paths: &[PathBuf],
    cli_noreturn_syms: &[String],
    cli_v2: bool,
    quiet: bool,
) -> Cli {
    let mut noreturn_syms = t.noreturn_syms;
    for sym in cli_noreturn_syms {
        if !noreturn_syms.iter().any(|x| x == sym) {
            noreturn_syms.push(sym.clone());
        }
    }
    let mut dwarf_paths = t.dwarf_paths;
    let mut struct_specs = t.struct_specs;
    let mut layout_json = t.layout_json;
    let mut shared_lenses_import = None;
    let mut shared_lenses_namespace = None;
    if let Some(sl) = shared_lenses {
        shared_lenses_import = Some(sl.import_path.clone());
        shared_lenses_namespace = Some(sl.namespace.clone());
        for dp in &sl.dwarf {
            if !dwarf_paths.iter().any(|x| x == dp) {
                dwarf_paths.push(dp.clone());
            }
        }
        for sp in &sl.struct_specs {
            if !struct_specs.iter().any(|x| x == sp) {
                struct_specs.push(sp.clone());
            }
        }
        if layout_json.is_none() {
            layout_json = sl.layout_json.clone();
        }
    }
    Cli {
        config: None,
        base_dir: None,
        out_manifest: None,
        only: Vec::new(),
        mode: match t.mode {
            config::ConfigMode::Leaf => Mode::Leaf,
            config::ConfigMode::Fn => Mode::Fn,
        },
        atoms: Some(t.atoms),
        atom: Some(t.atom),
        atom_import: t.atom_import,
        atom_expr: t.atom_expr,
        namespace: t.namespace,
        fn_name: t.fn_name,
        args: t.args,
        ret: t.ret,
        call_sigs: t.call_sigs,
        indirect_sigs: t.indirect_sigs,
        noreturn_syms,
        entry_offset: t.entry_offset,
        unreachable_blocks: t.unreachable_blocks,
        dwarf_paths,
        no_dwarf: t.no_dwarf,
        oracle_paths: oracle_paths.to_vec(),
        extra_imports: t.extra_imports,
        extra_opens: t.extra_opens,
        max_callee_stack: t.max_callee_stack,
        allocas: t.allocas,
        max_block_insns: t.max_block_insns,
        v2: t.v2 || cli_v2,
        list: false,
        inspect: false,
        emit_pure: t.pure_policy == config::PurePolicy::Require,
        no_pure: t.pure_policy == config::PurePolicy::Disable,
        emit_monadic: t.emit_monadic,
        emit_high: t.emit_high,
        typed_calls: t.typed_calls,
        emit_lenses: t.emit_lenses,
        emit_skeleton: t.emit_skeleton,
        skeleton_out: t.skeleton_out,
        split_arms: t.split_arms,
        max_arms: t.max_arms,
        bv_oracle: false,
        synth_invariants: false,
        synth_json: None,
        no_z3: false,
        dwarf_fn: t.dwarf_fn,
        names: t.names,
        layout_json,
        struct_specs,
        param_structs: t.param_structs,
        shards: t.shards,
        out: Some(t.out),
        quiet,
        census: false,
        census_atoms: Vec::new(),
        census_default: false,
        census_detail: false,
        prove_equiv: false,
        src_atoms: None,
        src_atom: None,
        src_import: None,
        src_decomp_import: None,
        bin_decomp_import: None,
        src_fn_name: None,
        bin_fn_name: None,
        z3_check: false,
        plan: false,
        roots: Vec::new(),
        plan_json: None,
        emit_toml: None,
        shared_lenses: None,
        emit_shared_lenses: false,
        shared_lenses_import,
        shared_lenses_namespace,
    }
}

fn equiv_target_matches_only(e: &config::ResolvedEquivTarget, only: &[String]) -> bool {
    if only.is_empty() {
        return true;
    }
    let out_stem = e
        .out
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    only.iter().any(|f| {
        f == &e.src_atom
            || f == &e.bin_atom
            || e.cert_name.as_deref() == Some(f.as_str())
            || e.bin_fn_name.as_deref() == Some(f.as_str())
            || f == out_stem
    })
}

fn equiv_target_to_cli(
    e: config::ResolvedEquivTarget,
    oracle_paths: &[PathBuf],
    cli_noreturn_syms: &[String],
    quiet: bool,
) -> Cli {
    let mut noreturn_syms = e.noreturn_syms;
    for sym in cli_noreturn_syms {
        if !noreturn_syms.iter().any(|x| x == sym) {
            noreturn_syms.push(sym.clone());
        }
    }
    Cli {
        config: None,
        base_dir: None,
        out_manifest: None,
        only: Vec::new(),
        mode: Mode::Fn,
        atoms: Some(e.bin_atoms),
        atom: Some(e.bin_atom),
        atom_import: None,
        atom_expr: None,
        namespace: e.namespace,
        fn_name: e.cert_name,
        args: None,
        ret: None,
        call_sigs: Vec::new(),
        indirect_sigs: Vec::new(),
        noreturn_syms,
        entry_offset: 0,
        unreachable_blocks: Vec::new(),
        dwarf_paths: e.dwarf_paths,
        no_dwarf: e.no_dwarf,
        oracle_paths: oracle_paths.to_vec(),
        extra_imports: e.extra_imports,
        extra_opens: e.extra_opens,
        max_callee_stack: 0,
        allocas: String::new(),
        max_block_insns: e.max_block_insns,
        v2: false,
        list: false,
        inspect: false,
        emit_pure: false,
        no_pure: false,
        emit_monadic: false,
        emit_high: false,
        typed_calls: false,
        emit_lenses: false,
        emit_skeleton: false,
        skeleton_out: None,
        split_arms: None,
        max_arms: arm_split::DEFAULT_MAX_ARMS,
        bv_oracle: false,
        synth_invariants: false,
        synth_json: None,
        no_z3: false,
        dwarf_fn: None,
        names: None,
        layout_json: None,
        struct_specs: Vec::new(),
        param_structs: Vec::new(),
        shards: 1,
        out: Some(e.out),
        quiet,
        census: false,
        census_atoms: Vec::new(),
        census_default: false,
        census_detail: false,
        prove_equiv: true,
        src_atoms: Some(e.src_atoms),
        src_atom: Some(e.src_atom),
        src_import: None,
        src_decomp_import: e.src_decomp_import,
        bin_decomp_import: e.bin_decomp_import,
        src_fn_name: e.src_fn_name,
        bin_fn_name: e.bin_fn_name,
        z3_check: e.z3_check,
        plan: false,
        roots: Vec::new(),
        plan_json: None,
        emit_toml: None,
        shared_lenses: None,
        emit_shared_lenses: false,
        shared_lenses_import: None,
        shared_lenses_namespace: None,
    }
}

fn main() -> Result<()> {
    run(Cli::parse())
}

fn rel_path_from(base_dir: &std::path::Path, target: &std::path::Path) -> PathBuf {
    let norm_base = config::normalize_path(base_dir);
    let norm_target = config::normalize_path(target);
    let (b_abs, t_abs) = match (norm_base.is_absolute(), norm_target.is_absolute()) {
        (true, true) | (false, false) => (norm_base, norm_target),
        _ => {
            let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
            (
                if norm_base.is_absolute() {
                    norm_base
                } else {
                    config::normalize_path(&cwd.join(&norm_base))
                },
                if norm_target.is_absolute() {
                    norm_target
                } else {
                    config::normalize_path(&cwd.join(&norm_target))
                },
            )
        }
    };
    let b_comps: Vec<_> = b_abs.components().collect();
    let t_comps: Vec<_> = t_abs.components().collect();
    let mut common = 0usize;
    while common < b_comps.len() && common < t_comps.len() && b_comps[common] == t_comps[common] {
        common += 1;
    }
    if common == 0 && b_abs.is_absolute() {
        return t_abs;
    }
    let mut rel = PathBuf::new();
    for _ in common..b_comps.len() {
        rel.push("..");
    }
    for comp in &t_comps[common..] {
        rel.push(comp.as_os_str());
    }
    if rel.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        rel
    }
}

fn escape_toml_basic(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn inject_toml_top_level_options(toml_src: &str, extra_lines: &[String]) -> String {
    if extra_lines.is_empty() {
        return toml_src.to_string();
    }
    let block = format!("{}\n", extra_lines.join("\n"));
    if let Some(pos) = toml_src.find("\n# Wave ") {
        let mut out = String::with_capacity(toml_src.len() + block.len());
        out.push_str(&toml_src[..=pos]);
        out.push_str(&block);
        out.push_str(&toml_src[pos + 1..]);
        out
    } else if let Some(pos) = toml_src.find("\n[[") {
        let mut out = String::with_capacity(toml_src.len() + block.len());
        out.push_str(&toml_src[..=pos]);
        out.push_str(&block);
        out.push_str(&toml_src[pos + 1..]);
        out
    } else {
        format!("{}{}", toml_src, block)
    }
}

fn load_crate_shared_lenses_hints(
    dwarf_paths: &[PathBuf],
    auto_dwarf_paths: &[PathBuf],
    layout_json_path: Option<&std::path::Path>,
    struct_specs: &[String],
    quiet: bool,
) -> Result<dwarf_hints::DwarfHints> {
    let mut hints = dwarf_hints::DwarfHints::default();
    let explicit_refs: Vec<&std::path::Path> = dwarf_paths.iter().map(PathBuf::as_path).collect();
    let auto_refs: Vec<&std::path::Path> = auto_dwarf_paths.iter().map(PathBuf::as_path).collect();
    if !explicit_refs.is_empty() || !auto_refs.is_empty() {
        let (obj, warnings) =
            dwarf_hints::load_dwarf_object_from_sources(&explicit_refs, &auto_refs)?;
        if !quiet {
            for w in warnings {
                eprintln!("  warning: {}", w);
            }
        }
        for layout in obj.layouts.values() {
            if layout.kind == "union" {
                continue;
            }
            if let Some(sh) = dwarf_hints::dwarf_layout_to_struct_hint(layout, &obj.layouts) {
                hints.structs.entry(sh.name.clone()).or_insert(sh);
            }
        }
    }
    if layout_json_path.is_some() || !struct_specs.is_empty() {
        let (overrides, _) =
            dwarf_hints::resolve_hints_with_warnings(&dwarf_hints::HintInputs {
                dwarf_path: None,
                dwarf_paths: &[],
                auto_dwarf_paths: &[],
                dwarf_fn: None,
                fn_candidates: Vec::new(),
                names_override: None,
                layout_json_path,
                struct_specs,
                param_structs: &[],
            })?;
        for (k, v) in overrides.structs {
            hints.structs.insert(k, v);
        }
    }
    Ok(hints)
}

fn infer_crate_label(primary_path: Option<&std::path::Path>, fallback: &str) -> String {
    if let Some(p) = primary_path {
        if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
            let trimmed = stem
                .strip_suffix("Lenses")
                .or_else(|| stem.strip_suffix("Atoms"))
                .unwrap_or(stem);
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    fallback.to_string()
}

fn run_config_batch(cli: &Cli, cfg_path: &std::path::Path) -> Result<()> {
    let batch = config::load_config(cfg_path, cli.base_dir.as_deref())?;
    let mut cache = BatchCache::default();
    let mut all_outputs: Vec<PathBuf> = Vec::new();
    let mut matched = 0usize;

    if let Some(sl) = batch.shared_lenses.as_ref() {
        let sl_stem = sl.out.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        let sl_selected = cli.only.is_empty() || cli.only.iter().any(|f| f == sl_stem);
        if sl_selected {
            let mut auto_dwarf_paths: Vec<PathBuf> = Vec::new();
            if !sl.no_dwarf {
                let mut atom_sources: Vec<&std::path::Path> = Vec::new();
                for t in &batch.targets {
                    if !atom_sources.contains(&t.atoms.as_path()) {
                        atom_sources.push(t.atoms.as_path());
                    }
                }
                for e in &batch.equiv_targets {
                    if !atom_sources.contains(&e.bin_atoms.as_path()) {
                        atom_sources.push(e.bin_atoms.as_path());
                    }
                }
                if atom_sources.is_empty() {
                    atom_sources.push(sl.out.as_path());
                }
                for src in atom_sources {
                    for p in dwarf::discover_dwarf_sources(src) {
                        if !sl.dwarf.contains(&p) && !auto_dwarf_paths.contains(&p) {
                            auto_dwarf_paths.push(p);
                        }
                    }
                }
            }
            let sl_hints = load_crate_shared_lenses_hints(
                &sl.dwarf,
                &auto_dwarf_paths,
                sl.layout_json.as_deref(),
                &sl.struct_specs,
                cli.quiet,
            )?;
            let crate_label = infer_crate_label(Some(&sl.out), &sl.namespace);
            let sl_cfg = lens_emit::SharedLensesConfig {
                namespace: &sl.namespace,
                crate_label: &crate_label,
                extra_imports: &sl.extra_imports,
            };
            let sl_src = lens_emit::emit_shared_lenses_module(&sl_cfg, &sl_hints);
            config::write_if_changed(&sl.out, &sl_src).with_context(|| {
                format!(
                    "failed to write shared lenses module `{}` from `{}`",
                    sl.out.display(),
                    cfg_path.display()
                )
            })?;
            all_outputs.push(sl.out.clone());
            if !cli.only.is_empty() {
                matched += 1;
            }
        }
    }

    let shared_lenses_ref = batch.shared_lenses.as_ref();
    for target in batch.targets {
        if !target_matches_only(&target, &cli.only) {
            continue;
        }
        matched += 1;
        let atom_label = target.atom.clone();
        let sub_cli = target_to_cli(
            target,
            shared_lenses_ref,
            &cli.oracle_paths,
            &cli.noreturn_syms,
            cli.v2,
            cli.quiet,
        );
        let outs = run_single(&sub_cli, &mut cache).with_context(|| {
            format!(
                "failed to decompile target `{}` from `{}`",
                atom_label,
                cfg_path.display()
            )
        })?;
        all_outputs.extend(outs);
    }
    for equiv_target in batch.equiv_targets {
        if !equiv_target_matches_only(&equiv_target, &cli.only) {
            continue;
        }
        matched += 1;
        let label = format!("{} vs {}", equiv_target.src_atom, equiv_target.bin_atom);
        let sub_cli = equiv_target_to_cli(
            equiv_target,
            &cli.oracle_paths,
            &cli.noreturn_syms,
            cli.quiet,
        );
        let outs = run_prove_equiv(&sub_cli, &mut cache).with_context(|| {
            format!(
                "failed to prove equivalence for `{}` from `{}`",
                label,
                cfg_path.display()
            )
        })?;
        all_outputs.extend(outs);
    }
    if !cli.only.is_empty() && matched == 0 {
        bail!(
            "no `[[fn]]` or `[[equiv]]` target in `{}` matched --only {:?}",
            cfg_path.display(),
            cli.only
        );
    }
    if let Some(manifest_path) = cli.out_manifest.as_deref() {
        config::write_out_manifest(manifest_path, &batch.base_dir, &all_outputs)?;
    }
    Ok(())
}

fn planned_vdec_out_dir(out_dir_rel: &std::path::Path) -> String {
    let norm = out_dir_rel.to_string_lossy().replace('\\', "/");
    let trimmed = norm.trim_end_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        "VDec".to_string()
    } else if trimmed == "VDec" || trimmed.ends_with("/VDec") {
        trimmed.to_string()
    } else {
        format!("{}/VDec", trimmed)
    }
}

fn run_plan(cli: &Cli, cache: &mut BatchCache) -> Result<()> {
    let atoms_path = cli
        .atoms
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("--plan requires `--atoms <ATOMS>`"))?;
    let parsed = plan::ParsedFile::from_file(atoms_path)?;
    let discovered_dwarf_paths: Vec<PathBuf> = if !cli.no_dwarf {
        dwarf::discover_dwarf_sources(atoms_path)
            .into_iter()
            .filter(|p| !cli.dwarf_paths.contains(p))
            .collect()
    } else {
        Vec::new()
    };
    let dwarf_idx = cache
        .load_dwarf(atoms_path, &cli.dwarf_paths, cli.no_dwarf)?
        .clone();
    let oracle_idx = cache.load_oracle(atoms_path, &cli.oracle_paths)?.clone();

    let explicit_refs: Vec<&std::path::Path> =
        cli.dwarf_paths.iter().map(PathBuf::as_path).collect();
    let auto_refs: Vec<&std::path::Path> = discovered_dwarf_paths
        .iter()
        .map(PathBuf::as_path)
        .collect();
    let dwarf_obj = if !explicit_refs.is_empty() || !auto_refs.is_empty() {
        let (obj, warnings) =
            dwarf_hints::load_dwarf_object_from_sources(&explicit_refs, &auto_refs)?;
        if !cli.quiet {
            for w in warnings {
                eprintln!("  warning: {}", w);
            }
        }
        Some(obj)
    } else {
        None
    };

    let (global_hints, hint_warnings) =
        dwarf_hints::resolve_hints_with_warnings(&dwarf_hints::HintInputs {
            dwarf_path: None,
            dwarf_paths: &cli.dwarf_paths,
            auto_dwarf_paths: &discovered_dwarf_paths,
            dwarf_fn: None,
            fn_candidates: Vec::new(),
            names_override: None,
            layout_json_path: cli.layout_json.as_deref(),
            struct_specs: &cli.struct_specs,
            param_structs: &cli.param_structs,
        })?;
    if !cli.quiet {
        for w in hint_warnings {
            eprintln!("  warning: {}", w);
        }
    }

    let roots: Vec<String> = cli
        .roots
        .iter()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    let plan_opts = plan::PlanOptions {
        atoms_path,
        roots: &roots,
        dwarf_hints: Some(&global_hints),
        dwarf_index: Some(&dwarf_idx),
        oracle_index: (!oracle_idx.is_empty()).then_some(&oracle_idx),
        max_block_insns: cli.max_block_insns,
    };
    let crate_plan =
        plan::build_crate_plan_with_dwarf_object(&parsed, &plan_opts, dwarf_obj.as_ref())?;

    if let Some(json_path) = cli.plan_json.as_deref() {
        let json_str = plan::format_plan_json(&crate_plan);
        config::write_if_changed(json_path, &json_str)?;
    }

    if let Some(toml_path) = cli.emit_toml.as_deref() {
        let toml_dir = toml_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        let atoms_rel = rel_path_from(toml_dir, atoms_path);
        let atoms_dir = atoms_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        let out_dir_rel = rel_path_from(toml_dir, atoms_dir);
        let atoms_rel_str = atoms_rel.to_string_lossy().replace('\\', "/");
        let out_dir_str = planned_vdec_out_dir(&out_dir_rel);
        let atom_import_opt = cli
            .atom_import
            .clone()
            .or_else(|| infer::infer_lean_module(atoms_path).ok());
        let toml_opts = plan::TomlPlanOptions {
            base_dir: ".",
            out_dir: &out_dir_str,
            atoms: &atoms_rel_str,
            atom_import: atom_import_opt.as_deref(),
            shared_lenses: cli.shared_lenses.as_deref(),
            emit_high: true,
        };
        let mut toml_str = plan::emit_planned_decompile_toml(&crate_plan, &toml_opts);
        let mut extra_top: Vec<String> = Vec::new();
        if !cli.dwarf_paths.is_empty() {
            let quoted: Vec<String> = cli
                .dwarf_paths
                .iter()
                .map(|p| {
                    let rel = rel_path_from(toml_dir, p);
                    format!(
                        "\"{}\"",
                        escape_toml_basic(&rel.to_string_lossy().replace('\\', "/"))
                    )
                })
                .collect();
            extra_top.push(format!("dwarf = [{}]", quoted.join(", ")));
        }
        if cli.no_dwarf {
            extra_top.push("no_dwarf = true".to_string());
        }
        if let Some(layout_path) = cli.layout_json.as_deref() {
            let rel = rel_path_from(toml_dir, layout_path);
            extra_top.push(format!(
                "layout_json = \"{}\"",
                escape_toml_basic(&rel.to_string_lossy().replace('\\', "/"))
            ));
        }
        if !cli.struct_specs.is_empty() {
            let quoted: Vec<String> = cli
                .struct_specs
                .iter()
                .map(|s| format!("\"{}\"", escape_toml_basic(s)))
                .collect();
            extra_top.push(format!("struct_specs = [{}]", quoted.join(", ")));
        }
        toml_str = inject_toml_top_level_options(&toml_str, &extra_top);
        config::write_if_changed(toml_path, &toml_str)?;
    }

    let md = plan::format_plan_markdown(&crate_plan);
    if let Some(out_path) = cli.out.as_deref() {
        config::write_if_changed(out_path, &md)?;
    } else {
        print!("{}", md);
    }
    Ok(())
}

fn run_emit_shared_lenses(cli: &Cli) -> Result<()> {
    let discovered_dwarf_paths: Vec<PathBuf> = if !cli.no_dwarf {
        let probe = cli.atoms.as_deref().or(cli.out.as_deref());
        probe
            .map(|p| {
                dwarf::discover_dwarf_sources(p)
                    .into_iter()
                    .filter(|d| !cli.dwarf_paths.contains(d))
                    .collect()
            })
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let hints = load_crate_shared_lenses_hints(
        &cli.dwarf_paths,
        &discovered_dwarf_paths,
        cli.layout_json.as_deref(),
        &cli.struct_specs,
        cli.quiet,
    )?;
    let namespace = match cli.namespace.clone() {
        Some(ns) => ns,
        None => match &cli.out {
            Some(out_path) => infer::infer_lean_module(out_path)?,
            None => "VDec.SharedLenses".to_string(),
        },
    };
    let crate_label = infer_crate_label(cli.atoms.as_deref().or(cli.out.as_deref()), &namespace);
    let sl_cfg = lens_emit::SharedLensesConfig {
        namespace: &namespace,
        crate_label: &crate_label,
        extra_imports: &cli.extra_imports,
    };
    let lean_src = lens_emit::emit_shared_lenses_module(&sl_cfg, &hints);
    if let Some(out_path) = cli.out.as_deref() {
        config::write_if_changed(out_path, &lean_src)?;
    } else {
        print!("{}", lean_src);
    }
    Ok(())
}

fn format_call_sig_toml_val(cs: &fn_lift::CallSig) -> String {
    if cs.uses_sret {
        if cs.varg_count > 0 || cs.vret_count > 0 {
            format!(
                "{{ args = {}, rets = {}, vargs = {}, vrets = {}, sret = true }}",
                cs.arg_count, cs.ret_count, cs.varg_count, cs.vret_count
            )
        } else {
            format!(
                "{{ args = {}, rets = {}, sret = true }}",
                cs.arg_count, cs.ret_count
            )
        }
    } else if cs.varg_count > 0 || cs.vret_count > 0 {
        format!(
            "[{}, {}, {}, {}]",
            cs.arg_count, cs.ret_count, cs.varg_count, cs.vret_count
        )
    } else {
        format!("[{}, {}]", cs.arg_count, cs.ret_count)
    }
}

fn target_ref_short_name(target: &atoms::TargetRef) -> String {
    match target {
        atoms::TargetRef::Sym { name, .. } => name.clone(),
        atoms::TargetRef::Atom { id_expr, sec_off } => {
            if *sec_off == 0 {
                format!("atom:{}", id_expr)
            } else {
                format!("atom:{}:{:#x}", id_expr, sec_off)
            }
        }
    }
}

fn quick_abi_summary(
    atom: &atoms::ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[atoms::ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &atoms::RodataStore,
    lean_dir: &std::path::Path,
    dwarf_idx: &dwarf::DwarfIndex,
    oracle_idx: &llvm_oracle::OracleIndex,
) -> String {
    if !atom.has_relocs {
        if let Ok((args, _, rets, _, _, _)) = infer::infer_leaf_abi_with_oracle(
            atom,
            bytes,
            export_map,
            dwarf_idx,
            oracle_idx,
            None,
            None,
        ) {
            return format!(
                "leaf | args: {} -> ret: {}",
                infer::fmt_reg_list(&args, "(none)"),
                infer::fmt_reg_list(&rets, "(void)")
            );
        }
    }
    match infer::infer_fn_abi_with_vregs(
        atom,
        bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf_idx,
        oracle_idx,
        None,
        None,
        None,
        None,
        &[],
        &fn_lift::IndirectSigs::default(),
        64,
        &[],
        0,
        &std::collections::BTreeSet::new(),
    ) {
        Ok(abi) => format!(
            "args: {} -> ret: {}, callees: {}",
            infer::fmt_abi_reg_list(&abi.entry_args, &abi.entry_vargs, "(none)"),
            infer::fmt_abi_reg_list(&abi.ret_regs, &abi.ret_vregs, "(void)"),
            abi.call_sigs.len()
        ),
        Err(_) => format!("relocs: {}", atom.relocs.len()),
    }
}

fn run_list(cli: &Cli) -> Result<()> {
    let mut cache = BatchCache::default();
    let mut out = String::new();
    use std::fmt::Write;
    if let Some(cfg_path) = cli.config.as_deref() {
        let batch = config::load_config(cfg_path, cli.base_dir.as_deref())?;
        let _ = writeln!(out, "Configured targets in `{}`:", cfg_path.display());
        let mut matched = 0usize;
        for t in &batch.targets {
            if !target_matches_only(t, &cli.only) {
                continue;
            }
            matched += 1;
            let (atoms_ref, export_map_ref, rodata_ref) = cache.load_atoms(&t.atoms)?;
            let atoms = atoms_ref.clone();
            let export_map = export_map_ref.clone();
            let rodata = rodata_ref.clone();
            let dwarf_idx = cache
                .load_dwarf(&t.atoms, &t.dwarf_paths, t.no_dwarf)?
                .clone();
            let oracle_idx = cache.load_oracle(&t.atoms, &cli.oracle_paths)?.clone();
            let lean_dir = t.atoms.parent().unwrap_or_else(|| std::path::Path::new("."));
            if let Ok(atom) = atoms::find_atom_with_exports(&atoms, &export_map, &t.atom) {
                let bytes = atom.load_bytes(lean_dir)?;
                let insns = bytes.len() / 4;
                let abi_str = quick_abi_summary(
                    atom,
                    &bytes,
                    &atoms,
                    &export_map,
                    &rodata,
                    lean_dir,
                    &dwarf_idx,
                    &oracle_idx,
                );
                let _ = writeln!(
                    out,
                    "  {:<32} {:>5} insns  [{}]  {}  -> {}",
                    atom.ident,
                    insns,
                    if t.v2 { "v2" } else { "v1" },
                    abi_str,
                    t.out.display()
                );
            } else {
                let _ = writeln!(out, "  {:<32} (atom not found in `{}`)", t.atom, t.atoms.display());
            }
        }
        if !cli.only.is_empty() && matched == 0 {
            bail!(
                "no `[[fn]]` target in `{}` matched --only {:?}",
                cfg_path.display(),
                cli.only
            );
        }
    } else if let Some(atoms_path) = cli.atoms.as_deref() {
        let (atoms_ref, export_map_ref, rodata_ref) = cache.load_atoms(atoms_path)?;
        let atoms = atoms_ref.clone();
        let export_map = export_map_ref.clone();
        let rodata = rodata_ref.clone();
        let dwarf_idx = cache
            .load_dwarf(atoms_path, &cli.dwarf_paths, cli.no_dwarf)?
            .clone();
        let oracle_idx = cache.load_oracle(atoms_path, &cli.oracle_paths)?.clone();
        let lean_dir = atoms_path
            .parent()
            .unwrap_or_else(|| std::path::Path::new("."));
        let _ = writeln!(
            out,
            "Atoms in `{}` ({} total):",
            atoms_path.display(),
            atoms.len()
        );
        for atom in &atoms {
            let bytes = atom.load_bytes(lean_dir)?;
            let insns = bytes.len() / 4;
            let abi_str = quick_abi_summary(
                atom,
                &bytes,
                &atoms,
                &export_map,
                &rodata,
                lean_dir,
                &dwarf_idx,
                &oracle_idx,
            );
            let _ = writeln!(
                out,
                "  {:<32} {:>5} insns  ({:<24})  {}",
                atom.ident, insns, atom.debug_name, abi_str
            );
        }
    } else {
        bail!("--list requires `--atoms <file>` or `--config <decompile.toml>`");
    }
    print!("{}", out);
    Ok(())
}

fn inspect_one_atom(cli: &Cli, cache: &mut BatchCache) -> Result<String> {
    use std::fmt::Write;
    let atoms_path = cli
        .atoms
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("--inspect requires `--atoms <file>` (or `--config <toml>`)"))?;
    let atom_query = cli
        .atom
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("--inspect requires `--atom <sym>` (or `--config <toml>`)"))?;

    let (atoms_ref, export_map_ref, rodata_ref) = cache.load_atoms(atoms_path)?;
    let atoms = atoms_ref.clone();
    let export_map = export_map_ref.clone();
    let rodata = rodata_ref.clone();
    let atom = atoms::find_atom_with_exports(&atoms, &export_map, atom_query)?;
    let lean_dir = atoms_path
        .parent()
        .unwrap_or_else(|| std::path::Path::new("."));
    let bytes = atom.load_bytes(lean_dir)?;
    let dwarf_idx = cache
        .load_dwarf(atoms_path, &cli.dwarf_paths, cli.no_dwarf)?
        .clone();
    let oracle_idx = cache.load_oracle(atoms_path, &cli.oracle_paths)?.clone();

    let (explicit_args, explicit_vargs) = match cli.args.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let va = if p.vregs.is_empty() && !p.gprs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), va)
        }
        None => (None, None),
    };
    let (explicit_ret, explicit_ret_vregs) = match cli.ret.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let vr = if p.vregs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), vr)
        }
        None => (None, None),
    };
    let explicit_call_sigs = parse_call_sigs(&cli.call_sigs)?;
    let explicit_indirect_sigs = parse_indirect_sigs(&cli.indirect_sigs)?;
    let user_allocas = parse_allocas(&cli.allocas)?;
    let unreachable_blocks: std::collections::BTreeSet<usize> =
        cli.unreachable_blocks.iter().copied().collect();

    let abi = infer::infer_fn_abi_with_vregs(
        atom,
        &bytes,
        &atoms,
        &export_map,
        &rodata,
        lean_dir,
        &dwarf_idx,
        &oracle_idx,
        explicit_args,
        explicit_vargs,
        explicit_ret,
        explicit_ret_vregs,
        &explicit_call_sigs,
        &explicit_indirect_sigs,
        cli.max_block_insns,
        &cli.noreturn_syms,
        cli.entry_offset,
        &unreachable_blocks,
    )?;

    let self_target = atoms::TargetRef::Atom {
        id_expr: format!("{}AtomId", atom.ident),
        sec_off: cli.entry_offset as u64,
    };
    let self_sig = abi
        .call_sigs
        .iter()
        .find(|cs| cs.target == self_target)
        .cloned()
        .unwrap_or_else(|| fn_lift::CallSig {
            sym_id: abi.call_sigs.len(),
            target: self_target,
            arg_count: abi
                .entry_args
                .iter()
                .copied()
                .filter(|&r| r < 8)
                .map(|r| r as usize + 1)
                .max()
                .unwrap_or(0),
            ret_count: abi.ret_regs.len(),
            varg_count: abi
                .entry_vargs
                .iter()
                .copied()
                .filter(|&v| v < 8)
                .map(|v| v as usize + 1)
                .max()
                .unwrap_or(0),
            vret_count: abi.ret_vregs.len(),
            uses_sret: abi.entry_args.contains(&8),
            sret_override: None,
        });
    let mut mach = fn_lift::build_fn_mach_cfg_with_overrides(
        &bytes,
        &atom.relocs,
        &abi.call_sigs,
        &abi.indirect_sigs,
        cli.max_block_insns,
        &abi.extra_noreturn,
        &abi.override_returning,
        &rodata,
        Some(&self_sig),
        cli.entry_offset,
        &unreachable_blocks,
    )?;
    let dwarf_locals = abi
        .matched_dwarf
        .as_ref()
        .map(|d| d.stack_locals.as_slice())
        .unwrap_or(&[]);
    let layout = fn_lift::infer_frame_layout_with_dwarf(
        &mach,
        cli.max_callee_stack,
        &user_allocas,
        dwarf_locals,
    )?;
    let hints_res = fn_lift::compute_fn_hints_with_masks_and_vregs(
        &mut mach,
        layout.clone(),
        &abi.entry_args,
        &abi.entry_vargs,
        &abi.ret_regs,
        &abi.ret_vregs,
    );
    let lift_status = match &hints_res {
        Ok(h) => match fn_lift::lift_fn(&mach, h) {
            Ok(ir) => format!("ok ({} blocks, {} allocas)", ir.blocks.len(), ir.allocas.len()),
            Err(e) => format!("lift error: {}", e),
        },
        Err(e) => format!("hints error: {}", e),
    };

    let allocas: Vec<String> = layout
        .regions
        .iter()
        .filter_map(|r| match r {
            fn_lift::FrameRegion::Alloca { off, sz, .. } => Some(format!("{}:{}", off, sz)),
            _ => None,
        })
        .collect();
    let jump_table_blocks: Vec<(usize, usize)> = mach
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(bi, b)| match b.term.as_ref().map(|t| &t.reloc) {
            Some(fn_lift::RelocExpect::JumpTable { cases }) => Some((bi, cases.len())),
            _ => None,
        })
        .collect();
    let cold_blocks: Vec<usize> = mach
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.is_unreachable)
        .map(|(bi, _)| bi)
        .collect();

    let mut out = String::new();
    let _ = writeln!(out, "=== Inspect: `{}Atom` (`{}`) ===", atom.ident, atom.debug_name);
    let _ = writeln!(out, "  insns:      {} ({} bytes)", bytes.len() / 4, bytes.len());
    let _ = writeln!(
        out,
        "  frame:      {} bytes (max_callee_stack: {}, allocas: {})",
        layout.frame_size,
        layout.max_callee_stack,
        if allocas.is_empty() {
            "none".to_string()
        } else {
            allocas.join(", ")
        }
    );
    let _ = writeln!(
        out,
        "  entry args: {} ({})",
        infer::fmt_abi_reg_list(&abi.entry_args, &abi.entry_vargs, "(none)"),
        abi.args_source
    );
    let _ = writeln!(
        out,
        "  ret regs:   {} ({})",
        infer::fmt_abi_reg_list(&abi.ret_regs, &abi.ret_vregs, "(void)"),
        abi.ret_source
    );
    let _ = writeln!(
        out,
        "  blocks:     {} total ({} unreachable/cold, {} jump table(s))",
        mach.blocks.len(),
        cold_blocks.len(),
        jump_table_blocks.len()
    );
    let _ = writeln!(out, "  lift:       {}", lift_status);

    if !jump_table_blocks.is_empty() {
        let jt_desc: Vec<String> = jump_table_blocks
            .iter()
            .map(|(bi, n)| format!("B{} ({} cases)", bi, n))
            .collect();
        let _ = writeln!(out, "  jump tables: {}", jt_desc.join(", "));
    }

    if !cold_blocks.is_empty() {
        let block_list = cold_blocks
            .iter()
            .map(|b| b.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "  cold/unreachable blocks: {:?}  (snippet: `unreachable_blocks = [{}]`)",
            cold_blocks, block_list
        );
    }

    let real_callees: Vec<&fn_lift::CallSig> = abi
        .call_sigs
        .iter()
        .filter(|cs| {
            // Include any symbol referenced by a Call/Jump/SelfCall reloc.
            mach.blocks.iter().any(|b| {
                b.insts.iter().chain(b.term.iter()).any(|mi| match &mi.reloc {
                    fn_lift::RelocExpect::Call26 { sym_id, .. }
                    | fn_lift::RelocExpect::Call26Sret { sym_id, .. }
                    | fn_lift::RelocExpect::Jump26 { sym_id, .. }
                    | fn_lift::RelocExpect::Jump26Sret { sym_id, .. }
                    | fn_lift::RelocExpect::SelfCall { sym_id, .. }
                    | fn_lift::RelocExpect::SelfTailCall { sym_id, .. } => *sym_id == cs.sym_id,
                    _ => false,
                })
            })
        })
        .collect();
    if real_callees.is_empty() {
        let _ = writeln!(out, "  callees:    (none)");
    } else {
        let _ = writeln!(out, "  callees ({}):", real_callees.len());
        let mut toml_entries = Vec::new();
        for cs in &real_callees {
            let name = target_ref_short_name(&cs.target);
            let src = abi
                .call_sig_sources
                .get(&cs.target)
                .copied()
                .unwrap_or(infer::InferSource::Static);
            let _ = writeln!(
                out,
                "    - {} : args={}, rets={}, vargs={}, vrets={}, sret={} ({})",
                name, cs.arg_count, cs.ret_count, cs.varg_count, cs.vret_count, cs.uses_sret, src
            );
            toml_entries.push(format!(
                "\"{}\" = {}",
                escape_toml_basic(&name),
                format_call_sig_toml_val(cs)
            ));
        }
        let _ = writeln!(out, "  call_sigs snippet: call_sigs = {{ {} }}", toml_entries.join(", "));
    }

    // Ready-to-paste `[[fn]]` decompile.toml stanza with `v2 = true`.
    let _ = writeln!(out, "\n# Ready-to-paste decompile.toml stanza:");
    let _ = writeln!(out, "[[fn]]");
    let _ = writeln!(out, "atom = \"{}\"", escape_toml_basic(&atom.ident));
    let _ = writeln!(out, "v2 = true");
    let mut arg_tokens: Vec<String> = abi.entry_args.iter().map(|r| format!("\"x{}\"", r)).collect();
    arg_tokens.extend(abi.entry_vargs.iter().map(|v| format!("\"v{}\"", v)));
    let _ = writeln!(out, "args = [{}]", arg_tokens.join(", "));
    let mut ret_tokens: Vec<String> = abi.ret_regs.iter().map(|r| format!("\"x{}\"", r)).collect();
    ret_tokens.extend(abi.ret_vregs.iter().map(|v| format!("\"v{}\"", v)));
    let _ = writeln!(out, "ret = [{}]", ret_tokens.join(", "));
    if !real_callees.is_empty() {
        let entries: Vec<String> = real_callees
            .iter()
            .map(|cs| {
                format!(
                    "\"{}\" = {}",
                    escape_toml_basic(&target_ref_short_name(&cs.target)),
                    format_call_sig_toml_val(cs)
                )
            })
            .collect();
        let _ = writeln!(out, "call_sigs = {{ {} }}", entries.join(", "));
    }
    if !cold_blocks.is_empty() {
        let block_list = cold_blocks
            .iter()
            .map(|b| b.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "unreachable_blocks = [{}]", block_list);
    }
    Ok(out)
}

fn run_inspect(cli: &Cli) -> Result<()> {
    let mut cache = BatchCache::default();
    if let Some(cfg_path) = cli.config.as_deref() {
        let batch = config::load_config(cfg_path, cli.base_dir.as_deref())?;
        let mut matched = 0usize;
        let shared_lenses_ref = batch.shared_lenses.as_ref();
        for target in batch.targets {
            if !target_matches_only(&target, &cli.only) {
                continue;
            }
            matched += 1;
            let sub_cli = target_to_cli(
                target,
                shared_lenses_ref,
                &cli.oracle_paths,
                &cli.noreturn_syms,
                cli.v2,
                true,
            );
            let report = inspect_one_atom(&sub_cli, &mut cache)?;
            println!("{}", report);
        }
        if !cli.only.is_empty() && matched == 0 {
            bail!(
                "no `[[fn]]` target in `{}` matched --only {:?}",
                cfg_path.display(),
                cli.only
            );
        }
        Ok(())
    } else {
        let report = inspect_one_atom(cli, &mut cache)?;
        print!("{}", report);
        Ok(())
    }
}

fn run(cli: Cli) -> Result<()> {
    if cli.list {
        if cli.inspect || cli.census || cli.prove_equiv || cli.plan || cli.emit_shared_lenses {
            bail!("--list cannot be combined with --inspect, --census, --prove-equiv, --plan, or --emit-shared-lenses");
        }
        return run_list(&cli);
    }
    if cli.inspect {
        if cli.census || cli.prove_equiv || cli.plan || cli.emit_shared_lenses {
            bail!("--inspect cannot be combined with --census, --prove-equiv, --plan, or --emit-shared-lenses");
        }
        return run_inspect(&cli);
    }
    if let Some(cfg_path) = cli.config.as_deref() {
        if cli.census {
            bail!("--config cannot be combined with --census");
        }
        if cli.prove_equiv {
            bail!("--config cannot be combined with --prove-equiv");
        }
        if cli.plan {
            bail!("--config cannot be combined with --plan");
        }
        if cli.emit_shared_lenses {
            bail!("--config cannot be combined with --emit-shared-lenses");
        }
        if cli.atoms.is_some() || cli.atom.is_some() || cli.out.is_some() {
            bail!("--config cannot be combined with --atoms, --atom, or --out");
        }
        if !cli.only.is_empty() && cli.out_manifest.is_some() {
            bail!("--out-manifest cannot be combined with --only");
        }
        return run_config_batch(&cli, cfg_path);
    }

    if cli.base_dir.is_some() || cli.out_manifest.is_some() || !cli.only.is_empty() {
        bail!("--base-dir, --out-manifest, and --only require --config <path>");
    }

    if cli.plan {
        if cli.census || cli.prove_equiv || cli.emit_shared_lenses {
            bail!("--plan cannot be combined with --census, --prove-equiv, or --emit-shared-lenses");
        }
        let mut cache = BatchCache::default();
        return run_plan(&cli, &mut cache);
    }

    if cli.plan_json.is_some()
        || cli.emit_toml.is_some()
        || !cli.roots.is_empty()
        || cli.shared_lenses.is_some()
    {
        bail!("--roots, --plan-json, --emit-toml, and --shared-lenses require --plan");
    }

    if cli.emit_shared_lenses {
        if cli.census || cli.prove_equiv {
            bail!("--emit-shared-lenses cannot be combined with --census or --prove-equiv");
        }
        return run_emit_shared_lenses(&cli);
    }

    if cli.prove_equiv {
        if cli.census {
            bail!("--prove-equiv cannot be combined with --census");
        }
        let mut cache = BatchCache::default();
        let _ = run_prove_equiv(&cli, &mut cache)?;
        return Ok(());
    }

    if cli.census {
        let mut paths = cli.census_atoms.clone();
        if let Some(p) = cli.atoms {
            paths.push(p);
        }
        if cli.census_default {
            paths.extend(census::default_census_paths());
        }
        if paths.is_empty() {
            bail!(
                "--census requires --census-default, --census-atoms <path>, or --atoms <path>"
            );
        }
        let report = census::run_census(&paths, cli.census_detail)?;
        if let Some(out_path) = cli.out {
            if let Some(parent) = out_path.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(&out_path, report)?;
        } else {
            print!("{}", report);
        }
        return Ok(());
    }

    let mut cache = BatchCache::default();
    let _ = run_single(&cli, &mut cache)?;
    Ok(())
}

fn run_single(cli: &Cli, cache: &mut BatchCache) -> Result<Vec<PathBuf>> {
    let atoms_path = cli
        .atoms
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing required argument `--atoms <ATOMS>`"))?;
    let atom_query = cli
        .atom
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("missing required argument `--atom <ATOM>`"))?;

    let (atom_import, atom_import_inferred) = match cli.atom_import.clone() {
        Some(imp) => (imp, false),
        None => (infer::infer_lean_module(atoms_path)?, true),
    };
    let (namespace, namespace_inferred) = match cli.namespace.clone() {
        Some(ns) => (ns, false),
        None => match &cli.out {
            Some(out_path) => (infer::infer_lean_module(out_path)?, true),
            None => ("VDec.Decompiled".to_string(), true),
        },
    };

    let (atoms_ref, export_map_ref, rodata_ref) = cache.load_atoms(atoms_path)?;
    let atoms = atoms_ref.clone();
    let export_map = export_map_ref.clone();
    let rodata = rodata_ref.clone();
    let atom = atoms::find_atom_with_exports(&atoms, &export_map, atom_query)?;
    let lean_dir = atoms_path
        .parent()
        .unwrap_or_else(|| std::path::Path::new("."));
    let bytes = atom.load_bytes(lean_dir)?;

    let (explicit_args, explicit_vargs) = match cli.args.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let va = if p.vregs.is_empty() && !p.gprs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), va)
        }
        None => (None, None),
    };
    let (explicit_ret, explicit_ret_vregs) = match cli.ret.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let vr = if p.vregs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), vr)
        }
        None => (None, None),
    };

    let discovered_dwarf_paths: Vec<PathBuf> = if !cli.no_dwarf {
        dwarf::discover_dwarf_sources(atoms_path)
            .into_iter()
            .filter(|p| !cli.dwarf_paths.contains(p))
            .collect()
    } else {
        Vec::new()
    };
    let dwarf_idx = cache
        .load_dwarf(atoms_path, &cli.dwarf_paths, cli.no_dwarf)?
        .clone();
    let oracle_idx = cache.load_oracle(atoms_path, &cli.oracle_paths)?.clone();

    let fn_name = cli.fn_name.as_deref().unwrap_or(&atom.ident);
    let default_expr = format!("{}Atom", atom.ident);
    let atom_expr = cli.atom_expr.as_deref().unwrap_or(&default_expr);

    let mut skeleton_src: Option<String> = None;
    let mut arm_split_outs: Vec<PathBuf> = Vec::new();
    let mut extra_opens = cli.extra_opens.clone();
    if let Some(atom_ns) = &atom.namespace {
        if atom_ns != &namespace && !extra_opens.iter().any(|o| o == atom_ns) {
            extra_opens.push(atom_ns.clone());
        }
    }

    let lean_src = match cli.mode {
        Mode::Leaf => {
            if cli.emit_pure
                || cli.emit_monadic
                || cli.emit_high
                || cli.typed_calls
                || cli.emit_lenses
                || cli.emit_skeleton
                || cli.skeleton_out.is_some()
                || cli.bv_oracle
                || cli.synth_invariants
                || cli.synth_json.is_some()
            {
                bail!("--emit-pure/--emit-monadic/--emit-high/--typed-calls/--emit-lenses/--emit-skeleton/--bv-oracle/--synth-invariants are only supported with --mode fn");
            }
            if atom.has_relocs {
                bail!(
                    "atom `{}` has relocations (omit `--mode leaf` or pass `--mode fn` for functions with calls/frames)",
                    atom.ident
                );
            }
            let (entry_args, args_src, ret_regs, ret_src, matched_dwarf, matched_oracle) =
                infer::infer_leaf_abi_with_oracle(
                    atom,
                    &bytes,
                    &export_map,
                    &dwarf_idx,
                    &oracle_idx,
                    explicit_args,
                    explicit_ret,
                )?;
            let emit_cfg = emit::EmitConfig {
                namespace: &namespace,
                fn_name,
                atom_import: &atom_import,
                atom_expr,
                debug_name: &atom.debug_name,
                extra_imports: &cli.extra_imports,
                extra_opens: &extra_opens,
            };
            let mach = cfg::build_mach_cfg(&bytes)?;
            let hints = cfg::compute_leaf_hints(&mach, &entry_args, &ret_regs)?;
            let ir = lift::lift_leaf(&mach, &hints)?;
            if !cli.quiet {
                eprintln!(
                    "arm64-decompile: `{}Atom` ({}{} -> {}{})",
                    atom.ident,
                    atom_import,
                    if atom_import_inferred { " [auto]" } else { "" },
                    namespace,
                    if namespace_inferred { " [auto]" } else { "" },
                );
                if let Some(ll) = &matched_oracle {
                    eprintln!("  oracle: matched LLVM `{}`", ll.name);
                }
                if let Some(dw) = &matched_dwarf {
                    eprintln!("  dwarf: {} (matched `{}`)", dw.source, dw.display_name);
                }
                eprintln!(
                    "  args:  {} ({})",
                    infer::fmt_reg_list(&entry_args, "(none)"),
                    args_src
                );
                eprintln!(
                    "  ret:   {} ({})",
                    infer::fmt_reg_list(&ret_regs, "(void)"),
                    ret_src
                );
            }
            emit::emit_lean_module(&emit_cfg, &mach, &hints, &ir)
        }
        Mode::Fn => {
            if cli.max_callee_stack % 16 != 0 {
                bail!(
                    "--max-callee-stack {} must be 16-byte aligned",
                    cli.max_callee_stack
                );
            }
            let explicit_call_sigs = parse_call_sigs(&cli.call_sigs)?;
            let explicit_indirect_sigs = parse_indirect_sigs(&cli.indirect_sigs)?;
            let user_allocas = parse_allocas(&cli.allocas)?;
            let unreachable_blocks: std::collections::BTreeSet<usize> =
                cli.unreachable_blocks.iter().copied().collect();

            let abi = infer::infer_fn_abi_with_vregs(
                atom,
                &bytes,
                &atoms,
                &export_map,
                &rodata,
                lean_dir,
                &dwarf_idx,
                &oracle_idx,
                explicit_args,
                explicit_vargs,
                explicit_ret,
                explicit_ret_vregs,
                &explicit_call_sigs,
                &explicit_indirect_sigs,
                cli.max_block_insns,
                &cli.noreturn_syms,
                cli.entry_offset,
                &unreachable_blocks,
            )?;

            let self_target = atoms::TargetRef::Atom {
                id_expr: format!("{}AtomId", atom.ident),
                sec_off: cli.entry_offset as u64,
            };
            let self_sig = abi
                .call_sigs
                .iter()
                .find(|cs| cs.target == self_target)
                .cloned()
                .unwrap_or_else(|| fn_lift::CallSig {
                    sym_id: abi.call_sigs.len(),
                    target: self_target,
                    arg_count: abi
                        .entry_args
                        .iter()
                        .copied()
                        .filter(|&r| r < 8)
                        .map(|r| r as usize + 1)
                        .max()
                        .unwrap_or(0),
                    ret_count: abi.ret_regs.len(),
                    varg_count: abi
                        .entry_vargs
                        .iter()
                        .copied()
                        .filter(|&v| v < 8)
                        .map(|v| v as usize + 1)
                        .max()
                        .unwrap_or(0),
                    vret_count: abi.ret_vregs.len(),
                    uses_sret: abi.entry_args.contains(&8),
                    sret_override: None,
                });
            let mut mach = fn_lift::build_fn_mach_cfg_with_overrides(
                &bytes,
                &atom.relocs,
                &abi.call_sigs,
                &abi.indirect_sigs,
                cli.max_block_insns,
                &abi.extra_noreturn,
                &abi.override_returning,
                &rodata,
                Some(&self_sig),
                cli.entry_offset,
                &unreachable_blocks,
            )?;
            let dwarf_locals = abi
                .matched_dwarf
                .as_ref()
                .map(|d| d.stack_locals.as_slice())
                .unwrap_or(&[]);
            let layout = fn_lift::infer_frame_layout_with_dwarf(
                &mach,
                cli.max_callee_stack,
                &user_allocas,
                dwarf_locals,
            )?;
            let hints = fn_lift::compute_fn_hints_with_masks_and_vregs(
                &mut mach,
                layout,
                &abi.entry_args,
                &abi.entry_vargs,
                &abi.ret_regs,
                &abi.ret_vregs,
            )
                .with_context(|| {
                    format!(
                        "failed to synthesize hints for `{}Atom` (args: {} [{}], ret: {} [{}]; override with --args / --ret)",
                        atom.ident,
                        infer::fmt_abi_reg_list(&abi.entry_args, &abi.entry_vargs, "(none)"),
                        abi.args_source,
                        infer::fmt_abi_reg_list(&abi.ret_regs, &abi.ret_vregs, "(void)"),
                        abi.ret_source,
                    )
                })?;
            let ir = fn_lift::lift_fn(&mach, &hints).with_context(|| {
                format!(
                    "failed to lift `{}Atom` (args: {} [{}], ret: {} [{}]; override with --args / --ret / --call-sig / --allocas)",
                    atom.ident,
                    infer::fmt_abi_reg_list(&abi.entry_args, &abi.entry_vargs, "(none)"),
                    abi.args_source,
                    infer::fmt_abi_reg_list(&abi.ret_regs, &abi.ret_vregs, "(void)"),
                    abi.ret_source,
                )
            })?;

            let (do_emit_pure, pure_status) = if cli.no_pure {
                (false, "disabled (--no-pure)".to_string())
            } else if cli.emit_pure {
                (true, "required (--emit-pure)".to_string())
            } else if cli.v2 {
                (false, "disabled (--v2)".to_string())
            } else {
                match pure_emit::emit_pure_section(fn_name, &ir) {
                    Ok(po) => (true, format!("auto-emitted ({})", po.import_module)),
                    Err(e) => {
                        let msg = e.to_string();
                        let reason = msg
                            .strip_prefix("--emit-pure: ")
                            .or_else(|| msg.strip_prefix("--emit-pure "))
                            .unwrap_or(&msg)
                            .to_string();
                        (false, format!("auto-skipped ({})", reason))
                    }
                }
            };

            if !cli.quiet {
                eprintln!(
                    "arm64-decompile: `{}Atom` ({}{} -> {}{})",
                    atom.ident,
                    atom_import,
                    if atom_import_inferred { " [auto]" } else { "" },
                    namespace,
                    if namespace_inferred { " [auto]" } else { "" },
                );
                if let Some(ll) = &abi.matched_oracle {
                    eprintln!("  oracle: matched LLVM `{}`", ll.name);
                }
                if let Some(dw) = &abi.matched_dwarf {
                    eprintln!("  dwarf:  {} (matched `{}`)", dw.source, dw.display_name);
                } else if !dwarf_idx.loaded_sources.is_empty() {
                    eprintln!(
                        "  dwarf:  loaded {} (no entry matching `{}`)",
                        dwarf_idx.loaded_sources.join(", "),
                        atom.ident
                    );
                }
                let args_named = if let Some(dw) = &abi.matched_dwarf {
                    if !dw.arg_names.is_empty() {
                        let names = dw
                            .arg_names
                            .iter()
                            .map(|(r, n)| format!("x{}={}", r, n))
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!(" [{}]", names)
                    } else {
                        String::new()
                    }
                } else {
                    String::new()
                };
                eprintln!(
                    "  args:   {} ({}){}",
                    infer::fmt_abi_reg_list(&abi.entry_args, &abi.entry_vargs, "(none)"),
                    abi.args_source,
                    args_named
                );
                eprintln!(
                    "  ret:    {} ({})",
                    infer::fmt_abi_reg_list(&abi.ret_regs, &abi.ret_vregs, "(void)"),
                    abi.ret_source
                );
                for cs in &abi.call_sigs {
                    let src = abi
                        .call_sig_sources
                        .get(&cs.target)
                        .copied()
                        .unwrap_or(infer::InferSource::Static);
                    let simd_info = if cs.varg_count > 0 || cs.vret_count > 0 {
                        format!(", {} vargs, {} vrets", cs.varg_count, cs.vret_count)
                    } else {
                        String::new()
                    };
                    let override_hint = if src == infer::InferSource::Static {
                        if cs.varg_count > 0 || cs.vret_count > 0 {
                            format!(
                                "; override: --call-sig {}:{}:{}:{}:{}",
                                cs.target, cs.arg_count, cs.ret_count, cs.varg_count, cs.vret_count
                            )
                        } else {
                            format!(
                                "; override: --call-sig {}:{}:{}",
                                cs.target, cs.arg_count, cs.ret_count
                            )
                        }
                    } else {
                        String::new()
                    };
                    eprintln!(
                        "  call:   {} -> {} args, {} rets{} ({}{})",
                        cs.target, cs.arg_count, cs.ret_count, simd_info, src, override_hint
                    );
                }
                for (sym, written_regs) in infer::detect_suspicious_zero_arg_calls(&mach) {
                    let gpr_n = written_regs
                        .iter()
                        .filter_map(|r| r.strip_prefix('x').and_then(|n| n.parse::<usize>().ok()))
                        .map(|n| n + 1)
                        .max()
                        .unwrap_or(0);
                    let vreg_n = written_regs
                        .iter()
                        .filter_map(|r| r.strip_prefix('v').and_then(|n| n.parse::<usize>().ok()))
                        .map(|n| n + 1)
                        .max()
                        .unwrap_or(0);
                    let suggested = if vreg_n > 0 {
                        format!("[{}, 0, {}, 0]", gpr_n, vreg_n)
                    } else {
                        format!("[{}, 0]", gpr_n)
                    };
                    eprintln!(
                        "  hint:   callee `{}` inferred with 0 args despite prior writes to [{}] in the same block; override in decompile.toml with `call_sigs = {{ \"{}\" = {} }}`",
                        sym,
                        written_regs.join(", "),
                        escape_toml_basic(&sym),
                        suggested
                    );
                }
                let cold_blocks: Vec<usize> = mach
                    .blocks
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| b.is_unreachable)
                    .map(|(bi, _)| bi)
                    .collect();
                if !cold_blocks.is_empty() {
                    let bl = cold_blocks
                        .iter()
                        .map(|b| b.to_string())
                        .collect::<Vec<_>>()
                        .join(", ");
                    eprintln!(
                        "  cold:   {} cold/panic/unreachable block(s) detected (configure with `unreachable_blocks = [{}]` in decompile.toml)",
                        cold_blocks.len(),
                        bl
                    );
                }
                for (&off, &(a, r)) in &abi.inferred_blr {
                    eprintln!(
                        "  blr:    +{:#x} -> {} args, {} rets (static; override: --indirect-sig {:#x}:{}:{})",
                        off, a, r, off, a, r
                    );
                }
                for (&off, &a) in &abi.inferred_tail_br {
                    eprintln!(
                        "  br:     +{:#x} -> {} args (static; override: --indirect-sig tail:{:#x}:{})",
                        off, a, off, a
                    );
                }
                let allocas: Vec<String> = hints
                    .layout
                    .regions
                    .iter()
                    .filter_map(|r| match r {
                        fn_lift::FrameRegion::Alloca { off, sz, .. } => {
                            Some(format!("{}:{}", off, sz))
                        }
                        _ => None,
                    })
                    .collect();
                if !allocas.is_empty() {
                    let alloca_src = if !user_allocas.is_empty() {
                        "CLI"
                    } else if !dwarf_locals.is_empty() {
                        "DWARF/static"
                    } else {
                        "static"
                    };
                    eprintln!("  alloca: {} ({})", allocas.join(", "), alloca_src);
                }
                eprintln!("  pure:   {}", pure_status);
                if mach.blocks.len() >= 40 && cli.shards == 1 {
                    eprintln!(
                        "  tip:    {} blocks; pass `--shards 4` (with `--out`) for parallel Lake builds",
                        mach.blocks.len()
                    );
                }
            }

            let any_hint_flag = !cli.dwarf_paths.is_empty()
                || cli.names.is_some()
                || cli.layout_json.is_some()
                || !cli.struct_specs.is_empty()
                || !cli.param_structs.is_empty();
            let want_skeleton = cli.emit_skeleton || cli.skeleton_out.is_some();
            if cli.bv_oracle && !want_skeleton {
                bail!("--bv-oracle requires --emit-skeleton or --skeleton-out");
            }
            let want_synth = cli.synth_invariants || cli.synth_json.is_some();
            let effective_emit_high = cli.emit_high || (cli.typed_calls && cli.emit_monadic);
            if cli.typed_calls && !effective_emit_high && !cli.quiet {
                eprintln!(
                    "  warning: --typed-calls has no effect without --emit-high or --emit-monadic"
                );
            }
            let resolved_hints = if any_hint_flag
                || cli.emit_monadic
                || effective_emit_high
                || cli.emit_lenses
                || want_skeleton
                || want_synth
            {
                let mut cands: Vec<&str> = Vec::new();
                cands.push(&atom.debug_name);
                cands.push(&atom.ident);
                cands.push(fn_name);
                for (exp_sym, exp_ident) in &export_map {
                    if exp_ident == &atom.ident && !cands.contains(&exp_sym.as_str()) {
                        cands.push(exp_sym.as_str());
                    }
                }
                let (hints_val, warnings) =
                    dwarf_hints::resolve_hints_with_warnings(&dwarf_hints::HintInputs {
                        dwarf_path: None,
                        dwarf_paths: &cli.dwarf_paths,
                        auto_dwarf_paths: &discovered_dwarf_paths,
                        dwarf_fn: cli.dwarf_fn.as_deref(),
                        fn_candidates: cands,
                        names_override: cli.names.as_deref(),
                        layout_json_path: cli.layout_json.as_deref(),
                        struct_specs: &cli.struct_specs,
                        param_structs: &cli.param_structs,
                    })?;
                if !cli.quiet {
                    for w in warnings {
                        eprintln!("  warning: {}", w);
                    }
                }
                Some(hints_val)
            } else {
                None
            };

            let default_h = dwarf_hints::DwarfHints::default();
            let effective_hints = resolved_hints.as_ref().unwrap_or(&default_h);
            let shared_lenses_imp = cli
                .shared_lenses_import
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty());
            let shared_lenses_ns = cli
                .shared_lenses_namespace
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .or(shared_lenses_imp);
            let use_shared_lenses = shared_lenses_imp.is_some();

            let interproc_hints = if want_skeleton || want_synth {
                Some(build_interproc_skeleton_hints(
                    atoms_path,
                    &atoms,
                    &export_map,
                    &rodata,
                    lean_dir,
                    &atom.ident,
                    &mach,
                    &ir,
                    resolved_hints.as_ref(),
                    &dwarf_idx,
                    &oracle_idx,
                    cli.max_block_insns,
                    shared_lenses_imp,
                    shared_lenses_ns,
                ))
            } else {
                None
            };

            let loop_invs: Vec<skeleton_emit::SkeletonLoopInvHint> = if want_synth {
                let synth_param_names = effective_hints.resolve_param_names(ir.params.len());
                let mut param_is_ptr = vec![false; ir.params.len()];
                if let Some(ip) = interproc_hints.as_ref() {
                    for (idx, acc) in &ip.param_access {
                        if *idx < param_is_ptr.len() {
                            param_is_ptr[*idx] =
                                !matches!(acc, skeleton_emit::SkeletonParamAccess::Scalar);
                        }
                    }
                }
                let synth_opts = inv_synth::SynthOptions {
                    dwarf_hints: resolved_hints.as_ref(),
                    param_names: &synth_param_names,
                    param_is_ptr: &param_is_ptr,
                    use_z3: !cli.no_z3,
                    ..inv_synth::SynthOptions::new(fn_name)
                };
                let report = inv_synth::synthesize_fn_invariants(&ir, &synth_opts);
                if let Some(json_path) = &cli.synth_json {
                    if let Some(parent) = json_path.parent() {
                        fs::create_dir_all(parent)?;
                    }
                    fs::write(json_path, inv_synth::format_synth_json(&report))?;
                }
                if !cli.quiet {
                    let total_invs: usize = report.loops.iter().map(|l| l.invariants.len()).sum();
                    let z3_invs: usize = report
                        .loops
                        .iter()
                        .flat_map(|l| l.invariants.iter())
                        .filter(|i| i.provenance == inv_synth::InvariantProvenance::Z3Inductive)
                        .count();
                    let meas_count: usize =
                        report.loops.iter().filter(|l| l.measure.is_some()).count();
                    eprintln!(
                        "  synth:  {} loop(s), {} invariant(s) ({} Z3-inductive), {} measure(s){}",
                        report.loops.len(),
                        total_invs,
                        z3_invs,
                        meas_count,
                        if cli.no_z3 { " [--no-z3]" } else { "" },
                    );
                }
                if !want_skeleton && cli.out.is_none() {
                    print!("{}", inv_synth::format_synth_markdown(&report));
                    return Ok(Vec::new());
                }
                synth_report_to_skeleton_hints(&report, cli.emit_lenses || use_shared_lenses)
            } else {
                Vec::new()
            };

            let high_opts = high_emit::HighEmitOptions {
                hints: effective_hints,
                emit_lenses: cli.emit_lenses || use_shared_lenses,
                rodata: Some((&rodata, &mach.sym_sigs)),
                typed_calls: cli.typed_calls,
            };

            let (emit_pure, emit_monadic, emit_pure_high, extra_high_section) = if !effective_emit_high {
                (do_emit_pure, cli.emit_monadic, false, String::new())
            } else if cli.emit_pure {
                if use_shared_lenses && !cli.emit_lenses {
                    let hs = high_emit::emit_high_section(fn_name, &ir, &high_opts)?;
                    (true, cli.emit_monadic, true, hs)
                } else {
                    (true, cli.emit_monadic, true, String::new())
                }
            } else if !cli.no_pure && do_emit_pure {
                match high_emit::emit_high_section(fn_name, &ir, &high_opts) {
                    Ok(hs) => {
                        let extra = if use_shared_lenses && !cli.emit_lenses {
                            hs
                        } else {
                            String::new()
                        };
                        (true, cli.emit_monadic, true, extra)
                    }
                    Err(e) => {
                        if high_emit::can_emit_monadic_high(&ir) {
                            let mh = high_emit::emit_monadic_high_section_with_sharding(
                                fn_name,
                                &ir,
                                &high_opts,
                                cli.shards > 1,
                            )?;
                            (do_emit_pure, true, false, mh)
                        } else {
                            return Err(e);
                        }
                    }
                }
            } else if high_emit::can_emit_monadic_high(&ir) {
                let mh = high_emit::emit_monadic_high_section_with_sharding(
                    fn_name,
                    &ir,
                    &high_opts,
                    cli.shards > 1,
                )?;
                (do_emit_pure, true, false, mh)
            } else {
                let err = high_emit::emit_high_section(fn_name, &ir, &high_opts)
                    .err()
                    .unwrap_or_else(|| anyhow::anyhow!("--emit-high: function is ineligible"));
                return Err(err);
            };
            let emit_monadic_high = !emit_pure_high && !extra_high_section.is_empty();
            let append_pure_high = emit_pure_high && !extra_high_section.is_empty();
            if emit_monadic_high && !cli.quiet {
                eprintln!("  high:   monadic-high (unified --emit-high over --emit-monadic)");
            }

            let mut emit_extra_imports = cli.extra_imports.clone();
            let mut emit_extra_opens = extra_opens.clone();
            if let Some(sl_imp) = shared_lenses_imp {
                let already_imported = emit_extra_imports.iter().any(|x| x.trim() == sl_imp);
                if !already_imported {
                    emit_extra_imports.push(sl_imp.to_string());
                }
                if let Some(sl_ns) = shared_lenses_ns
                    && sl_ns != namespace
                    && !emit_extra_opens.iter().any(|x| x.trim() == sl_ns)
                {
                    emit_extra_opens.push(sl_ns.to_string());
                }
            }
            if append_pure_high {
                for imp in [
                    "ProofLib.VDec.High.Fuse",
                    "ProofLib.VDec.High.Norm",
                    "ProofLib.VDec.High.Control",
                    "ProofLib.VDec.High.Lens",
                ] {
                    if !emit_extra_imports.iter().any(|x| x.trim() == imp) {
                        emit_extra_imports.push(imp.to_string());
                    }
                }
                for imp in high_emit::required_high_imports(&extra_high_section) {
                    if !emit_extra_imports.iter().any(|x| x.trim() == imp) {
                        emit_extra_imports.push(imp.to_string());
                    }
                }
                if !emit_extra_opens.iter().any(|x| x.trim() == "VDec.High") {
                    emit_extra_opens.push("VDec.High".to_string());
                }
            }
            if emit_monadic_high {
                for imp in [
                    "ProofLib.VDec.High.Fuse",
                    "ProofLib.VDec.High.Norm",
                    "ProofLib.VDec.High.Control",
                    "ProofLib.VDec.Transfer.Imperative",
                    "ProofLib.VDec.Extract.Monadic",
                ] {
                    if !emit_extra_imports.iter().any(|x| x.trim() == imp) {
                        emit_extra_imports.push(imp.to_string());
                    }
                }
                for imp in high_emit::required_high_imports(&extra_high_section) {
                    if !emit_extra_imports.iter().any(|x| x.trim() == imp) {
                        emit_extra_imports.push(imp.to_string());
                    }
                }
                if (cli.emit_lenses || use_shared_lenses)
                    && !emit_extra_imports
                        .iter()
                        .any(|x| x.trim() == "ProofLib.VDec.High.Lens")
                {
                    emit_extra_imports.push("ProofLib.VDec.High.Lens".to_string());
                }
                if !emit_extra_opens.iter().any(|x| x.trim() == "VDec.High") {
                    emit_extra_opens.push("VDec.High".to_string());
                }
            }

            let emit_cfg = emit::EmitConfig {
                namespace: &namespace,
                fn_name,
                atom_import: &atom_import,
                atom_expr,
                debug_name: &atom.debug_name,
                extra_imports: &emit_extra_imports,
                extra_opens: &emit_extra_opens,
            };

            let fn_opts = emit::FnEmitOptions {
                emit_pure,
                emit_monadic,
                emit_high: emit_pure_high && !append_pure_high,
                emit_lenses: cli.emit_lenses,
                dwarf_hints: resolved_hints.as_ref(),
                rodata: Some(&rodata),
                atom_relocs: Some(&atom.relocs),
                atom_namespace: atom.namespace.as_deref(),
            };
            let infer_decomp_import = || -> String {
                if let Some(ref out_p) = cli.out {
                    if let Some(stem) = out_p.file_stem().and_then(|s| s.to_str()) {
                        let tail = namespace.rsplit('.').next().unwrap_or("");
                        if tail == stem {
                            return namespace.clone();
                        }
                        return format!("{}.{}", namespace, stem);
                    }
                }
                let cap_fn = {
                    let mut chars = fn_name.chars();
                    match chars.next() {
                        Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
                        None => "Fn".to_string(),
                    }
                };
                format!("{}.{}Decomp", namespace, cap_fn)
            };

            let atom_has_call_relocs = atom.relocs.iter().any(|r| {
                matches!(
                    r.kind,
                    atoms::RelocKind::Call26 | atoms::RelocKind::Jump26
                )
            });
            let build_skeleton = |decomp_imp: &str| -> String {
                let skel_cfg = skeleton_emit::SkeletonConfig {
                    namespace: &namespace,
                    decomp_import: decomp_imp,
                    atom_import: &atom_import,
                    atom_expr,
                    fn_name,
                    debug_name: &atom.debug_name,
                    hints: effective_hints,
                    pure_emitted: emit_pure,
                    monadic_emitted: emit_monadic,
                    high_emitted: emit_pure_high || emit_monadic_high,
                    extra_imports: &cli.extra_imports,
                    extra_opens: &extra_opens,
                    use_bv_oracle: cli.bv_oracle,
                };
                if cli.v2 {
                    skeleton_emit::emit_v2_proof_skeleton(
                        &skel_cfg,
                        &mach,
                        &hints,
                        &ir,
                        atom.has_relocs,
                        atom_has_call_relocs,
                        interproc_hints.as_ref(),
                    )
                } else {
                    skeleton_emit::emit_proof_skeleton_full(
                        &skel_cfg,
                        &ir,
                        &hints,
                        None,
                        emit_pure_high || emit_monadic_high,
                        emit_monadic,
                        resolved_hints.as_ref(),
                        interproc_hints.as_ref(),
                        &loop_invs,
                    )
                }
            };

            let emit_arm_split_if_requested = |decomp_imp: &str| -> Result<Vec<PathBuf>> {
                let Some(ref split_dir) = cli.split_arms else {
                    return Ok(Vec::new());
                };
                fs::create_dir_all(split_dir)?;
                let base_module = infer::infer_lean_module(split_dir).unwrap_or_else(|_| {
                    let dir_name = split_dir
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or(fn_name);
                    format!("{}.{}", namespace, dir_name)
                });
                let split_cfg = arm_split::ArmSplitEmitConfig {
                    base_module: &base_module,
                    namespace: &namespace,
                    decomp_import: decomp_imp,
                    fn_name,
                    debug_name: &atom.debug_name,
                    pure_emitted: emit_pure,
                    monadic_emitted: emit_monadic,
                    high_emitted: emit_pure_high || emit_monadic_high,
                    v2: cli.v2,
                };
                let emitted = arm_split::emit_arm_split_modules(&ir, &split_cfg, cli.max_arms);
                let mut split_outs = Vec::with_capacity(emitted.arm_files.len() + 2);
                let common_path = split_dir.join(&emitted.common_file.0);
                config::write_if_changed(&common_path, &emitted.common_file.1)?;
                split_outs.push(common_path);
                for (fname, content) in &emitted.arm_files {
                    let arm_path = split_dir.join(fname);
                    config::write_if_changed(&arm_path, content)?;
                    split_outs.push(arm_path);
                }
                let dispatch_path = split_dir.join(&emitted.dispatch_file.0);
                config::write_if_changed(&dispatch_path, &emitted.dispatch_file.1)?;
                split_outs.push(dispatch_path);
                if !cli.quiet {
                    eprint!("{}", arm_split::format_arm_split_summary(&emitted.plan));
                }
                Ok(split_outs)
            };

            if cli.shards > 1 {
                let out_path = cli.out.as_ref().ok_or_else(|| {
                    anyhow::anyhow!("--shards {} requires --out <path>", cli.shards)
                })?;
                let shard_mod_prefix =
                    infer_shard_mod_prefix(out_path, cli.namespace.as_deref())?;
                let sharded = emit::emit_fn_lean_sharded_with_module(
                    &emit_cfg,
                    &shard_mod_prefix,
                    &bytes,
                    &mach,
                    &hints,
                    &ir,
                    &fn_opts,
                    cli.shards,
                )?;
                let top_src = append_section_before_end_ns(
                    &sharded.top,
                    &namespace,
                    &extra_high_section,
                )?;
                let shard_dir = out_path.with_extension("");
                let mut written_outs = Vec::with_capacity(sharded.shards.len() + 2);
                let meta_path = shard_dir.join("Meta.lean");
                config::write_if_changed(&meta_path, &sharded.meta)?;
                written_outs.push(meta_path);
                let actual_shards = sharded.shards.len();
                for (si, code) in sharded.shards.into_iter().enumerate() {
                    let shard_path = shard_dir.join(format!("Shard{}.lean", si));
                    config::write_if_changed(&shard_path, &code)?;
                    written_outs.push(shard_path);
                }
                config::cleanup_stale_shards(out_path, Some(actual_shards))?;
                config::write_if_changed(out_path, &top_src)?;
                written_outs.push(out_path.clone());
                if want_skeleton {
                    let decomp_imp = infer_decomp_import();
                    let skel = build_skeleton(&decomp_imp);
                    let skel_path = cli.skeleton_out.clone().unwrap_or_else(|| {
                        let stem = out_path
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or(fn_name);
                        let proof_stem = stem
                            .strip_suffix("Decomp")
                            .map(|b| format!("{}Proof", b))
                            .unwrap_or_else(|| format!("{}Proof", stem));
                        out_path.with_file_name(format!("{}.lean", proof_stem))
                    });
                    if let Some(parent) = skel_path.parent() {
                        fs::create_dir_all(parent)?;
                    }
                    fs::write(&skel_path, skel)?;
                }
                if cli.split_arms.is_some() {
                    let split_outs = emit_arm_split_if_requested(&shard_mod_prefix)?;
                    written_outs.extend(split_outs);
                }
                return Ok(written_outs);
            }

            let emitted = emit::emit_fn_lean_module_with_options(
                &emit_cfg,
                &bytes,
                &mach,
                &hints,
                &ir,
                &fn_opts,
            )?;
            let emitted = append_section_before_end_ns(&emitted, &namespace, &extra_high_section)?;

            if want_skeleton {
                let decomp_imp = infer_decomp_import();
                skeleton_src = Some(build_skeleton(&decomp_imp));
            }
            if cli.split_arms.is_some() {
                let decomp_imp = cli
                    .out
                    .as_deref()
                    .and_then(|p| infer_shard_mod_prefix(p, cli.namespace.as_deref()).ok())
                    .unwrap_or_else(&infer_decomp_import);
                arm_split_outs = emit_arm_split_if_requested(&decomp_imp)?;
            }
            emitted
        }
    };

    let mut written_outs = Vec::new();
    if let Some(out_path) = &cli.out {
        config::cleanup_stale_shards(out_path, None)?;
        config::write_if_changed(out_path, &lean_src)?;
        written_outs.push(out_path.clone());
    } else {
        print!("{}", lean_src);
    }
    written_outs.extend(arm_split_outs);

    if let Some(skel) = skeleton_src {
        if let Some(skel_path) = &cli.skeleton_out {
            if let Some(parent) = skel_path.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(skel_path, skel)?;
        } else if let Some(out_path) = &cli.out {
            let stem = out_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or(fn_name);
            let proof_stem = stem
                .strip_suffix("Decomp")
                .map(|b| format!("{}Proof", b))
                .unwrap_or_else(|| format!("{}Proof", stem));
            let skel_path = out_path.with_file_name(format!("{}.lean", proof_stem));
            if let Some(parent) = skel_path.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(&skel_path, skel)?;
        } else {
            println!("\n-- === Proof Skeleton (--emit-skeleton) ===\n");
            print!("{}", skel);
        }
    }
    Ok(written_outs)
}

fn synth_report_to_skeleton_hints(
    report: &inv_synth::FnSynthReport,
    lenses_available: bool,
) -> Vec<skeleton_emit::SkeletonLoopInvHint> {
    report
        .loops
        .iter()
        .map(|lp| skeleton_emit::SkeletonLoopInvHint {
            header_block: lp.header_block,
            state_var_names: lp.state_var_names.clone(),
            clauses: lp
                .invariants
                .iter()
                .filter(|inv| {
                    lenses_available
                        || !matches!(
                            inv.kind,
                            inv_synth::CandidateKind::UnchangedStructField { .. }
                        )
                })
                .map(|inv| skeleton_emit::SkeletonInvClause {
                    lean_prop: inv.lean_prop.clone(),
                    z3_inductive: inv.provenance == inv_synth::InvariantProvenance::Z3Inductive,
                    requires_no_wrap: inv.requires_no_wrap,
                })
                .collect(),
            measure_lean: lp.measure.as_ref().map(|m| m.lean_expr.clone()),
            measure_z3_verified: lp.measure.as_ref().is_some_and(|m| m.z3_verified),
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn build_interproc_skeleton_hints(
    atoms_path: &std::path::Path,
    atoms: &[atoms::ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &atoms::RodataStore,
    lean_dir: &std::path::Path,
    atom_ident: &str,
    mach: &fn_lift::FnMachCfg,
    ir: &lift::IrFn,
    dwarf_hints: Option<&dwarf_hints::DwarfHints>,
    dwarf_idx: &dwarf::DwarfIndex,
    oracle_idx: &llvm_oracle::OracleIndex,
    max_block_insns: usize,
    shared_lenses_import: Option<&str>,
    shared_lenses_namespace: Option<&str>,
) -> skeleton_emit::InterprocSkeletonHints {
    let parsed = plan::ParsedFile::from_parts(
        atoms.to_vec(),
        export_map.clone(),
        rodata.clone(),
        lean_dir.to_path_buf(),
    );
    let roots = [atom_ident.to_string()];
    let plan_opts = plan::PlanOptions {
        atoms_path,
        roots: &roots,
        dwarf_hints,
        dwarf_index: Some(dwarf_idx),
        oracle_index: (!oracle_idx.is_empty()).then_some(oracle_idx),
        max_block_insns,
    };
    let mut out = skeleton_emit::InterprocSkeletonHints {
        shared_lenses_import: shared_lenses_import.map(str::to_string),
        shared_lenses_namespace: shared_lenses_namespace
            .or(shared_lenses_import)
            .map(str::to_string),
        ..Default::default()
    };

    let crate_plan = plan::build_crate_plan(&parsed, &plan_opts).ok();
    if let Some(cp) = crate_plan.as_ref()
        && let Some(node) = cp.nodes.get(atom_ident)
    {
        out.param_access = node
            .params
            .iter()
            .map(|p| {
                let acc = match &p.access {
                    plan::ParamAccessMode::Scalar => skeleton_emit::SkeletonParamAccess::Scalar,
                    plan::ParamAccessMode::ReadOnlyPtr => {
                        skeleton_emit::SkeletonParamAccess::ReadOnlyPtr
                    }
                    plan::ParamAccessMode::ReadWritePtr => {
                        skeleton_emit::SkeletonParamAccess::ReadWritePtr
                    }
                    plan::ParamAccessMode::StructReadOnly(s) => {
                        skeleton_emit::SkeletonParamAccess::StructReadOnly(s.clone())
                    }
                    plan::ParamAccessMode::StructReadWrite(s) => {
                        skeleton_emit::SkeletonParamAccess::StructReadWrite(s.clone())
                    }
                };
                (p.index, acc)
            })
            .collect();
        out.disjoint_rw_pairs = node.disjoint_rw_pairs.clone();
    }

    // Collect `SymId`s actually invoked via `Op::Call` or `Term::TailCall`.
    let mut called_sym_ids: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    for blk in &ir.blocks {
        for op in &blk.ops {
            if let lift::Op::Call { sym, .. } = op {
                called_sym_ids.insert(*sym);
            }
        }
        if let lift::Term::TailCall { sym_id, .. } = &blk.term {
            called_sym_ids.insert(*sym_id);
        }
    }

    // Preserve exact `mach.sym_sigs` positional `SymId` order (including non-call `SymAddr` slots).
    let mut ordered_sigs: Vec<&fn_lift::CallSig> = mach.sym_sigs.iter().collect();
    ordered_sigs.sort_by_key(|cs| cs.sym_id);
    out.callees = ordered_sigs
        .into_iter()
        .map(|cs| {
            let sym = match &cs.target {
                atoms::TargetRef::Sym { name, .. } => name.clone(),
                atoms::TargetRef::Atom { id_expr, .. } => id_expr
                    .rsplit('.')
                    .next()
                    .unwrap_or(id_expr)
                    .strip_suffix("AtomId")
                    .unwrap_or(id_expr)
                    .to_string(),
            };
            let is_call = called_sym_ids.contains(&cs.sym_id);
            let stack_need = if !is_call {
                0
            } else {
                let target_atom = match &cs.target {
                    atoms::TargetRef::Sym { name, .. } => export_map
                        .get(name)
                        .cloned()
                        .or_else(|| atoms.iter().find(|a| a.ident == *name).map(|a| a.ident.clone())),
                    atoms::TargetRef::Atom { id_expr, .. } => {
                        let stem = id_expr
                            .rsplit('.')
                            .next()
                            .unwrap_or(id_expr)
                            .strip_suffix("AtomId")
                            .unwrap_or(id_expr);
                        atoms
                            .iter()
                            .find(|a| a.ident == stem)
                            .map(|a| a.ident.clone())
                    }
                };
                let raw_need = target_atom
                    .as_deref()
                    .and_then(|tid| crate_plan.as_ref().and_then(|cp| cp.nodes.get(tid)))
                    .map(|cn| cn.frame_size.saturating_add(cn.max_callee_stack))
                    .unwrap_or(0);
                if raw_need == 0 {
                    0
                } else {
                    (raw_need + 15) & !15
                }
            };
            skeleton_emit::SkeletonCalleeInfo {
                sym,
                arg_count: cs.arg_count,
                ret_count: cs.ret_count,
                stack_need,
                is_call,
                uses_sret: cs.uses_sret || mach.sret_syms.contains(&cs.sym_id),
            }
        })
        .collect();

    out
}

fn infer_shard_mod_prefix(
    out_path: &std::path::Path,
    explicit_namespace: Option<&str>,
) -> Result<String> {
    let ns = explicit_namespace.map(str::trim).filter(|s| !s.is_empty());
    let stem = out_path.file_stem().and_then(|s| s.to_str());
    if let (Some(ns), Some(stem)) = (ns, stem) {
        if ns.rsplit('.').next() == Some(stem) {
            return Ok(ns.to_string());
        }
    }
    match infer::infer_lean_module(out_path) {
        Ok(inferred) => {
            if !inferred.contains('.') {
                if let (Some(ns), Some(stem)) = (ns, stem) {
                    return Ok(format!("{}.{}", ns, stem));
                }
            }
            Ok(inferred)
        }
        Err(e) => {
            if let (Some(ns), Some(stem)) = (ns, stem) {
                Ok(format!("{}.{}", ns, stem))
            } else {
                Err(e)
            }
        }
    }
}

fn append_section_before_end_ns(lean_src: &str, namespace: &str, section: &str) -> Result<String> {
    if section.is_empty() {
        return Ok(lean_src.to_string());
    }
    let end_marker = format!("end {}\n", namespace);
    if let Some(prefix) = lean_src.strip_suffix(&end_marker) {
        let mut out = String::with_capacity(lean_src.len() + section.len());
        out.push_str(prefix);
        out.push_str(section);
        out.push_str(&end_marker);
        Ok(out)
    } else {
        bail!(
            "internal error: emitted Lean module did not end with `end {}`",
            namespace
        );
    }
}

struct LiftedEquivSide {
    ir: lift::IrFn,
    meta: equiv_emit::EquivFnMeta,
    atom_namespace: Option<String>,
}

fn lift_atom_for_equiv(
    atoms_path: &std::path::Path,
    atom_query: &str,
    fn_name_override: Option<&str>,
    atom_expr_override: Option<&str>,
    cli: &Cli,
    cache: &mut BatchCache,
) -> Result<LiftedEquivSide> {
    let (atoms_ref, export_map_ref, rodata_ref) = cache.load_atoms(atoms_path)?;
    let atoms = atoms_ref.clone();
    let export_map = export_map_ref.clone();
    let rodata = rodata_ref.clone();
    let atom = atoms::find_atom_with_exports(&atoms, &export_map, atom_query)?;
    let lean_dir = atoms_path
        .parent()
        .unwrap_or_else(|| std::path::Path::new("."));
    let bytes = atom.load_bytes(lean_dir)?;
    let dwarf_idx = cache
        .load_dwarf(atoms_path, &cli.dwarf_paths, cli.no_dwarf)?
        .clone();
    let oracle_idx = cache.load_oracle(atoms_path, &cli.oracle_paths)?.clone();

    let (explicit_args, explicit_vargs) = match cli.args.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let va = if p.vregs.is_empty() && !p.gprs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), va)
        }
        None => (None, None),
    };
    let (explicit_ret, explicit_ret_vregs) = match cli.ret.as_deref() {
        Some(s) => {
            let p = parse_reg_list(s)?;
            let vr = if p.vregs.is_empty() {
                None
            } else {
                Some(p.vregs)
            };
            (Some(p.gprs), vr)
        }
        None => (None, None),
    };
    let explicit_call_sigs = parse_call_sigs(&cli.call_sigs)?;
    let explicit_indirect_sigs = parse_indirect_sigs(&cli.indirect_sigs)?;
    let user_allocas = parse_allocas(&cli.allocas)?;
    let unreachable_blocks: std::collections::BTreeSet<usize> =
        cli.unreachable_blocks.iter().copied().collect();

    let abi = infer::infer_fn_abi_with_vregs(
        atom,
        &bytes,
        &atoms,
        &export_map,
        &rodata,
        lean_dir,
        &dwarf_idx,
        &oracle_idx,
        explicit_args,
        explicit_vargs,
        explicit_ret,
        explicit_ret_vregs,
        &explicit_call_sigs,
        &explicit_indirect_sigs,
        cli.max_block_insns,
        &cli.noreturn_syms,
        cli.entry_offset,
        &unreachable_blocks,
    )?;

    let self_target = atoms::TargetRef::Atom {
        id_expr: format!("{}AtomId", atom.ident),
        sec_off: cli.entry_offset as u64,
    };
    let self_sig = abi
        .call_sigs
        .iter()
        .find(|cs| cs.target == self_target)
        .cloned()
        .unwrap_or_else(|| fn_lift::CallSig {
            sym_id: abi.call_sigs.len(),
            target: self_target,
            arg_count: abi
                .entry_args
                .iter()
                .copied()
                .filter(|&r| r < 8)
                .map(|r| r as usize + 1)
                .max()
                .unwrap_or(0),
            ret_count: abi.ret_regs.len(),
            varg_count: abi
                .entry_vargs
                .iter()
                .copied()
                .filter(|&v| v < 8)
                .map(|v| v as usize + 1)
                .max()
                .unwrap_or(0),
            vret_count: abi.ret_vregs.len(),
            uses_sret: abi.entry_args.contains(&8),
            sret_override: None,
        });
    let mut mach = fn_lift::build_fn_mach_cfg_with_overrides(
        &bytes,
        &atom.relocs,
        &abi.call_sigs,
        &abi.indirect_sigs,
        cli.max_block_insns,
        &abi.extra_noreturn,
        &abi.override_returning,
        &rodata,
        Some(&self_sig),
        cli.entry_offset,
        &unreachable_blocks,
    )?;
    let dwarf_locals = abi
        .matched_dwarf
        .as_ref()
        .map(|d| d.stack_locals.as_slice())
        .unwrap_or(&[]);
    let layout = fn_lift::infer_frame_layout_with_dwarf(
        &mach,
        cli.max_callee_stack,
        &user_allocas,
        dwarf_locals,
    )?;
    let hints = fn_lift::compute_fn_hints_with_masks_and_vregs(
        &mut mach,
        layout,
        &abi.entry_args,
        &abi.entry_vargs,
        &abi.ret_regs,
        &abi.ret_vregs,
    )?;
    let ir = fn_lift::lift_fn(&mach, &hints)?;

    let fn_name = fn_name_override.unwrap_or(&atom.ident);
    let default_expr = format!("{}Atom", atom.ident);
    let atom_expr = atom_expr_override.unwrap_or(&default_expr);
    let meta = equiv_emit::EquivFnMeta::from_lifted(fn_name, atom_expr, &mach, &hints, &ir);

    Ok(LiftedEquivSide {
        ir,
        meta,
        atom_namespace: atom.namespace.clone(),
    })
}

fn default_decomp_import_from_atom_mod(atom_mod: &str, fn_name: &str) -> String {
    let mut upper = String::new();
    let mut cap_next = true;
    for ch in fn_name.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                upper.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                upper.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if upper.is_empty() {
        upper.push_str("Fn");
    }
    let prefix = match atom_mod.rsplit_once('.') {
        Some((p, _)) => p,
        None => atom_mod,
    };
    if prefix.is_empty() {
        format!("{}Decomp", upper)
    } else {
        format!("{}.{}Decomp", prefix, upper)
    }
}

fn run_prove_equiv(cli: &Cli, cache: &mut BatchCache) -> Result<Vec<PathBuf>> {
    let bin_atoms_path = cli
        .atoms
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("--prove-equiv requires `--atoms <BIN_ATOMS>`"))?;
    let bin_atom_query = cli
        .atom
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("--prove-equiv requires `--atom <BIN_ATOM>`"))?;
    let src_atoms_path = cli.src_atoms.as_ref().unwrap_or(bin_atoms_path);
    let src_atom_query = cli
        .src_atom
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("--prove-equiv requires `--src-atom <SRC_ATOM>`"))?;

    let src = lift_atom_for_equiv(
        src_atoms_path,
        src_atom_query,
        cli.src_fn_name.as_deref(),
        None,
        cli,
        cache,
    )
    .with_context(|| {
        format!(
            "failed to lift source atom `{}` from `{}`",
            src_atom_query,
            src_atoms_path.display()
        )
    })?;
    let bin = lift_atom_for_equiv(
        bin_atoms_path,
        bin_atom_query,
        cli.bin_fn_name.as_deref(),
        cli.atom_expr.as_deref(),
        cli,
        cache,
    )
    .with_context(|| {
        format!(
            "failed to lift binary atom `{}` from `{}`",
            bin_atom_query,
            bin_atoms_path.display()
        )
    })?;

    let analysis = equiv_emit::analyze_equiv_pair(&src.ir, &src.meta, &bin.ir, &bin.meta)?;

    if cli.z3_check {
        match equiv_emit::z3_check_acyclic_pure(&src.ir, &bin.ir) {
            equiv_emit::Z3CheckResult::Equivalent => {
                if !cli.quiet {
                    eprintln!("arm64-decompile --prove-equiv: z3 pre-check PASSED (unsat)");
                }
            }
            equiv_emit::Z3CheckResult::Counterexample(cex) => {
                bail!(
                    "--prove-equiv --z3-check found a counterexample between `{}` and `{}`: {}",
                    src.meta.fn_name,
                    bin.meta.fn_name,
                    cex
                );
            }
            equiv_emit::Z3CheckResult::Skipped(reason) => {
                if !cli.quiet {
                    eprintln!("arm64-decompile --prove-equiv: z3 pre-check skipped ({})", reason);
                }
            }
        }
    }

    let src_atom_import = match cli.src_import.clone() {
        Some(imp) => imp,
        None => infer::infer_lean_module(src_atoms_path).unwrap_or_default(),
    };
    let bin_atom_import = match cli.atom_import.clone() {
        Some(imp) => imp,
        None => infer::infer_lean_module(bin_atoms_path).unwrap_or_default(),
    };
    let src_decomp_import = cli.src_decomp_import.clone().unwrap_or_else(|| {
        default_decomp_import_from_atom_mod(&src_atom_import, &src.meta.fn_name)
    });
    let bin_decomp_import = cli.bin_decomp_import.clone().unwrap_or_else(|| {
        default_decomp_import_from_atom_mod(&bin_atom_import, &bin.meta.fn_name)
    });

    let namespace = match cli.namespace.clone() {
        Some(ns) => ns,
        None => match &cli.out {
            Some(out_path) => infer::infer_lean_module(out_path)?,
            None => "VDec.Equiv".to_string(),
        },
    };
    let cert_name = cli
        .fn_name
        .as_deref()
        .unwrap_or(&bin.meta.fn_name)
        .to_string();

    let read_lean_namespace = |mod_name: &str, preferred_dir: Option<&std::path::Path>| -> Option<String> {
        let rel_path = PathBuf::from(format!("{}.lean", mod_name.replace('.', "/")));
        let mut candidates: Vec<PathBuf> = vec![rel_path.clone()];
        let leaf = format!("{}.lean", mod_name.rsplit('.').next().unwrap_or(mod_name));
        if let Some(dir) = preferred_dir {
            for anc in dir.ancestors() {
                candidates.push(anc.join(&rel_path));
            }
            candidates.push(dir.join(&leaf));
            candidates.push(dir.join("VDec").join(&leaf));
        }
        if let Some(out_dir) = cli.out.as_deref().and_then(|p| p.parent()) {
            candidates.push(out_dir.join(&leaf));
        }
        for path in candidates {
            if let Ok(text) = fs::read_to_string(&path) {
                for line in text.lines() {
                    let trimmed = line.trim();
                    if let Some(rest) = trimmed.strip_prefix("namespace ") {
                        let ns = rest.trim();
                        if !ns.is_empty() {
                            return Some(ns.to_string());
                        }
                    }
                }
            }
        }
        let trimmed = mod_name.trim();
        if !trimmed.is_empty() {
            Some(trimmed.to_string())
        } else {
            None
        }
    };
    let src_decomp_ns = read_lean_namespace(&src_decomp_import, src_atoms_path.parent());
    let bin_decomp_ns = read_lean_namespace(&bin_decomp_import, bin_atoms_path.parent());
    let same_fn_diff_decomp = src.meta.fn_name == bin.meta.fn_name
        && src_decomp_ns.as_deref().unwrap_or(&src_decomp_import)
            != bin_decomp_ns.as_deref().unwrap_or(&bin_decomp_import);
    let same_atom_diff_ns = src.meta.atom_expr == bin.meta.atom_expr
        && src.atom_namespace.is_some()
        && bin.atom_namespace.is_some()
        && src.atom_namespace != bin.atom_namespace;

    let mut bin_meta = bin.meta;
    if same_atom_diff_ns && !bin_meta.atom_expr.contains('.') {
        if let Some(bns) = bin.atom_namespace.as_deref() {
            bin_meta.atom_expr = format!("{}.{}", bns, bin_meta.atom_expr);
        }
    }

    let mut extra_opens = cli.extra_opens.clone();
    let mut open_cands: Vec<Option<&str>> = Vec::new();
    if !same_atom_diff_ns {
        open_cands.push(src.atom_namespace.as_deref());
        open_cands.push(bin.atom_namespace.as_deref());
    }
    if !same_fn_diff_decomp {
        open_cands.push(src_decomp_ns.as_deref());
        open_cands.push(bin_decomp_ns.as_deref());
    }
    for cand in open_cands.into_iter().flatten() {
        if cand != namespace && !cand.is_empty() && !extra_opens.iter().any(|o| o == cand) {
            extra_opens.push(cand.to_string());
        }
    }

    let emit_cfg = equiv_emit::EquivEmitConfig {
        namespace: &namespace,
        cert_name: &cert_name,
        src_decomp_import: &src_decomp_import,
        bin_decomp_import: &bin_decomp_import,
        src_decomp_ns: src_decomp_ns.as_deref(),
        bin_decomp_ns: bin_decomp_ns.as_deref(),
        extra_imports: &cli.extra_imports,
        extra_opens: &extra_opens,
    };
    let lean_src = equiv_emit::emit_equiv_module(
        &emit_cfg,
        &src.ir,
        &src.meta,
        &bin.ir,
        &bin_meta,
        &analysis,
    );

    if !cli.quiet {
        eprintln!(
            "arm64-decompile --prove-equiv: `{}` vs `{}` -> {:?} ({})",
            src.meta.fn_name, bin_meta.fn_name, analysis.strategy, namespace
        );
    }

    let mut written_outs = Vec::new();
    if let Some(out_path) = &cli.out {
        config::write_if_changed(out_path, &lean_src)?;
        written_outs.push(out_path.clone());
    } else {
        print!("{}", lean_src);
    }
    Ok(written_outs)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut bs = Vec::with_capacity(words.len() * 4);
        for &w in words {
            bs.extend_from_slice(&w.to_le_bytes());
        }
        bs
    }

    fn fmt_inline_bytes(words: &[u32]) -> String {
        words_to_bytes(words)
            .into_iter()
            .map(|b| format!("0x{:02x}#8", b))
            .collect::<Vec<_>>()
            .join(", ")
    }

    #[test]
    fn decompiles_leaf_byte_scan_loop() {
        // Synthetic frameless byte-scanning loop (`scan_byte(ptr: x0, len: x1) -> count: x0`):
        //   mov x8, xzr; cbz x1, +24
        //   loop: ldrb w9, [x0], #1; cmp w9, #10; cinc x8, x8, eq; subs x1, x1, #1; b.ne loop
        //   exit: mov x0, x8; ret
        let words = [
            0xaa1f03e8u32, // mov x8, xzr
            0xb40000c1,    // cbz x1, #24
            0x38401409,    // ldrb w9, [x0], #1
            0x7100293f,    // cmp w9, #10
            0x9a881508,    // cinc x8, x8, eq
            0xf1000421,    // subs x1, x1, #1
            0x54ffff81,    // b.ne #-16
            0xaa0803e0,    // mov x0, x8
            0xd65f03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let mach = cfg::build_mach_cfg(&bs).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        let hints = cfg::compute_leaf_hints(&mach, &[0, 1], &[0]).unwrap();
        let ir = lift::lift_leaf(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 3);
        assert_eq!(ir.params.len(), 2);
        assert_eq!(ir.ret_tys.len(), 1);

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "scan_byte",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.scan_byteAtom",
            debug_name: ".text.scan_byte",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_lean_module(&emit_cfg, &mach, &hints, &ir);
        assert!(emitted.contains("public import ProofLib.VDec.Lift.LeafSound"));
        assert!(emitted.contains("public import MyLib.Generated.MyLibAtoms"));
        assert!(emitted.contains("open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift"));
        assert!(emitted.contains("checkLeafDecompiled MyLib.scan_byteAtom"));
    }

    #[test]
    fn decompiles_leaf_inplace_transform() {
        // Synthetic void-returning 5-block leaf loop (`transform_bytes(ptr: x0, len: x1)`).
        let words = [
            0xb50000a1u32, // cbnz x1, #20
            0xd65f03c0,    // ret
            0xf1000421,    // subs x1, x1, #1
            0x91000400,    // add x0, x0, #1
            0x54ffffa0,    // b.eq #-12
            0x39400008,    // ldrb w8, [x0]
            0x51018509,    // sub w9, w8, #97
            0x7100653f,    // cmp w9, #25
            0x54ffff48,    // b.hi #-24
            0x51008108,    // sub w8, w8, #32
            0x39000008,    // strb w8, [x0]
            0x17fffff7,    // b #-36
        ];
        let bs = words_to_bytes(&words);
        let mach = cfg::build_mach_cfg(&bs).unwrap();
        assert_eq!(mach.blocks.len(), 5);
        let hints = cfg::compute_leaf_hints(&mach, &[0, 1], &[]).unwrap();
        let ir = lift::lift_leaf(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 5);
        assert_eq!(ir.params.len(), 2);
        assert_eq!(ir.ret_tys.len(), 0);
    }

    #[test]
    fn decompiles_frame_alloca_and_call26_fn_mode() {
        // Synthetic function `widget_dispatch(len: x0) -> x0`:
        //   64B frame: [0..16) saved x29/x30, [16..48) 32B escaped alloca, [48..64) saved x19/x20.
        //   Calls `.sym "fill_buf" false` (2 args -> 1 ret) and `.atom helperAtomId 0` (2 args -> 1 ret).
        let words = [
            0xa9bc7bfdu32, // 0x00: stp x29, x30, [sp, #-64]!
            0xa90353f3,    // 0x04: stp x19, x20, [sp, #48]
            0xaa0003f3,    // 0x08: mov x19, x0
            0x910043e0,    // 0x0c: add x0, sp, #16        (escaped 32B alloca)
            0xaa1303e1,    // 0x10: mov x1, x19
            0x94000000,    // 0x14: bl #0                  (.call26 -> sym "fill_buf")
            0xaa0003f4,    // 0x18: mov x20, x0
            0x910043e0,    // 0x1c: add x0, sp, #16
            0xaa1403e1,    // 0x20: mov x1, x20
            0x94000000,    // 0x24: bl #0                  (.call26 -> atom helperAtomId 0)
            0x8b140000,    // 0x28: add x0, x0, x20
            0xa94353f3,    // 0x2c: ldp x19, x20, [sp, #48]
            0xa8c47bfd,    // 0x30: ldp x29, x30, [sp], #64
            0xd65f03c0,    // 0x34: ret
        ];
        let atoms_src = format!(
            r#"
namespace MyLib
@[expose] def widget_dispatchAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.widget_dispatch",
  bytes := [{}],
  relocs := [
    {{ offset := 20, kind := .call26, target := .sym "fill_buf" false, addend := 0 }},
    {{ offset := 36, kind := .call26, target := .atom helperAtomId 0, addend := 0 }}
  ]
}}
"#,
            fmt_inline_bytes(&words)
        );
        let parsed = atoms::parse_atoms_str(&atoms_src).unwrap();
        let atom = atoms::find_atom(&parsed, "widget_dispatchAtom").unwrap();
        assert_eq!(atom.namespace.as_deref(), Some("MyLib"));
        assert_eq!(atom.relocs.len(), 2);
        let bs = atom.load_bytes(std::path::Path::new(".")).unwrap();
        assert_eq!(bs.len(), words.len() * 4);

        let sigs = parse_call_sigs(&[
            "fill_buf:2:1".into(),
            "atom:helperAtomId:2:1".into(),
        ])
        .unwrap();
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &atom.relocs, &sigs, &no_indirect).unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 16, &[]).unwrap();
        assert_eq!(lay.frame_size, 64);
        assert_eq!(lay.alloca_sizes(), vec![32]);

        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.allocas, vec![32]);
        assert_eq!(ir.params.len(), 1);
        assert_eq!(ir.ret_tys.len(), 1);

        let extra_opens = vec!["MyLib".to_string()];
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_dispatch",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_dispatchAtom",
            debug_name: &atom.debug_name,
            extra_imports: &[],
            extra_opens: &extra_opens,
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains("open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift MyLib"));
        assert!(emitted.contains(".call26 0 (.sym \"fill_buf\" false) 2 1"));
        assert!(emitted.contains(".call26 1 (.atom helperAtomId 0) 2 1"));
        assert!(emitted.contains(".allocaAddr 0 0"));
    }

    #[test]
    fn decompiles_neon_simd_and_undef64_merge_fn_mode() {
        // Synthetic 8-lane NEON SIMD probe + conditional CFG merge materializing `Op.undef64`:
        //   Block 0: cbz x1, #44 -> Block 2 (x8 undefined along taken edge -> Op::Undef64)
        //   Block 1: ldr d0, [x0]; dup v1.8b, w2; cmeq v2.8b, v0.8b, v1.8b;
        //            cmlt v3.8b, v0.8b, #0; umaxv b4, v3.8b;
        //            fmov x8, d2; fmov x9, d4; rbit x8, x8; clz x8, x8; add x8, x8, x9
        //   Block 2: cmp x1, #0; csel x0, xzr, x8, eq; ret
        let words = [
            0xb4000161u32, // 0x00: cbz x1, #44 -> 0x2c
            0xfd400000,    // 0x04: ldr d0, [x0]
            0x0e010c41,    // 0x08: dup v1.8b, w2
            0x2e218c02,    // 0x0c: cmeq v2.8b, v0.8b, v1.8b
            0x0e20a803,    // 0x10: cmlt v3.8b, v0.8b, #0
            0x2e30a864,    // 0x14: umaxv b4, v3.8b
            0x9e660048,    // 0x18: fmov x8, d2
            0x9e660089,    // 0x1c: fmov x9, d4
            0xdac00108,    // 0x20: rbit x8, x8
            0xdac01108,    // 0x24: clz x8, x8
            0x8b090108,    // 0x28: add x8, x8, x9
            0xf100003f,    // 0x2c: cmp x1, #0
            0x9a8803e0,    // 0x30: csel x0, xzr, x8, eq
            0xd65f03c0,    // 0x34: ret
        ];
        let bs = words_to_bytes(&words);
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.frame_size, 0);
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1, 2], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 3);
        assert!(ir.blocks[0].ops.iter().any(|op| matches!(op, lift::Op::Undef64)));

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "scan_neon",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.scan_neonAtom",
            debug_name: ".text.scan_neon",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains(".loadD "));
        assert!(emitted.contains(".dup8b"));
        assert!(emitted.contains(".cmeq8b"));
        assert!(emitted.contains(".cmltZero8b"));
        assert!(emitted.contains(".umaxv8b"));
        assert!(emitted.contains(".fmov64FromD"));
        assert!(emitted.contains(".rbit64"));
        assert!(emitted.contains(".clz64"));
        assert!(emitted.contains(".undef64"));
    }

    #[test]
    fn decompiles_adrp_add_and_ldst_lo12_rmw_fn_mode() {
        // Synthetic function combining:
        //   - adjacent 8-byte `.adrpAdd` pair for `g_table`
        //   - standalone `.adrpPage` + `.ldst64Lo12` load/store RMW reusing page reg `x10`
        //   - standalone `.adrpPage` + `.ldst32Lo12` load/store RMW reusing page reg `x12`
        let words = [
            0x90000008u32, // 0x00: adrp x8, #0          (.adrpHi21 -> g_table)
            0x91000108,    // 0x04: add x8, x8, #0       (.addLo12 -> g_table; paired!)
            0xf9400109,    // 0x08: ldr x9, [x8]
            0x9000000a,    // 0x0c: adrp x10, #0         (.adrpHi21 -> g_counter64)
            0xf940014b,    // 0x10: ldr x11, [x10, #0]   (.ldst64Lo12 -> g_counter64)
            0x8b09016b,    // 0x14: add x11, x11, x9
            0xf900014b,    // 0x18: str x11, [x10, #0]   (.ldst64Lo12 -> g_counter64)
            0x9000000c,    // 0x1c: adrp x12, #0         (.adrpHi21 -> g_counter32)
            0xb940018d,    // 0x20: ldr w13, [x12, #0]   (.ldst32Lo12 -> g_counter32)
            0x110005ad,    // 0x24: add w13, w13, #1
            0xb900018d,    // 0x28: str w13, [x12, #0]   (.ldst32Lo12 -> g_counter32)
            0x8b000160,    // 0x2c: add x0, x11, x0
            0xd65f03c0,    // 0x30: ret
        ];
        let bs = words_to_bytes(&words);
        let sym = |name: &str| atoms::TargetRef::Sym {
            name: name.into(),
            weak: false,
        };
        let relocs = vec![
            atoms::ParsedReloc {
                offset: 0x00,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(sym("g_table")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x04,
                kind: atoms::RelocKind::AddLo12,
                target: Some(sym("g_table")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x0c,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(sym("g_counter64")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x10,
                kind: atoms::RelocKind::Ldst64Lo12,
                target: Some(sym("g_counter64")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x18,
                kind: atoms::RelocKind::Ldst64Lo12,
                target: Some(sym("g_counter64")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x1c,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(sym("g_counter32")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x20,
                kind: atoms::RelocKind::Ldst32Lo12,
                target: Some(sym("g_counter32")),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x28,
                kind: atoms::RelocKind::Ldst32Lo12,
                target: Some(sym("g_counter32")),
                addend: 0,
            },
        ];
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &relocs, &[], &no_indirect).unwrap();

        let mut adrp_add_count = 0usize;
        let mut adrp_page_count = 0usize;
        let mut ldst64_count = 0usize;
        let mut ldst32_count = 0usize;
        let mut total_bytes = 0usize;
        let mut total_mach_insts = 0usize;
        for b in &mach.blocks {
            total_bytes += b.total_byte_len();
            for mi in b.insts.iter().chain(b.term.iter()) {
                total_mach_insts += 1;
                match mi.reloc {
                    fn_lift::RelocExpect::AdrpAdd { .. } => adrp_add_count += 1,
                    fn_lift::RelocExpect::AdrpPage { .. } => adrp_page_count += 1,
                    fn_lift::RelocExpect::LdstLo12 {
                        kind: atoms::RelocKind::Ldst64Lo12,
                        ..
                    } => ldst64_count += 1,
                    fn_lift::RelocExpect::LdstLo12 {
                        kind: atoms::RelocKind::Ldst32Lo12,
                        ..
                    } => ldst32_count += 1,
                    _ => {}
                }
            }
        }
        assert_eq!(total_bytes, words.len() * 4);
        assert_eq!(total_mach_insts, words.len() - 1); // 1 adjacent adrp+add merged into 1 8-byte inst
        assert_eq!(adrp_add_count, 1);
        assert_eq!(adrp_page_count, 2);
        assert_eq!(ldst64_count, 2);
        assert_eq!(ldst32_count, 2);
        assert_eq!(mach.sym_sigs.len(), 3);

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.params.len(), 1);
        assert_eq!(ir.ret_tys.len(), 1);

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "global_rmw",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.global_rmwAtom",
            debug_name: ".text.global_rmw",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains(".adrpAdd 0 (.sym \"g_table\" false) 0 (.gpr 8#5)"));
        assert!(emitted.contains(".adrpPage 1 (.sym \"g_counter64\" false) (0) (.gpr 10#5)"));
        assert!(emitted.contains(".adrpPage 2 (.sym \"g_counter32\" false) (0) (.gpr 12#5)"));
        assert!(emitted.contains(".ldstLo12 1 "));
        assert!(emitted.contains(".ldstLo12 2 "));
        assert!(emitted.contains(".ldst64Lo12"));
        assert!(emitted.contains(".ldst32Lo12"));
        assert!(emitted.contains(".symAddr 0 0"));
        assert!(emitted.contains(".symAddr 1 0"));
        assert!(emitted.contains(".symAddr 2 0"));
    }

    #[test]
    fn standalone_adrp_page_and_add_lo12_preserved_across_blocks() {
        // Block 0:
        //   0x00: adrp x8, #0        (.adrpHi21 -> sym "g_val")
        //   0x04: cbz x0, #8         (-> 0x0c)
        // Block 1 (fallthrough 0x08):
        //   0x08: add x0, x0, #1
        // Block 2 (merge 0x0c):
        //   0x0c: add x9, x8, #0     (.addLo12 -> sym "g_val")
        //   0x10: ldr x10, [x9]
        //   0x14: add x0, x0, x10
        //   0x18: ret
        let words = [
            0x90000008u32, // adrp x8, #0
            0xb4000040,    // cbz x0, #8
            0x91000400,    // add x0, x0, #1
            0x91000109,    // add x9, x8, #0
            0xf940012a,    // ldr x10, [x9]
            0x8b0a0000,    // add x0, x0, x10
            0xd65f03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let tgt = atoms::TargetRef::Sym {
            name: "g_val".into(),
            weak: false,
        };
        let relocs = vec![
            atoms::ParsedReloc {
                offset: 0x00,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(tgt.clone()),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x0c,
                kind: atoms::RelocKind::AddLo12,
                target: Some(tgt),
                addend: 0,
            },
        ];
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &relocs, &[], &no_indirect).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        assert_eq!(mach.sym_sigs.len(), 1);
        assert!(matches!(
            mach.blocks[0].insts[0].reloc,
            fn_lift::RelocExpect::AdrpPage {
                sym_id: 0,
                rd: decode::Reg::Gpr(8),
                ..
            }
        ));
        assert!(matches!(
            mach.blocks[2].insts[0].reloc,
            fn_lift::RelocExpect::AddLo12 {
                sym_id: 0,
                rd: decode::Reg::Gpr(9),
                rn: decode::Reg::Gpr(8),
                ..
            }
        ));

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        // Block 2 preserves x8 symbolically via `symLocs` (zero SSA block param for x8).
        assert!(hints.block_ins[2].sym_locs.iter().any(|(loc, sv)| {
            *loc == fn_lift::Loc::Gpr(8)
                && matches!(
                    sv,
                    fn_lift::SymVal::SymPage {
                        sym_id: 0,
                        addend: 0,
                        ..
                    }
                )
        }));
        assert_eq!(
            hints.block_ins[2].ssa_locs,
            vec![(fn_lift::Loc::Gpr(0), cfg::IrTy::I64)]
        );

        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks[2].params.len(), 1);
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "sym_page_test",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.sym_page_testAtom",
            debug_name: ".text.sym_page_test",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains(".adrpPage 0 (.sym \"g_val\" false) (0) (.gpr 8#5)"));
        assert!(emitted.contains(".addLo12 0 (.sym \"g_val\" false) (0) (.gpr 9#5) (.gpr 8#5)"));
        assert!(emitted.contains(".symPage 0 (.sym \"g_val\" false) (0)"));
    }

    #[test]
    fn decompiles_indirect_blr_fn_mode() {
        // Synthetic function `free_fields(ctx: x0) -> rc: x0` with 32B frame,
        // 1 direct `.call26` to `.atom check_ctxAtomId 0`, and 2 indirect `blr` calls
        // (`blr x9` at +0x20 with per-offset sig 2->0, and `blr x8` at +0x30 with default sig 2->1).
        let words = [
            0xa9be7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0xf9000bf3,    // 0x04: str x19, [sp, #16]
            0xaa0003f3,    // 0x08: mov x19, x0
            0x94000000,    // 0x0c: bl #0                  (.call26 -> atom check_ctxAtomId 0)
            0xb5000120,    // 0x10: cbnz x0, #36           (-> 0x34 epilogue)
            0xf9400669,    // 0x14: ldr x9, [x19, #8]
            0xf9400a61,    // 0x18: ldr x1, [x19, #16]
            0xaa1303e0,    // 0x1c: mov x0, x19
            0xd63f0120,    // 0x20: blr x9                 (2 args -> 0 rets)
            0xf9400e68,    // 0x24: ldr x8, [x19, #24]
            0xf9401261,    // 0x28: ldr x1, [x19, #32]
            0xaa1303e0,    // 0x2c: mov x0, x19
            0xd63f0100,    // 0x30: blr x8                 (2 args -> 1 ret)
            0xf9400bf3,    // 0x34: ldr x19, [sp, #16]
            0xa8c27bfd,    // 0x38: ldp x29, x30, [sp], #32
            0xd65f03c0,    // 0x3c: ret
        ];
        let bs = words_to_bytes(&words);
        let relocs = vec![atoms::ParsedReloc {
            offset: 0x0c,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Atom {
                id_expr: "check_ctxAtomId".into(),
                sec_off: 0,
            }),
            addend: 0,
        }];
        let call_sigs = parse_call_sigs(&["atom:check_ctxAtomId:1:1".into()]).unwrap();
        let indirect_sigs =
            parse_indirect_sigs(&["0x20:2:0".into(), "default:2:1".into()]).unwrap();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &relocs, &call_sigs, &indirect_sigs).unwrap();

        let mut blr_void = 0usize;
        let mut blr_ret1 = 0usize;
        for b in &mach.blocks {
            for mi in b.insts.iter().chain(b.term.iter()) {
                match mi.reloc {
                    fn_lift::RelocExpect::Blr {
                        arg_count: 2,
                        ret_count: 0,
                        ..
                    } => blr_void += 1,
                    fn_lift::RelocExpect::Blr {
                        arg_count: 2,
                        ret_count: 1,
                        ..
                    } => blr_ret1 += 1,
                    _ => {}
                }
            }
        }
        assert_eq!(blr_void, 1);
        assert_eq!(blr_ret1, 1);

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.frame_size, 32);
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let indirect_ops: Vec<(usize, usize)> = ir
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter_map(|op| match op {
                lift::Op::CallIndirect {
                    args, ret_count, ..
                } => Some((args.len(), *ret_count)),
                _ => None,
            })
            .collect();
        assert_eq!(indirect_ops, vec![(2, 0), (2, 1)]);

        let extra_opens = vec!["MyLib".to_string()];
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "free_fields",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.free_fieldsAtom",
            debug_name: ".text.free_fields",
            extra_imports: &[],
            extra_opens: &extra_opens,
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains(".blr (.gpr 9#5)"));
        assert!(emitted.contains(".blr (.gpr 8#5)"));
        assert!(emitted.contains(".blr 2 0"));
        assert!(emitted.contains(".blr 2 1"));
        assert!(emitted.contains(".callIndirect "));
    }

    #[test]
    fn decompiles_tail_br_fn_mode() {
        // Synthetic function with conditional return vs indirect tail call (`br x16`):
        //   0x00: cbz x2, #8        (if x2 == 0 -> 0x08)
        //   0x04: ret               (return x0)
        //   0x08: mov x16, x3       (orr x16, xzr, x3)
        //   0x0c: br x16            (tail call x16(x0, x1))
        let words = [
            0xb4000042u32, // cbz x2, #8
            0xd65f03c0,    // ret
            0xaa0303f0,    // mov x16, x3
            0xd61f0200,    // br x16
        ];
        let bs = words_to_bytes(&words);
        let indirect = parse_indirect_sigs(&["tail:0x0c:2".into()]).unwrap();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &indirect).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        let tail_term = mach.blocks[2].term.as_ref().unwrap();
        assert_eq!(tail_term.inst, decode::Instr::Br(decode::Reg::Gpr(16)));
        assert_eq!(
            tail_term.reloc,
            fn_lift::RelocExpect::TailBr {
                arg_count: 2,
                varg_count: 0,
            }
        );

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.frame_size, 0);
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1, 2, 3], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 3);
        assert!(matches!(
            ir.blocks[2].term,
            lift::Term::TailCallIndirect { ref args, .. } if args.len() == 2
        ));

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "tail_br_test",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.tail_br_testAtom",
            debug_name: ".text.tail_br_test",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnSound"));
        assert!(emitted.contains("public import ProofLib.VDec.Lift.FnCert"));
        assert!(emitted.contains(".br (.gpr 16#5)"));
        assert!(emitted.contains(".tailBr 2"));
        assert!(emitted.contains(".tailCallIndirect "));
    }

    #[test]
    fn parses_indirect_sig_variants() {
        let sigs = parse_indirect_sigs(&[
            "0x38:2:0".into(),
            "64:1:2".into(),
            "default:3:1".into(),
            "tail:0x20:3".into(),
            "tail-default:1".into(),
        ])
        .unwrap();
        assert_eq!(sigs.lookup_blr(0x38), Some((2, 0)));
        assert_eq!(sigs.lookup_blr(64), Some((1, 2)));
        assert_eq!(sigs.lookup_blr(0x50), Some((3, 1)));
        assert_eq!(sigs.lookup_tail_br(0x20), Some(3));
        assert_eq!(sigs.lookup_tail_br(0x40), Some(1));
    }

    #[test]
    fn parses_call_sig_variants_and_target_ref_lean_syntax() {
        let sigs = parse_call_sigs(&[
            "alpha_helper:4:0".into(),
            "atom:betaAtomId:1:0".into(),
            "atom:gammaAtomId:16:2:1".into(),
            "atom:deltaAtomId:0x20:0:0".into(),
        ])
        .unwrap();
        assert_eq!(sigs.len(), 4);
        assert_eq!(sigs[0].target.to_lean(), ".sym \"alpha_helper\" false");
        assert_eq!(sigs[1].target.to_lean(), ".atom betaAtomId 0");
        assert_eq!(sigs[2].target.to_lean(), ".atom gammaAtomId 16");
        assert_eq!(sigs[3].target.to_lean(), ".atom deltaAtomId 32");
    }

    #[test]
    fn canonical_ssa_locs_invariant_under_regalloc_permutation() {
        // Synthetic multi-block sum loop (`sum_loop`) with order-inverting register permutation
        // (`x9 <-> x12`, `x10 <-> x11`):
        // Variant A: ptr=x10, acc=x9, cnt=x12, tmp=x11
        let words_a = [
            0xaa1f03e9u32, // mov x9, xzr
            0xaa0103ec,    // mov x12, x1
            0xaa0003ea,    // mov x10, x0
            0xb40000ac,    // cbz x12, #20
            0xf840854b,    // ldr x11, [x10], #8
            0x8b0b0129,    // add x9, x9, x11
            0xf100058c,    // subs x12, x12, #1
            0x54ffffa1,    // b.ne #-12
            0xaa0903e0,    // mov x0, x9
            0xd65f03c0,    // ret
        ];
        // Variant B: ptr=x11, acc=x12, cnt=x9, tmp=x10
        let words_b = [
            0xaa1f03ecu32, // mov x12, xzr
            0xaa0103e9,    // mov x9, x1
            0xaa0003eb,    // mov x11, x0
            0xb40000a9,    // cbz x9, #20
            0xf840856a,    // ldr x10, [x11], #8
            0x8b0a018c,    // add x12, x12, x10
            0xf1000529,    // subs x9, x9, #1
            0x54ffffa1,    // b.ne #-12
            0xaa0c03e0,    // mov x0, x12
            0xd65f03c0,    // ret
        ];
        let no_indirect = fn_lift::IndirectSigs::default();
        let lift_one = |words: &[u32]| {
            let bs = words_to_bytes(words);
            let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
            let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
            let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
            let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
            (hints, ir)
        };
        let (hints_a, ir_a) = lift_one(&words_a);
        let (hints_b, ir_b) = lift_one(&words_b);

        // Loop header (block 1) orders live-ins by first-use: (ptr, acc, cnt) regardless of GPR numbers.
        assert_eq!(
            hints_a.block_ins[1].ssa_locs,
            vec![
                (fn_lift::Loc::Gpr(10), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(9), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(12), cfg::IrTy::I64),
            ]
        );
        assert_eq!(
            hints_b.block_ins[1].ssa_locs,
            vec![
                (fn_lift::Loc::Gpr(11), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(12), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(9), cfg::IrTy::I64),
            ]
        );
        assert_eq!(ir_a, ir_b);
    }

    #[test]
    fn cli_ret_flag_accepts_empty_for_void_functions() {
        let base = [
            "arm64-decompile",
            "--atoms",
            "dummy.lean",
            "--atom",
            "widget",
        ];
        let cli_default = Cli::try_parse_from(base).unwrap();
        assert_eq!(cli_default.mode, Mode::Fn);
        assert!(cli_default.atom_import.is_none());
        assert!(cli_default.namespace.is_none());
        assert!(cli_default.args.is_none());
        assert!(cli_default.ret.is_none());

        let mut args_empty_str = base.to_vec();
        args_empty_str.extend(["--ret", ""]);
        let cli_empty_str = Cli::try_parse_from(args_empty_str).unwrap();
        assert!(parse_reg_list(cli_empty_str.ret.as_deref().unwrap()).unwrap().is_empty());

        let mut args_bare = base.to_vec();
        args_bare.push("--ret");
        let cli_bare = Cli::try_parse_from(args_bare).unwrap();
        assert!(parse_reg_list(cli_bare.ret.as_deref().unwrap()).unwrap().is_empty());
    }

    #[test]
    fn decompiles_jump26_direct_tail_calls_value_and_void() {
        // 1. Value-returning direct tail call (`widget_wrap(x0, x1) -> x0`):
        //   0x00: cbz x1, #8         (-> 0x08)
        //   0x04: b #0               (.jump26 -> sym "alpha_impl", 2 args -> 1 ret)
        //   0x08: ret
        let val_words = [
            0xb400_0041u32, // cbz x1, #8
            0x1400_0000,    // b #0
            0xd65f_03c0,    // ret
        ];
        let val_bs = words_to_bytes(&val_words);
        let val_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::Jump26,
            target: Some(atoms::TargetRef::Sym {
                name: "alpha_impl".into(),
                weak: false,
            }),
            addend: 0,
        }];
        let val_sigs = parse_call_sigs(&["alpha_impl:2:1".into()]).unwrap();
        let no_indirect = fn_lift::IndirectSigs::default();
        let val_mach =
            fn_lift::build_fn_mach_cfg(&val_bs, &val_relocs, &val_sigs, &no_indirect).unwrap();
        assert_eq!(val_mach.blocks.len(), 3);
        let val_lay = fn_lift::infer_frame_layout(&val_mach, 0, &[]).unwrap();
        let val_hints = fn_lift::compute_fn_hints(&val_mach, val_lay, &[0, 1], &[0]).unwrap();
        let val_ir = fn_lift::lift_fn(&val_mach, &val_hints).unwrap();
        assert!(matches!(
            val_ir.blocks[1].term,
            lift::Term::TailCall { sym_id: 0, ref args } if args.len() == 2
        ));
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_wrap",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_wrapAtom",
            debug_name: ".text.widget_wrap",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted_val =
            emit::emit_fn_lean_module(&emit_cfg, &val_bs, &val_mach, &val_hints, &val_ir, false)
                .unwrap();
        assert!(emitted_val.contains(".jump26 0 (.sym \"alpha_impl\" false) 2"));
        assert!(emitted_val.contains(".tailCall 0 ["));

        // 2. Void-returning direct tail call with frame restore (`widget_void(x0, x1)`):
        //   0x00: stp x29, x30, [sp, #-16]!
        //   0x04: add x0, x0, x1
        //   0x08: ldp x29, x30, [sp], #16
        //   0x0c: b #0               (.jump26 -> sym "alpha_void", 2 args -> 0 rets)
        let void_words = [
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0x8b01_0000,    // add x0, x0, x1
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0x1400_0000,    // b #0
        ];
        let void_bs = words_to_bytes(&void_words);
        let void_relocs = vec![atoms::ParsedReloc {
            offset: 0x0c,
            kind: atoms::RelocKind::Jump26,
            target: Some(atoms::TargetRef::Sym {
                name: "alpha_void".into(),
                weak: false,
            }),
            addend: 0,
        }];
        let void_sigs = parse_call_sigs(&["alpha_void:2:0".into()]).unwrap();
        let void_mach =
            fn_lift::build_fn_mach_cfg(&void_bs, &void_relocs, &void_sigs, &no_indirect).unwrap();
        let void_lay = fn_lift::infer_frame_layout(&void_mach, 0, &[]).unwrap();
        assert_eq!(void_lay.frame_size, 16);
        let void_hints = fn_lift::compute_fn_hints(&void_mach, void_lay, &[0, 1], &[]).unwrap();
        let void_ir = fn_lift::lift_fn(&void_mach, &void_hints).unwrap();
        assert!(void_ir.ret_tys.is_empty());
        assert!(matches!(
            void_ir.blocks[0].term,
            lift::Term::TailCall { sym_id: 0, ref args } if args.len() == 2
        ));
        let emit_void_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_void",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_voidAtom",
            debug_name: ".text.widget_void",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted_void =
            emit::emit_fn_lean_module(&emit_void_cfg, &void_bs, &void_mach, &void_hints, &void_ir, false)
                .unwrap();
        assert!(emitted_void.contains("retRegs := []"));
        assert!(emitted_void.contains(".jump26 0 (.sym \"alpha_void\" false) 2"));
        assert!(emitted_void.contains(".tailCall 0 ["));
    }

    #[test]
    fn decompiles_extended_alu_bitfield_ccmp_and_mem_ops() {
        // Verify exact decoding of `ldrsh x8, [x0, #12]` (0x79801808).
        assert_eq!(
            decode::decode_leaf_word(0x7980_1808, 0).unwrap(),
            decode::Instr::Ldr {
                rw: decode::RegWidth::W64,
                mw: decode::MemWidth::H16,
                signed: true,
                rt: decode::Reg::Gpr(8),
                addr: decode::AddrMode::Offset(decode::Reg::Gpr(0), 12),
            }
        );

        // Synthetic function exercising DataProc3 (madd/msub/umaddl/smaddl/umulh), Extr/ROR,
        // general UBFM/SBFM, DataProc2 (lsrv/lslv/udiv), DataProc1 (rev), ORN, CCMP/CCMN,
        // CSINV W32, AddSubExt, RegOffset (SXTW/UXTX), LDRSH, and STP W32.
        let words = [
            0x9b01_0808u32, // madd x8, x0, x1, x2
            0x1b01_8809,    // msub w9, w0, w1, w2
            0x9ba1_080a,    // umaddl x10, w0, w1, x2
            0x9b21_080b,    // smaddl x11, w0, w1, x2
            0x9bc1_7c0c,    // umulh x12, x0, x1
            0x93ca_1d0d,    // extr x13, x8, x10, #7
            0x1389_152e,    // ror w14, w9, #5 (extr w14, w9, w9, #5)
            0xd344_3daf,    // ubfx x15, x13, #4, #12 (ubfm x15, x13, #4, #15)
            0x1302_25d0,    // sbfx w16, w14, #2, #8 (sbfm w16, w14, #2, #9)
            0x9ac1_2508,    // lsrv x8, x8, x1
            0x9ac2_2108,    // lslv x8, x8, x2
            0x1ac1_0929,    // udiv w9, w9, w1
            0xdac0_0d08,    // rev x8, x8
            0x5ac0_0929,    // rev w9, w9
            0xaa2b_0108,    // orn x8, x8, x11
            0xf100_011f,    // cmp x8, #0
            0xfa4c_1104,    // ccmp x8, x12, #4, ne
            0x3a43_0922,    // ccmn w9, #3, #2, eq
            0x5a90_0129,    // csinv w9, w9, w16, eq
            0x8b29_c908,    // add x8, x8, w9, sxtw #2
            0x6b30_0529,    // subs w9, w9, w16, uxtb #1
            0x7980_186a,    // ldrsh x10, [x3, #12]
            0xb861_d86b,    // ldr w11, [x3, w1, sxtw #2]
            0xf862_786c,    // ldr x12, [x3, x2, lsl #3]
            0x2901_2c69,    // stp w9, w11, [x3, #8]
            0x8b0c_0100,    // add x0, x8, x12
            0x8b0a_0000,    // add x0, x0, x10
            0x8b0f_0000,    // add x0, x0, x15
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1, 2, 3], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_ops",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_opsAtom",
            debug_name: ".text.widget_ops",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        for needle in [
            ".dataProc3 .W64 .MADD",
            ".dataProc3 .W32 .MSUB",
            ".dataProc3 .W64 .UMADDL",
            ".dataProc3 .W64 .SMADDL",
            ".dataProc3 .W64 .UMULH",
            ".extr .W64",
            ".extr .W32",
            ".condCompareReg .W64 true",
            ".condCompareImm .W32 false",
            ".dataProc1 .W64 .REV",
            ".dataProc1 .W32 .REV",
            ".ldr .W64 .H16 true",
            ".stp .W32",
            ".madd64",
            ".msub32",
            ".umaddl",
            ".smaddl",
            ".umulh",
            "(.extr64 7)",
            "(.extr32 5)",
            "(.ubfm64 4 15)",
            "(.sbfm32 2 9)",
            ".lsr64",
            ".shl64",
            ".udiv32",
            ".rev64",
            ".rev32",
            ".orn64",
            "(.ccmp64 .NE 4#4)",
            "(.ccmn32 .EQ 2#4)",
            "(.csinv32 .EQ)",
            ".sext32to64",
            ".zext8to32",
            ".store .X64",
        ] {
            assert!(emitted.contains(needle), "missing `{}` in emitted Lean", needle);
        }
    }

    #[test]
    fn emit_pure_branching_dag() {
        // Synthetic pure branching DAG (`widget_branch(x0, x1) -> x0`) exercising
        // `cmp`, `b.cc`, `madd`, `ror`/`extr`, and `cset`:
        //   Block 0 (0x00): cmp x0, x1; b.cc #16 (-> Block 2)
        //   Block 1 (0x08): madd x8, x0, x1, x0; ror x0, x8, #3; ret
        //   Block 2 (0x14): cmp x0, #0; cset x0, eq; ret
        let words = [
            0xeb01_001fu32, // 0x00: cmp x0, x1
            0x5400_0083,    // 0x04: b.cc #16 (-> 0x14)
            0x9b01_0008,    // 0x08: madd x8, x0, x1, x0
            0x93c8_0d00,    // 0x0c: ror x0, x8, #3 (extr x0, x8, x8, #3)
            0xd65f_03c0,    // 0x10: ret
            0xf100_001f,    // 0x14: cmp x0, #0
            0x9a9f_17e0,    // 0x18: cset x0, eq (csinc x0, xzr, xzr, ne)
            0xd65f_03c0,    // 0x1c: ret
        ];
        let bs = words_to_bytes(&words);
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_branch",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_branchAtom",
            debug_name: ".text.widget_branch",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();

        for needle in [
            "public import ProofLib.VDec.Extract.Bridge",
            "open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract",
            "@[expose] def widget_branchPureBlk1",
            "@[expose] def widget_branchPureBlk2",
            "@[expose] def widget_branchPureBlk0",
            "@[expose] def widget_branchPure (a0 : BitVec 64) (a1 : BitVec 64) : BitVec 64 :=",
            "widget_branchPureBlk0 a0 a1",
            "theorem widget_branch_extractPure :",
            "extractPure widget_branchIR = some { fn := widget_branchIR, maxFuel := 3 } := by",
            "private theorem widget_branchPureBlk1_eq",
            "private theorem widget_branchPureBlk2_eq",
            "private theorem widget_branchPureBlk0_eq",
            "theorem widget_branchPure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) :",
            "evalPure { fn := widget_branchIR, maxFuel := 3 } symAddr mem [.i64 a0, .i64 a1] =",
            "some [.i64 (widget_branchPure a0 a1)] :=",
            "widget_branchPureBlk0_eq symAddr mem 1 a0 a1",
            "ite_bool_congr_some_i64",
            "Arm64.ConditionHolds .CC",
            "Arm64.ConditionHolds .NE",
            ">>> 3).truncate 64",
        ] {
            assert!(emitted.contains(needle), "missing `{}` in:\n{}", needle, emitted);
        }
        // Reverse topological order: sinks (blocks 1 and 2) defined before caller (block 0).
        let pos1 = emitted.find("def widget_branchPureBlk1").unwrap();
        let pos2 = emitted.find("def widget_branchPureBlk2").unwrap();
        let pos0 = emitted.find("def widget_branchPureBlk0").unwrap();
        assert!(pos1 < pos0 && pos2 < pos0, "sinks must precede block 0:\n{}", emitted);
        // Pure zero-memory function does not introduce `Option` or `readMemRegions` or `Pure_eq_some`.
        assert!(!emitted.contains("Option (BitVec 64)"));
        assert!(!emitted.contains("readMemRegions"));
        assert!(!emitted.contains("widget_branchPure_eq_some"));

        // Default (`emit_pure = false`) leaves output free of `Extract` imports/defs.
        let emitted_no_pure =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(!emitted_no_pure.contains("ProofLib.VDec.Extract.Bridge"));
        assert!(!emitted_no_pure.contains("widget_branchPure"));
    }

    #[test]
    fn emit_pure_readonly_struct_load_dag() {
        // Synthetic read-only struct-checking DAG (`widget_check(ptr: x0) -> x0`) exercising
        // `ldrsh`, `ldr` (32-bit), `ccmp`, and `cset`:
        //   0x00: ldrsh x8, [x0, #12]
        //   0x04: ldr w9, [x0, #4]
        //   0x08: cmp x8, #0
        //   0x0c: ccmp w9, #7, #4, ge
        //   0x10: cset x0, lt (csinc x0, xzr, xzr, ge)
        //   0x14: ret
        let words = [
            0x7980_1808u32, // 0x00: ldrsh x8, [x0, #12]
            0xb940_0409,    // 0x04: ldr w9, [x0, #4]
            0xf100_011f,    // 0x08: cmp x8, #0
            0x7a47_a924,    // 0x0c: ccmp w9, #7, #4, ge
            0x9a9f_a7e0,    // 0x10: cset x0, lt (csinc x0, xzr, xzr, ge)
            0xd65f_03c0,    // 0x14: ret
        ];
        let bs = words_to_bytes(&words);
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_check",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_checkAtom",
            debug_name: ".text.widget_check",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();

        for needle in [
            "public import ProofLib.VDec.Extract.Bridge",
            "List ReadRegion",
            "Option (BitVec 64)",
            "readMemRegions mem",
            ".H16",
            ".W32",
            "(Arm64.word16OfBytesLE",
            ".signExtend 64",
            "Arm64.word32OfBytesLE",
            "PState.ofBits4 4#4",
            "@[expose] def widget_checkPure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) : Option (BitVec 64) :=",
            "extractPure widget_checkIR = some { fn := widget_checkIR, maxFuel := 1 } := by",
            "private theorem widget_checkPureBlk0_eq",
            "ir_pure_blk_load",
            "theorem widget_checkPure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) :",
            "(widget_checkPure symAddr mem a0).map (fun r => [Val.i64 r]) :=",
            "widget_checkPureBlk0_eq symAddr mem 0 a0",
            "theorem widget_checkPure_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) {r : BitVec 64}",
            "(h : widget_checkPure symAddr mem a0 = some r) :",
            "rw [widget_checkPure_eq, h]; rfl",
        ] {
            assert!(emitted.contains(needle), "missing `{}` in:\n{}", needle, emitted);
        }
    }

    #[test]
    fn emit_pure_supports_store_and_cycle_and_rejects_unsupported_op() {
        let no_indirect = fn_lift::IndirectSigs::default();
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_rw",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_rwAtom",
            debug_name: ".text.widget_rw",
            extra_imports: &[],
            extra_opens: &[],
        };

        // 1. Accepts an acyclic function containing a `.store` in state-passing mode.
        let store_words = [
            0xf900_0001u32, // str x1, [x0]
            0xaa1f_03e0,    // mov x0, xzr
            0xd65f_03c0,    // ret
        ];
        let store_bs = words_to_bytes(&store_words);
        let store_mach = fn_lift::build_fn_mach_cfg(&store_bs, &[], &[], &no_indirect).unwrap();
        let store_lay = fn_lift::infer_frame_layout(&store_mach, 0, &[]).unwrap();
        let store_hints = fn_lift::compute_fn_hints(&store_mach, store_lay, &[0, 1], &[0]).unwrap();
        let store_ir = fn_lift::lift_fn(&store_mach, &store_hints).unwrap();
        let store_emitted =
            emit::emit_fn_lean_module(&emit_cfg, &store_bs, &store_mach, &store_hints, &store_ir, true)
                .unwrap();
        for needle in [
            "public import ProofLib.VDec.Extract.State",
            "writeRWRegions rw",
            "Arm64.leBytes64",
            "@[expose] def widget_rwStateProg : StateProg :=",
            "theorem widget_rw_extractState :",
            "extractState widget_rwIR = some widget_rwStateProg := by",
            "ir_state_blk_store",
            "theorem widget_rwPure_eq",
            "theorem widget_rwPure_eq_some",
        ] {
            assert!(
                store_emitted.contains(needle),
                "missing `{}` in:\n{}",
                needle,
                store_emitted
            );
        }

        // 2. Rejects a function containing an unsupported op (`.call`).
        let call_words = [
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0x9400_0000,    // bl #0 (.call26)
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ];
        let call_bs = words_to_bytes(&call_words);
        let call_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "helper".into(),
                weak: false,
            }),
            addend: 0,
        }];
        let call_sigs = parse_call_sigs(&["helper:1:1".into()]).unwrap();
        let call_mach =
            fn_lift::build_fn_mach_cfg(&call_bs, &call_relocs, &call_sigs, &no_indirect).unwrap();
        let call_lay = fn_lift::infer_frame_layout(&call_mach, 0, &[]).unwrap();
        let call_hints = fn_lift::compute_fn_hints(&call_mach, call_lay, &[0], &[0]).unwrap();
        let call_ir = fn_lift::lift_fn(&call_mach, &call_hints).unwrap();
        let call_err =
            emit::emit_fn_lean_module(&emit_cfg, &call_bs, &call_mach, &call_hints, &call_ir, true)
                .unwrap_err();
        assert!(
            call_err.to_string().contains("unsupported op"),
            "unexpected call error: {}",
            call_err
        );

        // 3. Accepts a function containing a CFG cycle in fuel-indexed `mutual` mode.
        let loop_words = [
            0xf100_0400u32, // 0x00: subs x0, x0, #1
            0x54ff_ffe1,    // 0x04: b.ne #-4 (-> 0x00)
            0xd65f_03c0,    // 0x08: ret
        ];
        let loop_bs = words_to_bytes(&loop_words);
        let loop_mach = fn_lift::build_fn_mach_cfg(&loop_bs, &[], &[], &no_indirect).unwrap();
        let loop_lay = fn_lift::infer_frame_layout(&loop_mach, 0, &[]).unwrap();
        let loop_hints = fn_lift::compute_fn_hints(&loop_mach, loop_lay, &[0], &[0]).unwrap();
        let loop_ir = fn_lift::lift_fn(&loop_mach, &loop_hints).unwrap();
        let loop_emitted =
            emit::emit_fn_lean_module(&emit_cfg, &loop_bs, &loop_mach, &loop_hints, &loop_ir, true)
                .unwrap();
        for needle in [
            "public import ProofLib.VDec.Extract.Bridge",
            "mutual",
            "@[expose] def widget_rwPureFuelBlk0 : Nat → BitVec 64 → Option (BitVec 64)",
            "@[expose] def widget_rwPureFuelBlk1 : Nat → BitVec 64 → Option (BitVec 64)",
            "@[expose] def widget_rwPureFuel (fuel : Nat) (a0 : BitVec 64) : Option (BitVec 64) :=",
            "theorem widget_rw_noAllocas : widget_rwIR.allocas = [] := rfl",
            "private theorem widget_rwBlk0Step_eq",
            "private theorem widget_rwPureFuelScc0_eq",
            "induction fuel with",
            "theorem widget_rwPureFuelBlk0_eq",
            "theorem widget_rwPureFuel_eq",
            "theorem widget_rwPureFuel_eq_some",
        ] {
            assert!(
                loop_emitted.contains(needle),
                "missing `{}` in:\n{}",
                needle,
                loop_emitted
            );
        }

        // 4. Accepts a cyclic void RW function in fuel-indexed state-passing mode.
        let rw_loop_words = [
            0xb400_00c1u32, // 0x00: cbz x1, #24 (-> 0x18)
            0x3940_0008,    // 0x04: ldrb w8, [x0]
            0x1100_0508,    // 0x08: add w8, w8, #1
            0x3800_1408,    // 0x0c: strb w8, [x0], #1
            0xf100_0421,    // 0x10: subs x1, x1, #1
            0x54ff_ff81,    // 0x14: b.ne #-16 (-> 0x04)
            0xd65f_03c0,    // 0x18: ret
        ];
        let rw_loop_bs = words_to_bytes(&rw_loop_words);
        let rw_loop_mach = fn_lift::build_fn_mach_cfg(&rw_loop_bs, &[], &[], &no_indirect).unwrap();
        let rw_loop_lay = fn_lift::infer_frame_layout(&rw_loop_mach, 0, &[]).unwrap();
        let rw_loop_hints =
            fn_lift::compute_fn_hints(&rw_loop_mach, rw_loop_lay, &[0, 1], &[]).unwrap();
        let rw_loop_ir = fn_lift::lift_fn(&rw_loop_mach, &rw_loop_hints).unwrap();
        let rw_loop_emitted = emit::emit_fn_lean_module(
            &emit_cfg,
            &rw_loop_bs,
            &rw_loop_mach,
            &rw_loop_hints,
            &rw_loop_ir,
            true,
        )
        .unwrap();
        for needle in [
            "public import ProofLib.VDec.Extract.State",
            "mutual",
            "readStateMem ro rw",
            "writeRWRegions rw",
            "@[expose] def widget_rwPureFuel (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=",
            "theorem widget_rw_noAllocas : widget_rwIR.allocas = [] := rfl",
            "private theorem widget_rwBlk1Step_eq",
            "private theorem widget_rwPureFuelScc0_eq",
            "ir_state_blk_load",
            "ir_state_blk_store",
            "theorem widget_rwPureFuel_eq_some",
        ] {
            assert!(
                rw_loop_emitted.contains(needle),
                "missing `{}` in:\n{}",
                needle,
                rw_loop_emitted
            );
        }

        // 5. CLI parses `--emit-pure` and `--no-pure` properly (default auto: both false).
        let base = [
            "arm64-decompile",
            "--atoms",
            "dummy.lean",
            "--atom",
            "widget",
        ];
        let parsed_default = Cli::try_parse_from(base).unwrap();
        assert!(!parsed_default.emit_pure);
        assert!(!parsed_default.no_pure);
        let mut with_pure = base.to_vec();
        with_pure.push("--emit-pure");
        assert!(Cli::try_parse_from(with_pure).unwrap().emit_pure);
        let mut with_no_pure = base.to_vec();
        with_no_pure.push("--no-pure");
        assert!(Cli::try_parse_from(with_no_pure).unwrap().no_pure);
        let mut conflicting = base.to_vec();
        conflicting.extend(["--emit-pure", "--no-pure"]);
        assert!(Cli::try_parse_from(conflicting).is_err());
    }

    #[test]
    fn extra_imports_deduplicated_against_default_and_atom_imports() {
        let no_indirect = fn_lift::IndirectSigs::default();
        let words = [0xaa00_03e0u32, 0xd65f_03c0]; // mov x0, x0; ret
        let bs = words_to_bytes(&words);
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let extra = vec![
            "MyLib.Generated.MyLibAtoms".to_string(),
            "ProofLib.VDec.Lift.FnSound".to_string(),
            "ProofLib.VDec.Extract.Bridge".to_string(),
            "MyLib.ExtraA".to_string(),
            "MyLib.ExtraA".to_string(),
        ];
        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "widget_id",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widget_idAtom",
            debug_name: ".text.widget_id",
            extra_imports: &extra,
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();
        assert_eq!(emitted.matches("public import MyLib.Generated.MyLibAtoms").count(), 1);
        assert_eq!(emitted.matches("public import ProofLib.VDec.Lift.FnSound").count(), 1);
        assert_eq!(emitted.matches("public import ProofLib.VDec.Extract.Bridge").count(), 1);
        assert_eq!(emitted.matches("public import MyLib.ExtraA").count(), 1);
    }

    #[test]
    fn synthetic_block_split_respects_nzcv_liveness() {
        let no_indirect = fn_lift::IndirectSigs::default();
        // 1. Straight-line NZCV-dead sequence (8x `add x0, x0, #1`, then `ret`):
        //    with max_block_insns = 3, splits into 3 blocks with fallthrough (`term == None`).
        let mut dead_words = vec![0x9100_0400u32; 8]; // add x0, x0, #1
        dead_words.push(0xd65f_03c0); // ret
        let dead_bs = words_to_bytes(&dead_words);
        let mach_unsplit =
            fn_lift::build_fn_mach_cfg_with_max_block(&dead_bs, &[], &[], &no_indirect, 0)
                .unwrap();
        assert_eq!(mach_unsplit.blocks.len(), 1);
        let mach_split =
            fn_lift::build_fn_mach_cfg_with_max_block(&dead_bs, &[], &[], &no_indirect, 3)
                .unwrap();
        assert_eq!(mach_split.blocks.len(), 3);
        assert!(mach_split.blocks[0].term.is_none());
        assert!(mach_split.blocks[1].term.is_none());
        assert!(mach_split.blocks[2].term.is_some());
        let lay = fn_lift::infer_frame_layout(&mach_split, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach_split, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach_split, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 3);

        // 2. Live-NZCV sequence: `subs x1, x1, #1`, 4x `add x0, x0, #1` (preserves NZCV),
        //    `csel x0, x0, x1, eq`, 3x `add x0, x0, #1`, `ret`.
        //    With max_block_insns = 2, MUST NOT split inside the live-NZCV span (offsets 0..20),
        //    then splits right after `csel` (offset 24) where NZCV becomes dead!
        let live_words = [
            0xf100_0421u32, // +0:  subs x1, x1, #1  (writes NZCV)
            0x9100_0400,    // +4:  add x0, x0, #1   (NZCV live)
            0x9100_0400,    // +8:  add x0, x0, #1   (NZCV live)
            0x9100_0400,    // +12: add x0, x0, #1   (NZCV live)
            0x9100_0400,    // +16: add x0, x0, #1   (NZCV live)
            0x9a81_0000,    // +20: csel x0, x0, x1, eq (reads NZCV; dead afterwards)
            0x9100_0400,    // +24: add x0, x0, #1   (first dead-NZCV split point!)
            0x9100_0400,    // +28: add x0, x0, #1
            0x9100_0400,    // +32: add x0, x0, #1
            0xd65f_03c0,    // +36: ret
        ];
        let live_bs = words_to_bytes(&live_words);
        let mach_live =
            fn_lift::build_fn_mach_cfg_with_max_block(&live_bs, &[], &[], &no_indirect, 2)
                .unwrap();
        // First block must stretch over offsets 0..20 without splitting!
        assert_eq!(mach_live.blocks[0].start_off, 0);
        assert_eq!(mach_live.blocks[1].start_off, 24);
        assert!(mach_live.blocks[0].term.is_none());
        let lay_live = fn_lift::infer_frame_layout(&mach_live, 0, &[]).unwrap();
        let hints_live = fn_lift::compute_fn_hints(&mach_live, lay_live, &[0, 1], &[0]).unwrap();
        let ir_live = fn_lift::lift_fn(&mach_live, &hints_live).unwrap();
        assert_eq!(ir_live.blocks.len(), mach_live.blocks.len());
    }

    #[test]
    fn multi_block_cyclic_scc_emits_scc_fns_run_and_shards() {
        let no_indirect = fn_lift::IndirectSigs::default();
        // Loop body of 6 insns (split at max_block_insns = 3 into a 2-block cyclic SCC):
        //   +0:  add x0, x0, #1
        //   +4:  eor x0, x0, x1, ror #7
        //   +8:  add x0, x0, #1
        //   +12: add x0, x0, #1
        //   +16: subs x1, x1, #1
        //   +20: b.ne #-20 (-> +0)
        //   +24: ret
        let words = [
            0x9100_0400u32, // add x0, x0, #1
            0xca81_1c00,    // eor x0, x0, x1, ror #7
            0x9100_0400,    // add x0, x0, #1
            0x9100_0400,    // add x0, x0, #1
            0xf100_0421,    // subs x1, x1, #1
            0x54ff_ff61,    // b.ne #-20
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg_with_max_block(&bs, &[], &[], &no_indirect, 3).unwrap();
        assert_eq!(mach.blocks.len(), 3);
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "MyLib.Proofs.WidgetLoopDecomp",
            fn_name: "widgetLoop",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.widgetLoopAtom",
            debug_name: ".text.widget_loop",
            extra_imports: &[],
            extra_opens: &[],
        };
        let single =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();
        assert!(single.contains("structure widgetLoopScc0Fns where"));
        assert!(single.contains("@[expose] def widgetLoopScc0Run"));
        assert!(single.contains("private structure widgetLoopScc0Inv"));
        assert!(single.contains("private theorem widgetLoopPureFuelScc0_eq"));
        assert!(!single.contains("\nmutual\n"));
        assert!(!single.contains("maxHeartbeats"));

        let sharded =
            emit::emit_fn_lean_sharded(&emit_cfg, &bs, &mach, &hints, &ir, true, 2).unwrap();
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.meta.contains("@[expose] def widgetLoopHints : FnHints :="));
        assert!(sharded.shards[0].contains("public import MyLib.Proofs.WidgetLoopDecomp.Meta"));
        assert!(sharded.shards[0].contains("(irFn : IRFn) (hblk : irFn.blocks[0]? = some widgetLoop_ir_0)"));
        assert!(sharded.top.contains("public import MyLib.Proofs.WidgetLoopDecomp.Shard0"));
        assert!(sharded.top.contains("public import MyLib.Proofs.WidgetLoopDecomp.Shard1"));
        assert!(sharded.top.contains("widgetLoopBlk0Step_eq widgetLoopIR rfl"));
        assert!(!sharded.top.contains("maxHeartbeats"));
    }

    #[test]
    fn add_sub_carry_decode_lift_emit_and_nzcv_split_guard() {
        use crate::decode::{AddSubOp, Instr, Reg, RegWidth, decode_leaf_word};

        // 1. Decode ADC/ADCS/SBC/SBCS (64-bit & 32-bit) and NGC/NGCS aliases (rn = Xzr).
        assert_eq!(
            decode_leaf_word(0x9a02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0xba02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W64,
                op: AddSubOp::ADDS,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0xda02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W64,
                op: AddSubOp::SUB,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0xfa02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W64,
                op: AddSubOp::SUBS,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0x1a02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W32,
                op: AddSubOp::ADD,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0x3a02_0020, 0).unwrap(),
            Instr::AddSubCarry {
                w: RegWidth::W32,
                op: AddSubOp::ADDS,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0xda02_03e0, 0).unwrap(), // ngc x0, x2
            Instr::AddSubCarry {
                w: RegWidth::W64,
                op: AddSubOp::SUB,
                rd: Reg::Gpr(0),
                rn: Reg::Xzr,
                rm: Reg::Gpr(2),
            }
        );
        assert_eq!(
            decode_leaf_word(0x7a02_03e0, 0).unwrap(), // ngcs w0, w2
            Instr::AddSubCarry {
                w: RegWidth::W32,
                op: AddSubOp::SUBS,
                rd: Reg::Gpr(0),
                rn: Reg::Xzr,
                rm: Reg::Gpr(2),
            }
        );

        // 2. Lift + emit + pure_emit across 64-bit & 32-bit carry chains AND verify
        //    --max-block-insns = 2 never splits inside a live carry chain.
        let no_indirect = fn_lift::IndirectSigs::default();
        let words = [
            0xab01_0000u32, // +0:  adds x0, x0, x1   (writes NZCV)
            0xba02_0021,    // +4:  adcs x1, x1, x2   (reads+writes NZCV)
            0xfa02_0000,    // +8:  sbcs x0, x0, x2   (reads+writes NZCV)
            0xda01_03e0,    // +12: ngc  x0, x1       (reads NZCV; dead afterwards!)
            0x2b01_0003,    // +16: adds w3, w0, w1   (dead-NZCV split point!)
            0x3a02_0063,    // +20: adcs w3, w3, w2
            0x7a02_03e3,    // +24: ngcs w3, w2
            0x5a01_0063,    // +28: sbc  w3, w3, w1
            0x8b23_4000,    // +32: add  x0, x0, w3, uxtw
            0xd65f_03c0,    // +36: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg_with_max_block(&bs, &[], &[], &no_indirect, 2).unwrap();
        // Block 0 MUST span offsets 0..16 without splitting inside the live 64-bit carry chain.
        assert_eq!(mach.blocks[0].start_off, 0);
        assert_eq!(mach.blocks[1].start_off, 16);
        // Block 1 MUST span offsets 16..32 without splitting inside the live 32-bit carry chain.
        assert_eq!(mach.blocks[2].start_off, 32);

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1, 2], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "MyLib.Proofs.CarryChainDecomp",
            fn_name: "carryChain",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.carryChainAtom",
            debug_name: ".text.carry_chain",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();
        assert!(emitted.contains(".addSubCarry .W64 .ADDS"));
        assert!(emitted.contains(".addSubCarry .W64 .SUBS"));
        assert!(emitted.contains(".addSubCarry .W64 .SUB (.gpr 0#5) (.xzr) (.gpr 1#5)"));
        assert!(emitted.contains(".adc64"));
        assert!(emitted.contains(".adcFlags64"));
        assert!(emitted.contains(".sbc64"));
        assert!(emitted.contains(".sbcFlags64"));
        assert!(emitted.contains(".adc32"));
        assert!(emitted.contains(".adcFlags32"));
        assert!(emitted.contains(".sbc32"));
        assert!(emitted.contains(".sbcFlags32"));
        assert!(emitted.contains("adcVal "));
        assert!(emitted.contains("adcPState "));
        assert!(emitted.contains("sbcVal "));
        assert!(emitted.contains("sbcPState "));
    }

    #[test]
    fn private_stack_slot_w32_and_xzr_stores_across_synthetic_split() {
        let no_indirect = fn_lift::IndirectSigs::default();
        let words = [
            0xd100_83ffu32, // +0:  sub sp, sp, #32
            0xf900_03ff,    // +4:  str xzr, [sp, #0]
            0xa901_7fff,    // +8:  stp xzr, xzr, [sp, #16]
            0x0b01_0003,    // +12: add w3, w0, w1
            0xb900_0be3,    // +16: str w3, [sp, #8]
            0x9100_0400,    // +20: add x0, x0, #1
            0x9100_0400,    // +24: add x0, x0, #1
            0xb940_0be4,    // +28: ldr w4, [sp, #8]
            0xf940_03e5,    // +32: ldr x5, [sp, #0]
            0xf940_0be6,    // +36: ldr x6, [sp, #16]
            0x8b24_4000,    // +40: add x0, x0, w4, uxtw
            0x8b05_0000,    // +44: add x0, x0, x5
            0x8b06_0000,    // +48: add x0, x0, x6
            0x9100_83ff,    // +52: add sp, sp, #32
            0xd65f_03c0,    // +56: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg_with_max_block(&bs, &[], &[], &no_indirect, 6).unwrap();
        assert!(mach.blocks.len() >= 2);
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.alloca_sizes(), Vec::<usize>::new());
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        // The 32-bit spill at `[sp, #8]` crosses block 0 -> block 1 as `(.slot _, .i32)`.
        assert!(
            hints.block_ins[1]
                .ssa_locs
                .iter()
                .any(|&(loc, ty)| matches!(loc, fn_lift::Loc::Slot(_)) && ty == cfg::IrTy::I32),
            "expected (.slot _, .i32) in block 1 ssa_locs: {:?}",
            hints.block_ins[1].ssa_locs
        );
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "MyLib.Proofs.Spill32Decomp",
            fn_name: "spill32",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.spill32Atom",
            debug_name: ".text.spill32",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();
        assert!(emitted.contains(", .i32)"));
        assert!(emitted.contains("theorem spill32Pure_eq"));
    }

    #[test]
    fn acyclic_sharded_emit_pure_state_and_pure() {
        let no_indirect = fn_lift::IndirectSigs::default();

        // 1. Acyclic state/RW multi-block function (void return, memory store).
        let rw_words = [
            0xf940_0002u32, // +0:  ldr x2, [x0]
            0x8b01_0042,    // +4:  add x2, x2, x1
            0x9100_0442,    // +8:  add x2, x2, #1
            0x9100_0442,    // +12: add x2, x2, #1
            0xf900_0002,    // +16: str x2, [x0]
            0xd65f_03c0,    // +20: ret
        ];
        let rw_bs = words_to_bytes(&rw_words);
        let rw_mach =
            fn_lift::build_fn_mach_cfg_with_max_block(&rw_bs, &[], &[], &no_indirect, 2).unwrap();
        assert_eq!(rw_mach.blocks.len(), 3);
        let rw_lay = fn_lift::infer_frame_layout(&rw_mach, 0, &[]).unwrap();
        let rw_hints = fn_lift::compute_fn_hints(&rw_mach, rw_lay, &[0, 1], &[]).unwrap();
        let rw_ir = fn_lift::lift_fn(&rw_mach, &rw_hints).unwrap();
        let rw_cfg = emit::EmitConfig {
            namespace: "MyLib.Proofs.AcyclicRwDecomp",
            fn_name: "acyclicRw",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.acyclicRwAtom",
            debug_name: ".text.acyclic_rw",
            extra_imports: &[],
            extra_opens: &[],
        };
        // Unsharded path produces empty shard_blks and matches emit_pure_section verbatim.
        let unsharded = pure_emit::emit_pure_section_with_sharding("acyclicRw", &rw_ir, false).unwrap();
        assert!(unsharded.shard_blks.is_empty());
        assert_eq!(
            unsharded.code,
            pure_emit::emit_pure_section("acyclicRw", &rw_ir).unwrap().code
        );
        // Sharded path places Blk{i}Step + Blk{i}Step_eq into shards and wires thin wrappers in top.
        let rw_sharded =
            emit::emit_fn_lean_sharded(&rw_cfg, &rw_bs, &rw_mach, &rw_hints, &rw_ir, true, 2)
                .unwrap();
        assert_eq!(rw_sharded.shards.len(), 2);
        assert!(rw_sharded.shards[0].contains("@[expose] def acyclicRwBlk0Step "));
        assert!(rw_sharded.shards[0].contains(
            "theorem acyclicRwBlk0Step_eq (irFn : IRFn) (hblk : irFn.blocks[0]? = some acyclicRw_ir_0)"
        ));
        assert!(rw_sharded.top.contains("acyclicRwBlk0Step_eq acyclicRwIR rfl"));
        assert!(rw_sharded.top.contains("theorem acyclicRwPure_eq_some"));
        assert!(!rw_sharded.top.contains("ir_state_blk_ops"));

        // 2. Acyclic pure (non-monadic, branching DAG) multi-block function.
        let pure_words = [
            0xb400_0061u32, // +0:  cbz x1, +12 (-> +12)
            0x9100_0400,    // +4:  add x0, x0, #1
            0xd65f_03c0,    // +8:  ret
            0x9100_0800,    // +12: add x0, x0, #2
            0xd65f_03c0,    // +16: ret
        ];
        let pure_bs = words_to_bytes(&pure_words);
        let pure_mach =
            fn_lift::build_fn_mach_cfg_with_max_block(&pure_bs, &[], &[], &no_indirect, 0).unwrap();
        assert_eq!(pure_mach.blocks.len(), 3);
        let pure_lay = fn_lift::infer_frame_layout(&pure_mach, 0, &[]).unwrap();
        let pure_hints = fn_lift::compute_fn_hints(&pure_mach, pure_lay, &[0, 1], &[0]).unwrap();
        let pure_ir = fn_lift::lift_fn(&pure_mach, &pure_hints).unwrap();
        let pure_cfg = emit::EmitConfig {
            namespace: "MyLib.Proofs.AcyclicPureDecomp",
            fn_name: "acyclicPure",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.acyclicPureAtom",
            debug_name: ".text.acyclic_pure",
            extra_imports: &[],
            extra_opens: &[],
        };
        let pure_sharded = emit::emit_fn_lean_sharded(
            &pure_cfg,
            &pure_bs,
            &pure_mach,
            &pure_hints,
            &pure_ir,
            true,
            2,
        )
        .unwrap();
        assert_eq!(pure_sharded.shards.len(), 2);
        assert!(pure_sharded.shards[0].contains("refine ite_bool_congr_some_i64 _ _ _ ?_ ?_"));
        assert!(pure_sharded.top.contains("acyclicPureBlk0Step_eq acyclicPureIR rfl"));
        assert!(pure_sharded.top.contains("theorem acyclicPurePure_eq"));
    }

    #[test]
    fn decompiles_sret_x8_entry_arg_fn_mode() {
        // Synthetic AAPCS64 indirect-result (`sret` in x8) function: `str x0, [x8]; ret`.
        let words = [
            0xf900_0100u32, // str x0, [x8]
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let no_indirect = fn_lift::IndirectSigs::default();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &no_indirect).unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let args = parse_reg_list("x8,x0").unwrap();
        let rets = parse_reg_list("").unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay.clone(), &args.gprs, &rets.gprs).unwrap();
        assert_eq!(
            hints.block_ins[0].ssa_locs,
            vec![
                (fn_lift::Loc::Gpr(8), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(0), cfg::IrTy::I64),
            ]
        );
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.params, vec![lift::ParamTy::I64, lift::ParamTy::I64]);
        assert!(ir.ret_tys.is_empty());
        // Reject x9 as an entry arg.
        assert!(fn_lift::compute_fn_hints(&mach, lay, &[9, 0], &[]).is_err());
    }

    #[test]
    fn decompiles_cold_unreachable_blocks_and_traps() {
        use crate::atoms::{ParsedReloc, RelocKind, TargetRef};
        // Synthetic Rust-like function with:
        //   +0x00: cbnz w0, +0x10 (to cold block 1 at +0x10)
        //   +0x04: cbnz w1, +0x1c (to cold block 2 at +0x20)
        //   +0x08: mov x0, xzr
        //   +0x0c: ret
        //   +0x10: stp x29, x30, [sp, #-16]! (shrink-wrapped cold prologue)
        //   +0x14: stp q0, q1, [sp, #-32]!   (unsupported Q128 inside cold block!)
        //   +0x18: bl widget_panic_bounds_check (mid-atom noreturn BL!)
        //   +0x1c: brk #1                    (dead trap padding omitted from blocks)
        //   +0x20: bl widget_slice_index_fail (end-of-atom noreturn BL!)
        let words = [
            0x3500_0080u32, // +0x00: cbnz w0, +0x10
            0x3500_00e1,    // +0x04: cbnz w1, +0x20 (+0x1c)
            0xaa1f_03e0,    // +0x08: mov x0, xzr
            0xd65f_03c0,    // +0x0c: ret
            0xa9bf_7bfd,    // +0x10: stp x29, x30, [sp, #-16]!
            0xadbf_07e0,    // +0x14: stp q0, q1, [sp, #-32]!
            0x9400_0000,    // +0x18: bl panic_bounds_check
            0xd420_0020,    // +0x1c: brk #1 (dead after bl panic)
            0x9400_0000,    // +0x20: bl slice_index_fail
        ];
        let bs = words_to_bytes(&words);
        let relocs = vec![
            ParsedReloc {
                offset: 0x18,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "_RNvNtCs_4core9panicking18panic_bounds_check".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x20,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "_RNvNtNtCs_4core5slice5index16slice_index_fail".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
        ];
        // Note: ZERO --call-sig needed for either cold panic callee!
        let mach = fn_lift::build_fn_mach_cfg(&bs, &relocs, &[], &fn_lift::IndirectSigs::default())
            .expect("whole-cold-block lift should bypass shrink-wrap, Q128, BRK, and panic BLs");
        assert!(mach.sym_sigs.is_empty());
        // Blocks: +0x00, +0x04, +0x08, +0x10 (cold), +0x20 (cold); dead +0x1c BRK is omitted.
        assert_eq!(mach.blocks.len(), 5);
        assert!(mach.blocks[3].is_unreachable && mach.blocks[3].start_off == 0x10);
        assert!(mach.blocks[4].is_unreachable && mach.blocks[4].start_off == 0x20);

        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.frame_size, 0);
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks[3].term, lift::Term::Unreachable);
        assert_eq!(ir.blocks[4].term, lift::Term::Unreachable);
        let pure_out = pure_emit::emit_pure_section("alphaGuard", &ir).unwrap();
        assert!(pure_out.code.contains("Option (BitVec 64)"));
        assert!(pure_out.code.contains("none"));
    }

    #[test]
    fn cli_new_flags_parse_and_preserve_byte_identical_emit_pure() {
        // Verify CLI parses all new flags cleanly.
        let parsed = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--atoms",
            "FooAtoms.lean",
            "--atom",
            "fooAtom",
            "--atom-import",
            "MyPkg.FooAtoms",
            "--emit-pure",
            "--emit-high",
            "--emit-lenses",
            "--emit-skeleton",
            "--skeleton-out",
            "FooProof.lean",
            "--dwarf",
            "foo.o",
            "--dwarf-fn",
            "foo",
            "--names",
            "ctr,delta",
            "--struct-spec",
            "Counter(16):tag@0:u32,total@8:u64",
            "--param-struct",
            "0:Counter",
        ])
        .unwrap();
        assert!(parsed.emit_pure);
        assert!(parsed.emit_high);
        assert!(parsed.emit_lenses);
        assert!(parsed.emit_skeleton);
        assert_eq!(parsed.names.as_deref(), Some("ctr,delta"));
        assert_eq!(parsed.struct_specs.len(), 1);
        assert_eq!(parsed.param_structs.len(), 1);

        // Simple branching function (`cmp x0, #10; b.cc +8; add x0, x0, x1; ret; mov x0, x1; ret`).
        let words = [
            0xf100281fu32, // cmp x0, #10
            0x54000063,    // b.cc +12
            0x8b010000,    // add x0, x0, x1
            0xd65f03c0,    // ret
            0xaa0103e0,    // mov x0, x1
            0xd65f03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default())
            .unwrap();
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "clamp_add",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.clamp_addAtom",
            debug_name: ".text.clamp_add",
            extra_imports: &[],
            extra_opens: &[],
        };

        // 1. Default `--emit-pure` (without new flags) stays 100% byte-identical.
        let baseline = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, true).unwrap();
        let with_default_opts = emit::emit_fn_lean_module_with_options(
            &emit_cfg,
            &bs,
            &mach,
            &hints,
            &ir,
            &emit::FnEmitOptions {
                emit_pure: true,
                emit_monadic: false,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: None,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(baseline, with_default_opts);
        assert!(!baseline.contains("ProofLib.VDec.High"));
        assert!(!baseline.contains("ProofLib.VDec.Extract.MonadicBridge"));

        // 2. With `--emit-high`, `--emit-lenses`, `--names`, `--struct-spec`.
        let resolved = dwarf_hints::resolve_hints(&dwarf_hints::HintInputs {
            names_override: Some("x,y"),
            struct_specs: &["Counter(16):tag@0:u32,total@8:u64".to_string()],
            ..Default::default()
        })
        .unwrap();
        let high_emitted = emit::emit_fn_lean_module_with_options(
            &emit_cfg,
            &bs,
            &mach,
            &hints,
            &ir,
            &emit::FnEmitOptions {
                emit_pure: true,
                emit_monadic: false,
                emit_high: true,
                emit_lenses: true,
                dwarf_hints: Some(&resolved),
                rodata: None,
                atom_relocs: None,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(high_emitted.contains("public import ProofLib.VDec.High.Fuse"));
        assert!(high_emitted.contains("public import ProofLib.VDec.High.Control"));
        assert!(high_emitted.contains("public import ProofLib.VDec.High.Lens"));
        assert!(high_emitted.contains("structure Counter where"));
        assert!(high_emitted.contains("def clamp_addHigh (x : BitVec 64) (y : BitVec 64)"));
        assert!(high_emitted.contains("if x < 0xa#64 then"));
        assert!(high_emitted.contains("theorem clamp_addHigh_eq_pure"));

        // 3. With `--emit-monadic` + `--names`.
        let parsed_mon = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--emit-monadic",
            "--emit-skeleton",
            "--names",
            "x,y",
        ])
        .unwrap();
        assert!(parsed_mon.emit_monadic);
        assert!(parsed_mon.emit_skeleton);
        let mon_emitted = emit::emit_fn_lean_module_with_options(
            &emit_cfg,
            &bs,
            &mach,
            &hints,
            &ir,
            &emit::FnEmitOptions {
                emit_pure: false,
                emit_monadic: true,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: Some(&resolved),
                rodata: None,
                atom_relocs: None,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(mon_emitted.contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(mon_emitted.contains("def clamp_addMonadic (x : BitVec 64) (y : BitVec 64)"));
        assert!(mon_emitted.contains("theorem clamp_addMonadic_eq"));
    }

    #[test]
    fn minimal_three_flag_cli_infers_everything_and_auto_emits_pure() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_minimal_cli_e2e");
        let gen_dir = scratch.join("MyPkg/Generated");
        let prf_dir = scratch.join("MyPkg/Proofs");
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&prf_dir).unwrap();

        // Synthetic `*Atoms.lean` with:
        // 1. `add_twoAtom`: pure 2-arg function (`add x0, x0, x1; ret`) -> auto-pure emitted!
        // 2. `wrap_addAtom`: calls `add_twoAtom` via `.atom add_twoAtomId 0` -> auto-inferred
        //    callee sig (2 args -> 1 ret) and auto-skips pure because of `Op.call`!
        let add_bytes = fmt_inline_bytes(&[0x8b01_0000u32, 0xd65f_03c0]);
        let wrap_bytes = fmt_inline_bytes(&[
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0xd280_00a1,    // mov x1, #5
            0x9400_0000,    // bl add_two (+0x08)
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ]);
        let atoms_src = format!(
            r#"namespace MyPkg

@[expose] def add_twoAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := add_twoAtomId,
    debugName := ".text.add_two",
    bytes := [{add_bytes}],
    relocs := []
  }}

@[expose] def wrap_addAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := wrap_addAtomId,
    debugName := ".text.wrap_add",
    bytes := [{wrap_bytes}],
    relocs := [{{ offset := 0x8, kind := .call26, target := .atom add_twoAtomId 0, addend := 0 }}]
  }}
"#
        );
        let atoms_path = gen_dir.join("WidgetAtoms.lean");
        fs::write(&atoms_path, atoms_src).unwrap();

        // 1. Pure function with ONLY `--atoms`, `--atom`, `--out` (+ `-q`).
        let out_add = prf_dir.join("AddTwoDecomp.lean");
        let cli_add = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--out",
            out_add.to_str().unwrap(),
            "--no-dwarf",
            "-q",
        ])
        .unwrap();
        run(cli_add).unwrap();
        let add_lean = fs::read_to_string(&out_add).unwrap();
        assert!(add_lean.contains("public import ProofLib.VDec.Extract.Bridge"));
        assert!(add_lean.contains("open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract MyPkg"));
        assert!(add_lean.contains("def add_twoPure"));
        assert!(add_lean.contains("params := [.i64, .i64]"));
        assert!(add_lean.contains("retTys := [.i64]"));

        // 2. `--no-pure` suppresses `VDec.Extract` even on eligible pure functions.
        let out_no_pure = prf_dir.join("AddTwoLowIR.lean");
        let cli_no_pure = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--out",
            out_no_pure.to_str().unwrap(),
            "--no-pure",
            "--no-dwarf",
            "-q",
        ])
        .unwrap();
        run(cli_no_pure).unwrap();
        let no_pure_lean = fs::read_to_string(&out_no_pure).unwrap();
        assert!(!no_pure_lean.contains("VDec.Extract"));
        assert!(no_pure_lean.contains("theorem add_two_decompiled"));

        // 3. Function with `.call26` to sibling atom: ZERO `--call-sig`, ZERO `--args`, ZERO `--ret`!
        let out_wrap = prf_dir.join("WrapAddDecomp.lean");
        let cli_wrap = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "wrap_add",
            "--out",
            out_wrap.to_str().unwrap(),
            "--no-dwarf",
            "-q",
        ])
        .unwrap();
        run(cli_wrap).unwrap();
        let wrap_lean = fs::read_to_string(&out_wrap).unwrap();
        assert!(!wrap_lean.contains("VDec.Extract"), "call26 should auto-skip pure");
        assert!(wrap_lean.contains("-- SymId 0: atom:add_twoAtomId (2 args -> 1 rets)"));
        assert!(wrap_lean.contains("params := [.i64]"));
        assert!(wrap_lean.contains("retTys := [.i64]"));
        assert!(wrap_lean.contains("theorem wrap_add_decompiled"));

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn auto_discovered_dwarf_feeds_emit_high_and_emit_lenses_without_dwarf_flag() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_auto_dwarf_high_lenses");
        let gen_dir = scratch.join("DemoPkg/Generated");
        let prf_dir = scratch.join("DemoPkg/Proofs");
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&prf_dir).unwrap();

        // `bump_counter(struct Counter *ctr, uint64_t delta) -> uint64_t`:
        //   ldr x8, [x0, #8]
        //   add x0, x8, x1
        //   ret
        let words = [0xf940_0408u32, 0x8b01_0100, 0xd65f_03c0];
        let bytes_str = fmt_inline_bytes(&words);
        let atoms_src = format!(
            r#"namespace DemoPkg

@[expose] def bump_counterAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := bump_counterAtomId,
    debugName := ".text.bump_counter",
    bytes := [{bytes_str}],
    relocs := []
  }}
"#
        );
        let atoms_path = gen_dir.join("DemoAtoms.lean");
        fs::write(&atoms_path, atoms_src).unwrap();

        // Auto-discoverable sibling `DemoIndex.json` with nested struct `Meta` inside `Counter`.
        let idx_path = gen_dir.join("DemoIndex.json");
        fs::write(
            &idx_path,
            r#"{
                "functions": [
                    {
                        "name": "bump_counter",
                        "dwarf": {
                            "name": "bump_counter",
                            "return_type": "uint64_t",
                            "params": [
                                { "name": "ctr", "c_type": "struct Counter *", "byte_size": 8, "entry_location": "x0", "pointee": "struct Counter" },
                                { "name": "delta", "c_type": "uint64_t", "byte_size": 8, "entry_location": "x1" }
                            ]
                        }
                    }
                ],
                "dwarf_types": [
                    {
                        "name": "struct Meta",
                        "kind": "struct",
                        "byte_size": 8,
                        "members": [
                            { "name": "tag", "byte_offset": 0, "byte_size": 4, "c_type": "uint32_t" },
                            { "name": "flags", "byte_offset": 4, "byte_size": 4, "c_type": "uint32_t" }
                        ]
                    },
                    {
                        "name": "struct Counter",
                        "kind": "struct",
                        "byte_size": 16,
                        "members": [
                            { "name": "meta", "byte_offset": 0, "byte_size": 8, "c_type": "struct Meta", "aggregate": "struct Meta" },
                            { "name": "total", "byte_offset": 8, "byte_size": 8, "c_type": "uint64_t" }
                        ]
                    }
                ]
            }"#,
        )
        .unwrap();

        // 1. ZERO `--dwarf` flag: auto-discovered `DemoIndex.json` populates param names + nested lenses.
        let out_auto = prf_dir.join("BumpAutoDecomp.lean");
        let cli_auto = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "bump_counter",
            "--emit-high",
            "--emit-lenses",
            "--out",
            out_auto.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_auto).unwrap();
        let lean_auto = fs::read_to_string(&out_auto).unwrap();
        assert!(
            lean_auto.contains("(ctr : BitVec 64) (delta : BitVec 64)"),
            "auto-discovered DWARF param names missing:\n{}",
            lean_auto
        );
        assert!(lean_auto.contains("structure Counter where"));
        assert!(lean_auto.contains("meta_tagLens"));
        assert!(lean_auto.contains("meta_flagsLens"));
        assert!(lean_auto.contains("totalLens"));

        // 2. `--no-dwarf` disables auto-discovery.
        let out_nodwarf = prf_dir.join("BumpNoDwarfDecomp.lean");
        let cli_nodwarf = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "bump_counter",
            "--emit-high",
            "--emit-lenses",
            "--no-dwarf",
            "--out",
            out_nodwarf.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_nodwarf).unwrap();
        let lean_nodwarf = fs::read_to_string(&out_nodwarf).unwrap();
        assert!(!lean_nodwarf.contains("structure Counter where"));
        assert!(!lean_nodwarf.contains("(ctr : BitVec 64)"));

        // 3. Explicit missing `--dwarf` path still fails hard.
        let cli_missing = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "bump_counter",
            "--dwarf",
            scratch.join("missing.o").to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        assert!(run(cli_missing).is_err());

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn emit_high_falls_back_to_unified_monadic_high_on_calls_and_allocas() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_unified_monadic_high_cli");
        let gen_dir = scratch.join("UniPkg/Generated");
        let prf_dir = scratch.join("UniPkg/Proofs");
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&prf_dir).unwrap();

        // 1. `add_twoAtom`: pure 2-arg function (`add x0, x0, x1; ret`).
        let add_bytes = fmt_inline_bytes(&[0x8b01_0000u32, 0xd65f_03c0]);
        // 2. `wrap_addAtom`: calls `add_twoAtom` via `.call26` (ineligible for pure HighIR).
        let wrap_bytes = fmt_inline_bytes(&[
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0xd280_00a1,    // mov x1, #5
            0x9400_0000,    // bl add_two (+0x08)
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ]);
        // 3. `alloca_callAtom`: allocates 16-byte escaped stack slot, passes `sp` to `add_twoAtom`.
        let alloca_bytes = fmt_inline_bytes(&[
            0xd100_83ffu32, // sub sp, sp, #32
            0xa901_7bfd,    // stp x29, x30, [sp, #16]
            0xf900_03e0,    // str x0, [sp]
            0x9100_03e0,    // add x0, sp, #0  (escaped alloca)
            0xd280_0021,    // mov x1, #1
            0x9400_0000,    // bl add_two (+0x14)
            0xa941_7bfd,    // ldp x29, x30, [sp, #16]
            0x9100_83ff,    // add sp, sp, #32
            0xd65f_03c0,    // ret
        ]);
        // 4. `loop_callAtom`: cyclic loop calling `add_twoAtom` on each iteration.
        let loop_call_bytes = fmt_inline_bytes(&[
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0xb400_0080,    // cbz x0, +0x10 (-> 0x14)
            0xd280_0021,    // mov x1, #1
            0x9400_0000,    // bl add_two (+0x0c)
            0x17ff_fffd,    // b -0x0c (-> 0x04)
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ]);
        let atoms_src = format!(
            r#"namespace UniPkg

@[expose] def add_twoAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := add_twoAtomId,
    debugName := ".text.add_two",
    bytes := [{add_bytes}],
    relocs := []
  }}

@[expose] def wrap_addAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := wrap_addAtomId,
    debugName := ".text.wrap_add",
    bytes := [{wrap_bytes}],
    relocs := [{{ offset := 0x8, kind := .call26, target := .atom add_twoAtomId 0, addend := 0 }}]
  }}

@[expose] def alloca_callAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := alloca_callAtomId,
    debugName := ".text.alloca_call",
    bytes := [{alloca_bytes}],
    relocs := [{{ offset := 0x14, kind := .call26, target := .atom add_twoAtomId 0, addend := 0 }}]
  }}

@[expose] def loop_callAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := loop_callAtomId,
    debugName := ".text.loop_call",
    bytes := [{loop_call_bytes}],
    relocs := [{{ offset := 0xc, kind := .call26, target := .atom add_twoAtomId 0, addend := 0 }}]
  }}
"#
        );
        let atoms_path = gen_dir.join("UniAtoms.lean");
        fs::write(&atoms_path, atoms_src).unwrap();

        // Case 1: `--emit-high` ALONE on a call function auto-enables monadic + emits MonadicHigh.
        let out_wrap = prf_dir.join("WrapAddHigh.lean");
        let cli_wrap = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "wrap_add",
            "--emit-high",
            "--no-dwarf",
            "--out",
            out_wrap.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_wrap).unwrap();
        let wrap_lean = fs::read_to_string(&out_wrap).unwrap();
        assert!(wrap_lean.contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(wrap_lean.contains("public import ProofLib.VDec.Extract.Monadic"));
        assert!(wrap_lean.contains("public import ProofLib.VDec.High.Fuse"));
        assert!(wrap_lean.contains("public import ProofLib.VDec.High.Control"));
        assert!(wrap_lean.contains("public import ProofLib.VDec.Transfer.Imperative"));
        assert!(wrap_lean.contains("open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract UniPkg VDec.High"));
        assert!(wrap_lean.contains("def wrap_addMonadic "));
        assert!(wrap_lean.contains("def wrap_addMonadicHigh "));
        assert!(wrap_lean.contains("theorem wrap_addMonadicHigh_eq "));
        assert!(
            wrap_lean.trim_end().ends_with(".UniPkg.Proofs.WrapAddHigh"),
            "unexpected end of file:\n{}",
            &wrap_lean[wrap_lean.len().saturating_sub(200)..]
        );
        assert!(!wrap_lean.contains("def wrap_addPure"));

        // Case 2: `--emit-monadic --emit-high --emit-lenses` on an escaped-alloca + call function.
        let out_alloca = prf_dir.join("AllocaCallHigh.lean");
        let cli_alloca = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "alloca_call",
            "--emit-monadic",
            "--emit-high",
            "--emit-lenses",
            "--struct-spec",
            "Pair(16):a@0:u64,b@8:u64",
            "--no-dwarf",
            "--out",
            out_alloca.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_alloca).unwrap();
        let alloca_lean = fs::read_to_string(&out_alloca).unwrap();
        assert!(alloca_lean.contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(alloca_lean.contains("public import ProofLib.VDec.Extract.Monadic"));
        assert!(alloca_lean.contains("public import ProofLib.VDec.High.Fuse"));
        assert!(alloca_lean.contains("public import ProofLib.VDec.High.Control"));
        assert!(alloca_lean.contains("public import ProofLib.VDec.Transfer.Imperative"));
        assert!(alloca_lean.contains("public import ProofLib.VDec.High.Lens"));
        assert!(alloca_lean.contains("structure Pair where"));
        assert!(alloca_lean.contains("def alloca_callMonadicHigh "));
        assert!(alloca_lean.contains("theorem alloca_callMonadicHigh_eq "));

        // Case 3: Pure-eligible function with `--no-pure --emit-monadic --emit-high` emits MonadicHigh.
        let out_pure_mon = prf_dir.join("AddTwoMonadicHigh.lean");
        let cli_pure_mon = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--no-pure",
            "--emit-monadic",
            "--emit-high",
            "--no-dwarf",
            "--out",
            out_pure_mon.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_pure_mon).unwrap();
        let pure_mon_lean = fs::read_to_string(&out_pure_mon).unwrap();
        assert!(!pure_mon_lean.contains("def add_twoPure"));
        assert!(!pure_mon_lean.contains("def add_twoHigh "));
        assert!(pure_mon_lean.contains("def add_twoMonadicHigh "));
        assert!(pure_mon_lean.contains("theorem add_twoMonadicHigh_eq "));

        // Case 4: Pure-eligible function with `--emit-monadic --emit-high` (pure auto-emitted) keeps pure HighIR.
        let out_pure_both = prf_dir.join("AddTwoBothHigh.lean");
        let cli_pure_both = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--emit-monadic",
            "--emit-high",
            "--no-dwarf",
            "--out",
            out_pure_both.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_pure_both).unwrap();
        let pure_both_lean = fs::read_to_string(&out_pure_both).unwrap();
        assert!(pure_both_lean.contains("def add_twoPure "));
        assert!(pure_both_lean.contains("def add_twoHigh "));
        assert!(pure_both_lean.contains("theorem add_twoHigh_eq_pure "));
        assert!(pure_both_lean.contains("def add_twoMonadic "));

        // Case 5: Sharded `--emit-high --shards 2` on a call function splices MonadicHigh into top.
        let out_sharded = prf_dir.join("WrapAddSharded.lean");
        let cli_sharded = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "wrap_add",
            "--emit-high",
            "--shards",
            "2",
            "--no-dwarf",
            "--out",
            out_sharded.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_sharded).unwrap();
        let sharded_top = fs::read_to_string(&out_sharded).unwrap();
        assert!(sharded_top.contains("public import ProofLib.VDec.Transfer.Imperative"));
        assert!(sharded_top.contains("def wrap_addMonadicHigh "));
        assert!(sharded_top.contains("theorem wrap_addMonadicHigh_eq "));
        assert!(
            sharded_top.contains("dsimp only [wrap_addMonadicHighBlk0, wrap_addMonadicBlk0, wrap_addMonadicBlk0Step]"),
            "acyclic sharded MonadicHigh must unfold wrap_addMonadicBlk0Step:\n{}",
            sharded_top
        );

        // Case 6: Sharded `--emit-high --shards 2` on a cyclic call function unfolds non-SCC
        // `MonadicBlk*Step` and passes `<fn>IR` to cyclic SCC `MonadicBlk*Step`.
        let out_loop_sharded = prf_dir.join("LoopCallSharded.lean");
        let cli_loop_sharded = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "loop_call",
            "--emit-high",
            "--shards",
            "2",
            "--no-dwarf",
            "--out",
            out_loop_sharded.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_loop_sharded).unwrap();
        let loop_sharded_top = fs::read_to_string(&out_loop_sharded).unwrap();
        assert!(loop_sharded_top.contains("def loop_callMonadicHighFuel "));
        assert!(loop_sharded_top.contains("theorem loop_callMonadicHigh_eq "));
        assert!(
            loop_sharded_top.contains("loop_callMonadicBlk0Step]")
                || loop_sharded_top.contains("loop_callMonadicBlk3Step]"),
            "cyclic sharded non-SCC proof must unfold MonadicBlk*Step:\n{}",
            loop_sharded_top
        );
        assert!(
            loop_sharded_top.contains("= loop_callMonadicBlk2Step loop_callIR ")
                || loop_sharded_top.contains("= loop_callMonadicBlk1Step loop_callIR "),
            "cyclic sharded SCC call proof must pass loop_callIR:\n{}",
            loop_sharded_top
        );

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn w7_3_bfm_bics_prfm_and_non_sp_ldp_stp_ldpsw() {
        use crate::decode::{AddrMode, BitfieldOp, ExtendType, Instr, LogicalOp, Reg, RegWidth};

        // 1. Decode checks for PRFM (offset, unscaled, reg-offset, literal) and BFM / BICS / LDPSW.
        assert_eq!(
            decode::decode_leaf_word(0xf980_2000, 0).unwrap(),
            Instr::Prfm {
                prfop: 0,
                addr: AddrMode::Offset(Reg::Gpr(0), 64),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xf89f_0000, 0).unwrap(),
            Instr::Prfm {
                prfop: 0,
                addr: AddrMode::UnscaledOffset(Reg::Gpr(0), (-16i64) as u64),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xf8a1_7800, 0).unwrap(),
            Instr::Prfm {
                prfop: 0,
                addr: AddrMode::RegOffset(Reg::Gpr(0), Reg::Gpr(1), ExtendType::UXTX, 3),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xd800_0080, 0).unwrap(),
            Instr::PrfmLit {
                prfop: 0,
                offset: 16,
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xb37c_1c20, 0).unwrap(),
            Instr::Bitfield {
                w: RegWidth::W64,
                op: BitfieldOp::BFM,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                immr: 60,
                imms: 7,
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xea21_0400, 0).unwrap(),
            Instr::LogicalShift {
                w: RegWidth::W64,
                op: LogicalOp::BICS,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(0),
                rm: Reg::Gpr(1),
                sh: decode::ShiftType::LSL,
                amt: 1,
            }
        );

        // 2. Full fn-lift + pure + high emission exercising BFM (both rd and rn live-in!),
        //    BICS (64 & 32 + flag consumer), PRFM (all 4 forms), non-SP Pre/PostIndex LDP/STP, and LDPSW.
        let words: &[u32] = &[
            0xf980_2000, // prfm pldl1keep, [x0, #64]
            0xf89f_0000, // prfum pldl1keep, [x0, #-16]
            0xf8a1_7800, // prfm pldl1keep, [x0, x1, lsl #3]
            0xd800_0080, // prfm pldl1keep, #16
            0x68c1_0c02, // ldpsw x2, x3, [x0], #8
            0xa9c1_1404, // ldp x4, x5, [x0, #16]!
            0xb37c_1c20, // bfi x0, x1, #4, #8  (reads BOTH x0 and x1!)
            0x3302_1c20, // bfxil w0, w1, #2, #6 (reads BOTH w0 and w1!)
            0xea21_0400, // bics x0, x0, x1, lsl #1
            0x9a81_0000, // csel x0, x0, x1, eq
            0x6a22_0000, // bics w0, w0, w2
            0x9a83_0000, // csel x0, x0, x3, eq
            0xa981_0c22, // stp x2, x3, [x1, #16]!
            0x2881_1424, // stp w4, w5, [x1], #8
            0xd65f_03c0, // ret
        ];
        let mut bytes = Vec::with_capacity(words.len() * 4);
        for &w in words {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        let mach = fn_lift::build_fn_mach_cfg(&bytes, &[], &[], &fn_lift::IndirectSigs::default())
            .unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let ops = &ir.blocks[0].ops;
        assert!(
            ops.iter().any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Bfm64(60, 7), args) if args.len() == 2)),
            "expected Bfm64(60, 7) with 2 args, got {:?}",
            ops
        );
        assert!(
            ops.iter().any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Bfm32(2, 7), args) if args.len() == 2)),
            "expected Bfm32(2, 7) with 2 args, got {:?}",
            ops
        );
        assert!(ops.iter().any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Not64, _))));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Not32, _))));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Sext32to64, _))));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::LoadPair64 { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::StorePair64 { .. })));

        // Also check pure + high + LowIR emitters succeed cleanly.
        let emit_cfg = emit::EmitConfig {
            namespace: "W73Test",
            fn_name: "w73_alu_mem",
            atom_import: "TestMod",
            atom_expr: "testAtom",
            debug_name: ".text.w73_alu_mem",
            extra_imports: &[],
            extra_opens: &[],
        };
        let low_lean =
            emit::emit_fn_lean_module(&emit_cfg, &bytes, &mach, &hints, &ir, false).unwrap();
        assert!(low_lean.contains(".bfm64 60 7"));
        assert!(low_lean.contains(".bfm32 2 7"));
        assert!(low_lean.contains(".not64"));
        assert!(low_lean.contains(".not32"));
        assert!(low_lean.contains(".prfm "));
        assert!(low_lean.contains(".prfmLit "));

        let pure_out = pure_emit::emit_pure_section("w73_alu_mem", &ir).unwrap();
        assert!(pure_out.code.contains("Arm64.evalBitfield .W64 .BFM"));
        assert!(pure_out.code.contains("Arm64.evalBitfield .W32 .BFM"));

        let empty_hints = dwarf_hints::DwarfHints::default();
        let high_opts = high_emit::HighEmitOptions {
            hints: &empty_hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let high_out = high_emit::emit_high_section("w73_alu_mem", &ir, &high_opts).unwrap();
        assert!(
            !high_out.contains("Arm64.evalBitfield .W64 .BFM"),
            "constant-immr/imms .W64 .BFM should be fused in --emit-high:\n{}",
            high_out
        );
        assert!(
            high_out.contains("0xfffffffffffff00f#64") && high_out.contains("0xff#64) <<< 4"),
            "expected fused BFI mask/shift in --emit-high:\n{}",
            high_out
        );
        assert!(high_out.contains("Arm64.evalBitfield .W32 .BFM"));

        // 3. Dedicated test verifying BFM marks `rd` as live-in even when `rd` is never written before BFM!
        let bfm_only: &[u32] = &[
            0xb37c_1c20, // bfi x0, x1, #4, #8
            0xd65f_03c0, // ret
        ];
        let mut bfm_bytes = Vec::new();
        for &w in bfm_only {
            bfm_bytes.extend_from_slice(&w.to_le_bytes());
        }
        let bfm_mach = fn_lift::build_fn_mach_cfg(
            &bfm_bytes,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let bfm_lay = fn_lift::infer_frame_layout(&bfm_mach, 0, &[]).unwrap();
        // Do NOT pass extra_entry_args: liveness alone must infer BOTH x0 (rd) and x1 (rn)!
        let bfm_hints = fn_lift::compute_fn_hints(&bfm_mach, bfm_lay, &[], &[0]).unwrap();
        assert!(
            bfm_hints.block_ins[0].ssa_locs.contains(&(fn_lift::Loc::Gpr(0), cfg::IrTy::I64)),
            "BFM must mark rd (x0) live-in, got {:?}",
            bfm_hints.block_ins[0].ssa_locs
        );
        assert!(
            bfm_hints.block_ins[0].ssa_locs.contains(&(fn_lift::Loc::Gpr(1), cfg::IrTy::I64)),
            "BFM must mark rn (x1) live-in, got {:?}",
            bfm_hints.block_ins[0].ssa_locs
        );
        let bfm_ir = fn_lift::lift_fn(&bfm_mach, &bfm_hints).unwrap();
        assert_eq!(bfm_ir.params.len(), 2);
    }

    #[test]
    fn w7_3_simd_ldr_str_ldp_stp_all_sizes_and_monadic_high_emit() {
        use crate::decode::{AddrMode, Instr, Reg, SimdMemSize};

        // 1. Decode checks for StrSimd, LdpSimd, StpSimd across Q128/D64/S32/H16/B8.
        assert_eq!(
            decode::decode_leaf_word(0x3dc0_0400, 0).unwrap(),
            Instr::LdrSimd {
                sz: SimdMemSize::Q128,
                vt: 0,
                addr: AddrMode::Offset(Reg::Gpr(0), 16),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0x3c81_0420, 0).unwrap(),
            Instr::StrSimd {
                sz: SimdMemSize::Q128,
                vt: 0,
                addr: AddrMode::PostIndex(Reg::Gpr(1), 16),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xacc1_0400, 0).unwrap(),
            Instr::LdpSimd {
                sz: SimdMemSize::Q128,
                vt1: 0,
                vt2: 1,
                addr: AddrMode::PostIndex(Reg::Gpr(0), 32),
            }
        );
        assert_eq!(
            decode::decode_leaf_word(0xad81_0420, 0).unwrap(),
            Instr::StpSimd {
                sz: SimdMemSize::Q128,
                vt1: 0,
                vt2: 1,
                addr: AddrMode::PreIndex(Reg::Gpr(1), 32),
            }
        );

        // 2. Full lift + LowIR + Monadic + MonadicHigh emission covering all 5 LDR/STR SIMD sizes
        //    and all 3 LDP/STP SIMD sizes (Q128, D64, S32).
        let words: &[u32] = &[
            0x3dc0_0400, // ldr q0, [x0, #16]
            0x3c81_0420, // str q0, [x1], #16
            0xfd40_0401, // ldr d1, [x0, #8]
            0xfd00_0421, // str d1, [x1, #8]
            0xbd40_0402, // ldr s2, [x0, #4]
            0xbd00_0422, // str s2, [x1, #4]
            0x7d40_0403, // ldr h3, [x0, #2]
            0x7d00_0423, // str h3, [x1, #2]
            0x3d40_0404, // ldr b4, [x0, #1]
            0x3d00_0424, // str b4, [x1, #1]
            0xacc1_0400, // ldp q0, q1, [x0], #32
            0xad81_0420, // stp q0, q1, [x1, #32]!
            0x6d40_0c02, // ldp d2, d3, [x0, #0]
            0x6d00_0c22, // stp d2, d3, [x1, #0]
            0x2d41_1404, // ldp s4, s5, [x0, #8]
            0x2d01_1424, // stp s4, s5, [x1, #8]
            0xd65f_03c0, // ret
        ];
        let mut bytes = Vec::with_capacity(words.len() * 4);
        for &w in words {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        let mach = fn_lift::build_fn_mach_cfg(&bytes, &[], &[], &fn_lift::IndirectSigs::default())
            .unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();

        let ops = &ir.blocks[0].ops;
        assert!(ops.iter().any(|op| matches!(op, lift::Op::LoadQ { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::StoreQ { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::LoadD { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::StoreD { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::LoadPairQ { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::StorePairQ { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::LoadPair64 { .. })));
        assert!(ops.iter().any(|op| matches!(op, lift::Op::StorePair64 { .. })));

        // LowIR emit formats all new SIMD ops & instructions.
        let emit_cfg = emit::EmitConfig {
            namespace: "W73Simd",
            fn_name: "w73_simd_mem",
            atom_import: "TestMod",
            atom_expr: "simdAtom",
            debug_name: ".text.w73_simd_mem",
            extra_imports: &[],
            extra_opens: &[],
        };
        let low_lean =
            emit::emit_fn_lean_module(&emit_cfg, &bytes, &mach, &hints, &ir, false).unwrap();
        assert!(low_lean.contains(".loadQ "));
        assert!(low_lean.contains(".storeQ "));
        assert!(low_lean.contains(".storeD "));
        assert!(low_lean.contains(".loadPairQ "));
        assert!(low_lean.contains(".storePairQ "));
        assert!(low_lean.contains(".strSimd "));
        assert!(low_lean.contains(".ldpSimd "));
        assert!(low_lean.contains(".stpSimd "));

        // Monadic emit produces MProg.load16/load32 + Arm64.leBytes128 + step lemmas.
        let mon_out = monadic_emit::emit_monadic_section(
            "w73_simd_mem",
            &ir,
            &dwarf_hints::DwarfHints::default(),
        )
        .unwrap();
        assert!(mon_out.code.contains("MProg.load16"));
        assert!(mon_out.code.contains("MProg.load32"));
        assert!(mon_out.code.contains("Arm64.leBytes128"));
        assert!(mon_out.code.contains("evalMonadicOps_loadQ_step"));
        assert!(mon_out.code.contains("evalMonadicOps_loadPairQ_step"));
        assert!(mon_out.code.contains("evalMonadicOps_storeD_step"));
        assert!(mon_out.code.contains("evalMonadicOps_storeQ_step"));
        assert!(mon_out.code.contains("evalMonadicOps_storePairQ_step"));

        // Unified Monadic HighIR accepts and emits cleanly.
        assert!(high_emit::can_emit_monadic_high(&ir));
        let empty_hints = dwarf_hints::DwarfHints::default();
        let high_opts = high_emit::HighEmitOptions {
            hints: &empty_hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let high_out =
            high_emit::emit_monadic_high_section("w73_simd_mem", &ir, &high_opts).unwrap();
        assert!(high_out.contains("MProg.load16"));
        assert!(high_out.contains("MProg.load32"));
        assert!(high_out.contains("Arm64.leBytes128"));
    }

    #[test]
    fn toml_config_batch_out_of_source_with_manifest_shards_and_only() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_toml_batch_e2e");
        let _ = fs::remove_dir_all(&scratch);
        let pkg_dir = scratch.join("CaseStudies/Widget");
        let gen_dir = pkg_dir.join("Generated");
        let build_dir = pkg_dir.join("Proofs/Build");
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&build_dir).unwrap();
        fs::write(scratch.join("lakefile.lean"), "-- fake root\n").unwrap();
        fs::create_dir_all(scratch.join("Arm64")).unwrap();

        let add_bytes = fmt_inline_bytes(&[
            0x8b010000u32, // add x0, x0, x1
            0xd65f03c0u32, // ret
        ]);
        let inc_bytes = fmt_inline_bytes(&[
            0x91000400u32, // add x0, x0, #1
            0xd65f03c0u32, // ret
        ]);
        let atoms_src = format!(
            r#"namespace CaseStudies.Widget

@[expose] def add_twoAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := add_twoAtomId,
    debugName := ".text.add_two",
    bytes := [{add_bytes}],
    relocs := []
  }}

@[expose] def inc_oneAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := inc_oneAtomId,
    debugName := ".text.inc_one",
    bytes := [{inc_bytes}],
    relocs := []
  }}

end CaseStudies.Widget
"#
        );
        fs::write(gen_dir.join("WidgetAtoms.lean"), atoms_src).unwrap();

        let cfg_path = build_dir.join("decompile.toml");
        fs::write(
            &cfg_path,
            r#"
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
no_dwarf = true

[[fn]]
atom = "add_two"
fn_name = "addTwo"
out = "AddTwoDecomp.lean"

[[fn]]
atom = "inc_one"
fn_name = "incOne"
out = "IncOneDecomp.lean"
shards = 2
namespace = "CaseStudies.Widget.CustomInc"
emit_pure = false
"#,
        )
        .unwrap();

        let manifest_path = gen_dir.join(".rustExports.decompile.outputs");
        let cli = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            cfg_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli).unwrap();

        let add_out = gen_dir.join("AddTwoDecomp.lean");
        let inc_out = gen_dir.join("IncOneDecomp.lean");
        let inc_meta = gen_dir.join("IncOneDecomp/Meta.lean");
        let inc_s0 = gen_dir.join("IncOneDecomp/Shard0.lean");
        assert!(add_out.is_file());
        assert!(inc_out.is_file());
        assert!(inc_meta.is_file());
        assert!(inc_s0.is_file());

        let add_txt = fs::read_to_string(&add_out).unwrap();
        assert!(add_txt.contains("namespace CaseStudies.Widget.Generated.AddTwoDecomp"));
        assert!(add_txt.contains("def addTwoPure"));

        // Custom namespace with sharding must still import shards by file module path!
        let inc_txt = fs::read_to_string(&inc_out).unwrap();
        assert!(inc_txt.contains("public import CaseStudies.Widget.Generated.IncOneDecomp.Meta"));
        assert!(inc_txt.contains("public import CaseStudies.Widget.Generated.IncOneDecomp.Shard0"));
        assert!(inc_txt.contains("namespace CaseStudies.Widget.CustomInc"));
        assert!(!inc_txt.contains("VDec.Extract"));

        let manifest = fs::read_to_string(&manifest_path).unwrap();
        let lines: Vec<&str> = manifest.lines().collect();
        assert!(lines.contains(&"Generated/AddTwoDecomp.lean"));
        assert!(lines.contains(&"Generated/IncOneDecomp.lean"));
        assert!(lines.contains(&"Generated/IncOneDecomp/Meta.lean"));
        assert!(lines.contains(&"Generated/IncOneDecomp/Shard0.lean"));

        // `--only` filters cleanly without rewriting manifest.
        let cli_only = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            cfg_path.to_str().unwrap(),
            "--only",
            "addTwo",
            "-q",
        ])
        .unwrap();
        run(cli_only).unwrap();

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn w7_4_real_clang_o2_switch_dispatch_and_cyclic_vm_step() {
        let scratch = std::env::temp_dir().join(format!(
            "arm64_decompile_w7_4_jt_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let gen_dir = scratch.join("CaseStudies/SwitchDemo/Generated");
        fs::create_dir_all(&gen_dir).unwrap();

        let c_path = scratch.join("switch_demo.c");
        let o_path = scratch.join("switch_demo.o");
        fs::write(
            &c_path,
            r#"#include <stdint.h>

__attribute__((noinline))
uint64_t dispatch(uint64_t op, uint64_t a, uint64_t b) {
    switch (op) {
    case 0: return a + b;
    case 1: return a - b;
    case 2: return a * b;
    case 3: return a ^ b;
    case 4: return a & b;
    case 5: return a | b;
    case 6: return (a << (b & 63)) + 7;
    case 7: return (a >> (b & 63)) ^ 13;
    case 8: return a * 3 + b * 5 + 1;
    case 9: return (a + 1) * (b + 2);
    default: return 0xdeadbeefULL;
    }
}

__attribute__((noinline))
uint64_t vm_step(const uint8_t *code, uint64_t len, uint64_t acc) {
    for (uint64_t i = 0; i < len; i++) {
        switch (code[i]) {
        case 0: acc += 1; break;
        case 1: acc -= 3; break;
        case 2: acc *= 5; break;
        case 3: acc ^= 0x55; break;
        case 4: acc = (acc << 1) | (acc >> 63); break;
        case 5: acc = (acc >> 2) + 11; break;
        case 6: acc &= 0xffff; break;
        case 7: acc |= 0x100; break;
        case 8: acc = ~acc + 7; break;
        case 9: return acc;
        default: acc += i; break;
        }
    }
    return acc;
}
"#,
        )
        .unwrap();

        let compiled = test_compile_aarch64_c(
            &c_path,
            &o_path,
            &["-O2", "-ffunction-sections", "-fdata-sections"],
        );
        if !compiled {
            let _ = fs::remove_dir_all(&scratch);
            return;
        }

        let elf_bytes = fs::read(&o_path).unwrap();
        let obj = rust_obj2lean::trusted_extractor::parse_c_object("switch_demo.o", elf_bytes)
            .expect("parse_c_object");
        let bundle = rust_obj2lean::untrusted_atoms::extract::extract_atoms_from_objects(
            &[obj],
            &rust_obj2lean::untrusted_atoms::extract::ExtractOptions::default(),
        )
        .expect("extract_atoms_from_objects");

        // Emit BOTH inline `.rodata` atoms and `include_bytes%` `.bin`-sliced `.rodata` atoms.
        for use_bin in [false, true] {
            let atoms_path = gen_dir.join(if use_bin {
                "SwitchBinAtoms.lean"
            } else {
                "SwitchInlineAtoms.lean"
            });
            let mut emit_opts = rust_obj2lean::untrusted_atoms::emit::EmitAtomsOptions {
                namespace: Some("CaseStudies.SwitchDemo.Generated".to_string()),
                ..Default::default()
            };
            if use_bin {
                emit_opts.bin_file_name = Some("SwitchBinAtoms.bin".to_string());
                emit_opts.inline_bytes_threshold = 4;
            }
            let emitted = rust_obj2lean::untrusted_atoms::emit::emit_atoms_module(&emit_opts, &bundle);
            fs::write(&atoms_path, &emitted.lean_src).unwrap();
            if let Some(bin) = emitted.bin_bytes {
                fs::write(gen_dir.join("SwitchBinAtoms.bin"), bin).unwrap();
            }

            // 1. Decompile straight-line 10-arm `dispatch` with `--emit-high` (ZERO manual flags!).
            let dispatch_out = gen_dir.join(if use_bin {
                "DispatchBinHigh.lean"
            } else {
                "DispatchInlineHigh.lean"
            });
            let cli_dispatch = Cli::try_parse_from([
                "arm64-decompile",
                "--atoms",
                atoms_path.to_str().unwrap(),
                "--atom",
                "dispatch",
                "--emit-high",
                "--no-dwarf",
                "-q",
                "--out",
                dispatch_out.to_str().unwrap(),
            ])
            .unwrap();
            run(cli_dispatch).expect("dispatch --emit-high should succeed");
            let dispatch_lean = fs::read_to_string(&dispatch_out).unwrap();
            assert!(
                dispatch_lean.contains(".adrAnchor "),
                "dispatch missing .adrAnchor:\n{}",
                &dispatch_lean[..dispatch_lean.len().min(2000)]
            );
            assert!(
                dispatch_lean.contains(".jumpTable ["),
                "dispatch missing .jumpTable"
            );
            assert!(
                dispatch_lean.contains(".switch "),
                "dispatch missing Term.switch"
            );
            assert!(
                dispatch_lean.contains("match ") && dispatch_lean.contains("| _ => none"),
                "dispatch missing HighIR/Pure match expression"
            );
            assert!(
                dispatch_lean.contains("VDec.Extract.lookupSwitch"),
                "dispatch missing lookupSwitch TV proof"
            );
            assert!(
                dispatch_lean.contains("def dispatchHigh"),
                "dispatch missing HighIR definition"
            );

            // 2. Decompile cyclic 10-arm bytecode VM `vm_step` (LICM-hoisted `.rodata` base!)
            //    with `--emit-high` AND `--emit-monadic` (ZERO manual flags!).
            let vm_out = gen_dir.join(if use_bin {
                "VmStepBinHigh.lean"
            } else {
                "VmStepInlineHigh.lean"
            });
            let cli_vm = Cli::try_parse_from([
                "arm64-decompile",
                "--atoms",
                atoms_path.to_str().unwrap(),
                "--atom",
                "vm_step",
                "--emit-high",
                "--no-dwarf",
                "-q",
                "--out",
                vm_out.to_str().unwrap(),
            ])
            .unwrap();
            run(cli_vm).expect("vm_step --emit-high should succeed");
            let vm_lean = fs::read_to_string(&vm_out).unwrap();
            assert!(vm_lean.contains(".adrAnchor "), "vm_step missing .adrAnchor");
            assert!(vm_lean.contains(".jumpTable ["), "vm_step missing .jumpTable");
            assert!(vm_lean.contains(".switch "), "vm_step missing Term.switch");
            assert!(
                vm_lean.contains("match ") && vm_lean.contains("| _ => none"),
                "vm_step missing match expression"
            );
            assert!(
                vm_lean.contains("VDec.Extract.lookupSwitch"),
                "vm_step missing lookupSwitch TV proof"
            );
            assert!(
                vm_lean.contains("def vm_stepHighFuel"),
                "vm_step missing HighIR cyclic definition"
            );

            let vm_mon_out = gen_dir.join(if use_bin {
                "VmStepBinMon.lean"
            } else {
                "VmStepInlineMon.lean"
            });
            let cli_vm_mon = Cli::try_parse_from([
                "arm64-decompile",
                "--atoms",
                atoms_path.to_str().unwrap(),
                "--atom",
                "vm_step",
                "--emit-monadic",
                "--no-dwarf",
                "-q",
                "--out",
                vm_mon_out.to_str().unwrap(),
            ])
            .unwrap();
            run(cli_vm_mon).expect("vm_step --emit-monadic should succeed");
            let vm_mon_lean = fs::read_to_string(&vm_mon_out).unwrap();
            assert!(
                vm_mon_lean.contains("match ") && vm_mon_lean.contains("| _ => MProg.fail"),
                "vm_step monadic missing MProg match expression"
            );
            assert!(
                vm_mon_lean.contains("VDec.Extract.lookupSwitch"),
                "vm_step monadic missing lookupSwitch TV proof"
            );

            // 3. Census lifts BOTH `dispatch` and `vm_step` with zero `JumpTableOrTailBrFrame` failures!
            let (recs, _) =
                census::analyze_suite_str_with_dwarf("switch_demo", &emitted.lean_src, &gen_dir, None)
                    .expect("census analyze_suite_str_with_dwarf");
            assert_eq!(recs.len(), 2, "expected 2 code atoms in switch_demo");
            for rec in &recs {
                assert!(
                    rec.lift_error.is_none(),
                    "census failed to lift `{}`: {:?}",
                    rec.ident,
                    rec.lift_error
                );
                assert!(
                    rec.lift_blockers.is_empty(),
                    "census reported lift blockers for `{}`: {:?}",
                    rec.ident,
                    rec.lift_blockers
                );
            }
        }

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn w7_4_wide_ldrsw_signed_and_inline_computed_goto_patterns() {
        // Pattern A2: wide signed `ldrsw` table (including a negative offset pointing BEFORE the `br`!)
        // +0x00: b +0x0c (jump over backward case at +0x04..+0x08 to dispatch at +0x0c)
        // +0x04: movz x0, #100
        // +0x08: ret
        // +0x0c: cmp x0, #2          (SUBS xzr, x0, #2)
        // +0x10: b.hi +0x24 -> +0x34 (default)
        // +0x14: adrp x8, #0         [reloc AdrpHi21 -> roTbl]
        // +0x18: add x8, x8, #0      [reloc AddLo12 -> roTbl]
        // +0x1c: adr x9, #0x10 -> anchorOff = 0x2c
        // +0x20: ldrsw x10, [x8, x0, lsl #2]
        // +0x24: add x9, x9, x10     (shift = 0!)
        // +0x28: br x9
        // +0x2c: movz x0, #200       (k = 0 -> 0x2c + 0 = 0x2c)
        // +0x30: ret
        // +0x34: movz x0, #999       (default, also k = +8 -> 0x2c + 8 = 0x34)
        // +0x38: ret
        // Table entries (3 x i32 LE): [-0x28 (0x2c - 0x28 = 0x04), 0 (0x2c), +8 (0x34)]
        let mut ro_bytes = Vec::new();
        ro_bytes.extend_from_slice(&(-0x28i32).to_le_bytes());
        ro_bytes.extend_from_slice(&(0i32).to_le_bytes());
        ro_bytes.extend_from_slice(&(8i32).to_le_bytes());

        let words_a2: &[u32] = &[
            0x1400_0003, // +0x00: b +0x0c
            0xd280_0c80, // +0x04: movz x0, #100
            0xd65f_03c0, // +0x08: ret
            0xf100_081f, // +0x0c: cmp x0, #2
            0x5400_0128, // +0x10: b.hi +0x24 -> +0x34
            0x9000_0008, // +0x14: adrp x8, #0
            0x9100_0108, // +0x18: add x8, x8, #0
            0x1000_0089, // +0x1c: adr x9, +0x10 -> 0x2c
            0xb8a0_790a, // +0x20: ldrsw x10, [x8, x0, lsl #2]
            0x8b0a_0129, // +0x24: add x9, x9, x10
            0xd61f_0120, // +0x28: br x9
            0xd280_1900, // +0x2c: movz x0, #200
            0xd65f_03c0, // +0x30: ret
            0xd280_7ce0, // +0x34: movz x0, #999
            0xd65f_03c0, // +0x38: ret
        ];
        let bytes_a2: Vec<u8> = words_a2.iter().flat_map(|w| w.to_le_bytes()).collect();
        let tbl_target = atoms::TargetRef::Atom {
            id_expr: "roTblAtomId".to_string(),
            sec_off: 0,
        };
        let relocs_a2 = vec![
            atoms::ParsedReloc {
                offset: 0x14,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(tbl_target.clone()),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x18,
                kind: atoms::RelocKind::AddLo12,
                target: Some(tbl_target),
                addend: 0,
            },
        ];
        let mut rodata = atoms::RodataStore::default();
        rodata.insert_rodata("roTbl", ro_bytes);
        let mach_a2 = fn_lift::build_fn_mach_cfg_with_rodata(
            &bytes_a2,
            &relocs_a2,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
            &std::collections::BTreeSet::new(),
            &rodata,
        )
        .expect("Pattern A2 wide ldrsw CFG should build");
        let layout_a2 = fn_lift::infer_frame_layout(&mach_a2, 0, &[]).unwrap();
        let hints_a2 = fn_lift::compute_fn_hints(&mach_a2, layout_a2, &[0], &[0]).unwrap();
        let ir_a2 = fn_lift::lift_fn(&mach_a2, &hints_a2).expect("Pattern A2 should lift");
        assert!(
            ir_a2.blocks.iter().any(|b| matches!(
                &b.term,
                lift::Term::Switch { cases, .. }
                    if cases.len() == 3
                        && cases[0].0 == (-0x28i64) as u64
                        && cases[1].0 == 0
                        && cases[2].0 == 8
            )),
            "Pattern A2 should emit Term::Switch with signed negative offset: {:?}",
            ir_a2.blocks
        );
        let pure_a2 = pure_emit::emit_pure_section("wideSw", &ir_a2).unwrap();
        assert!(pure_a2.code.contains("match ") && pure_a2.code.contains("0xffffffffffffffd8#64"));

        // Pattern B: inline computed-goto (no `.rodata`!), 4 fixed-stride 8-byte arms:
        // +0x00: cmp x0, #3
        // +0x04: b.hi +0x30 -> +0x34 (default)
        // +0x08: adr x9, +0x0c -> anchorOff = 0x14
        // +0x0c: add x9, x9, x0, lsl #3
        // +0x10: br x9
        // +0x14: movz x0, #10; ret
        // +0x1c: movz x0, #20; ret
        // +0x24: movz x0, #30; ret
        // +0x2c: movz x0, #40; ret
        // +0x34: movz x0, #99; ret
        let words_b: &[u32] = &[
            0xf100_0c1f, // +0x00: cmp x0, #3
            0x5400_0188, // +0x04: b.hi +0x30 -> +0x34
            0x1000_0069, // +0x08: adr x9, +0x0c -> 0x14
            0x8b00_0d29, // +0x0c: add x9, x9, x0, lsl #3
            0xd61f_0120, // +0x10: br x9
            0xd280_0140, // +0x14: movz x0, #10
            0xd65f_03c0, // +0x18: ret
            0xd280_0280, // +0x1c: movz x0, #20
            0xd65f_03c0, // +0x20: ret
            0xd280_03c0, // +0x24: movz x0, #30
            0xd65f_03c0, // +0x28: ret
            0xd280_0500, // +0x2c: movz x0, #40
            0xd65f_03c0, // +0x30: ret
            0xd280_0c60, // +0x34: movz x0, #99
            0xd65f_03c0, // +0x38: ret
        ];
        let bytes_b: Vec<u8> = words_b.iter().flat_map(|w| w.to_le_bytes()).collect();
        let mach_b = fn_lift::build_fn_mach_cfg(
            &bytes_b,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .expect("Pattern B inline computed-goto CFG should build");
        let layout_b = fn_lift::infer_frame_layout(&mach_b, 0, &[]).unwrap();
        let hints_b = fn_lift::compute_fn_hints(&mach_b, layout_b, &[0], &[0]).unwrap();
        let ir_b = fn_lift::lift_fn(&mach_b, &hints_b).expect("Pattern B should lift");
        assert!(
            ir_b.blocks.iter().any(|b| matches!(
                &b.term,
                lift::Term::Switch { cases, .. } if cases.len() == 4
            )),
            "Pattern B should emit 4-arm Term::Switch: {:?}",
            ir_b.blocks
        );
        let default_hints = dwarf_hints::DwarfHints::default();
        let high_b = high_emit::emit_high_section(
            "inlineGoto",
            &ir_b,
            &high_emit::HighEmitOptions {
                hints: &default_hints,
                emit_lenses: false,
                rodata: None,
                typed_calls: false,
            },
        )
        .unwrap();
        assert!(high_b.contains("match ") && high_b.contains("| 0x3#64 =>"));
    }

    #[test]
    fn wave75_atomics_decode_lift_and_emit() {
        // Test barriers, hints, LDAR, STLR, LDAPR, LDADDAL, SWPAL, CASAL, LDAXR, STLXR.
        let words: &[u32] = &[
            0xd503_3bbf, // dmb ish
            0xd503_3f9f, // dsb sy
            0xd503_3fdf, // isb
            0xd503_3f5f, // clrex
            0xd503_203f, // yield (hint #1)
            0xd503_245f, // bti c (hint #34)
            0xc8df_fc02, // ldar x2, [x0]
            0xc89f_fc01, // stlr x1, [x0]
            0xf8bf_c003, // ldapr x3, [x0]
            0xf8e1_0004, // ldaddal x1, x4, [x0]
            0xf8e1_8005, // swpal x1, x5, [x0]
            0xc8e4_fc05, // casal x4, x5, [x0] (rs=x4, rt=x5, rn=x0 -> writes x4)
            0xc85f_fc06, // ldaxr x6, [x0]
            0xc807_fc06, // stlxr w7, x6, [x0] (rs=w7, rt=x6, rn=x0 -> writes w7)
            0x8b02_0080, // add x0, x4, x2
            0x8b03_0000, // add x0, x0, x3
            0x8b07_0000, // add x0, x0, x7
            0xd65f_03c0, // ret
        ];
        let bs = words_to_bytes(words);
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default())
            .expect("atomic CFG should build");
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).expect("atomics should lift");

        let ops = &ir.blocks[0].ops;
        assert!(ops.iter().any(|o| matches!(o, lift::Op::LoadAtomic { width: decode::MemWidth::X64, out64: true, .. })));
        assert!(ops.iter().any(|o| matches!(o, lift::Op::StoreAtomic { width: decode::MemWidth::X64, .. })));
        assert!(ops.iter().any(|o| matches!(o, lift::Op::AtomicRmw { op: decode::AtomicOp::ADD, width: decode::MemWidth::X64, out64: true, .. })));
        assert!(ops.iter().any(|o| matches!(o, lift::Op::AtomicRmw { op: decode::AtomicOp::SWP, width: decode::MemWidth::X64, out64: true, .. })));
        assert!(ops.iter().any(|o| matches!(o, lift::Op::Cas { width: decode::MemWidth::X64, out64: true, .. })));
        assert!(ops.iter().any(|o| matches!(o, lift::Op::Stxr { width: decode::MemWidth::X64, .. })));

        // Pure extractor must reject atomics; monadic & unified high must accept.
        assert!(pure_emit::emit_pure_section("atomicMix", &ir).is_err());
        assert!(high_emit::can_emit_monadic_high(&ir));

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "atomicMix",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.atomicMixAtom",
            debug_name: ".text.atomicMix",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module_with_options(
            &emit_cfg,
            &bs,
            &mach,
            &hints,
            &ir,
            &emit::FnEmitOptions {
                emit_pure: false,
                emit_monadic: true,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: None,
                ..Default::default()
            },
        )
        .expect("monadic emission for atomics should succeed");
        let default_hints = dwarf_hints::DwarfHints::default();
        let high_emitted = high_emit::emit_monadic_high_section(
            "atomicMix",
            &ir,
            &high_emit::HighEmitOptions {
                hints: &default_hints,
                emit_lenses: false,
                rodata: None,
                typed_calls: false,
            },
        )
        .expect("unified monadic HighIR emission for atomics should succeed");
        assert!(high_emitted.contains("MProg.atomicRmw"));
        assert!(high_emitted.contains("MProg.cas"));
        assert!(high_emitted.contains("MProg.stxr"));
        assert!(emitted.contains(".barrier 0xb#4 0x5#3"));
        assert!(emitted.contains(".hint 0x1#7"));
        assert!(emitted.contains(".loadAtomic .X64 true"));
        assert!(emitted.contains(".storeAtomic .X64"));
        assert!(emitted.contains(".atomicRmw .ADD .X64 true"));
        assert!(emitted.contains(".atomicRmw .SWP .X64 true"));
        assert!(emitted.contains(".cas .X64 true"));
        assert!(emitted.contains(".stxr .X64"));
        assert!(emitted.contains("MProg.loadAtomic"));
        assert!(emitted.contains("MProg.storeAtomic p0 .X64"));
        assert!(emitted.contains("MProg.atomicRmw"));
        assert!(emitted.contains("MProg.cas"));
        assert!(emitted.contains("MProg.stxr"));
        assert!(emitted.contains("MProg.readAtomic_bind"));
        assert!(emitted.contains("MProg.writeAtomic_bind"));
        assert!(emitted.contains("MProg.atomicRmwOp_bind"));
        assert!(emitted.contains("MProg.casOp_bind"));
        assert!(emitted.contains("MProg.stxrOp_bind"));
    }

    #[test]
    fn wave75_general_stack_frames_alloca_and_tail_call() {
        use crate::atoms::{ParsedReloc, RelocKind, TargetRef};
        // 1. Escaped alloca accessed via `x29` negative unscaled offset (`stur q0, [x29, #-21]`)
        //    plus a modified `x19` stored into the same buffer (must NOT be misclassified as a
        //    callee-saved spill!) + large frame_size = 8192 + tail call with non-empty allocas.
        //    Layout:
        //      sub sp, sp, #2, lsl #12       (spOff = -8192)
        //      stp x29, x30, [sp, #8160]     (callee spill at rel 8160, 8168) -- imm7=1020 doesn't fit, so:
        //      Instead use two-step:
        //      stp x29, x30, [sp, #-32]!     (spOff = -32; x29/x30 at -32, -24)
        //      str x19, [sp, #16]            (callee spill x19 at -16)
        //      mov x29, sp                   (x29 = entrySp - 32)
        //      sub sp, sp, #64               (spOff = -96; buffer at [-96, -32) -> rel [0, 64))
        //      mov x19, x0                   (x19 is now computed, NOT untouched callee!)
        //      str x19, [sp, #16]            (stores computed x19 into local buffer at -80!)
        //      stur q0, [x29, #-21]          (unaligned access at entrySp - 53 -> rel 43, bytes [43..59))
        //      add x0, sp, #0                (address of local buffer escapes to callee)
        //      bl helper                     (call26 -> sym "helper")
        //      add sp, sp, #64               (spOff = -32)
        //      ldr x19, [sp, #16]            (restore x19)
        //      ldp x29, x30, [sp], #32       (spOff = 0)
        //      b tail_target                 (jump26 with spOff == 0 and non-empty allocas!)
        let words: &[u32] = &[
            0xa9be_7bfd, // stp x29, x30, [sp, #-32]!
            0xf900_0bf3, // str x19, [sp, #16]
            0x9100_03fd, // mov x29, sp
            0xd101_03ff, // sub sp, sp, #64
            0xaa00_03f3, // mov x19, x0
            0xf900_0bf3, // str x19, [sp, #16]
            0x3c9e_b3a0, // stur q0, [x29, #-21]
            0x9100_03e0, // add x0, sp, #0
            0x9400_0000, // bl helper (reloc at +0x20)
            0x9101_03ff, // add sp, sp, #64
            0xf940_0bf3, // ldr x19, [sp, #16]
            0xa8c2_7bfd, // ldp x29, x30, [sp], #32
            0xd65f_03c0, // ret
        ];
        let bs = words_to_bytes(words);
        let relocs = vec![ParsedReloc {
            offset: 0x20,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "helper".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let call_sigs = vec![
            fn_lift::CallSig {
                sym_id: 0,
                target: TargetRef::Sym {
                    name: "helper".to_string(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
            fn_lift::CallSig {
                sym_id: 1,
                target: TargetRef::Sym {
                    name: "tail_target".to_string(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
        ];
        let mach = fn_lift::build_fn_mach_cfg(
            &bs,
            &relocs,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .expect("general stack frame CFG should build");
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[])
            .expect("auto-inferred alloca with unaligned x29 & non-callee x19 should succeed");
        assert!(!lay.alloca_sizes().is_empty(), "expected non-empty inferred alloca");
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints)
            .expect("general stack frame with unaligned x29 & non-callee x19 should lift");
        assert!(matches!(ir.blocks[0].term, lift::Term::Ret(_)));

        // 1b. `jump26` tail call with non-empty allocas succeeds when `sp_off == 0` and callee-saved regs are restored.
        let mut words_tail = words.to_vec();
        *words_tail.last_mut().unwrap() = 0x1400_0000; // b tail_target
        let bs_tail = words_to_bytes(&words_tail);
        let mut relocs_tail = relocs.clone();
        relocs_tail.push(ParsedReloc {
            offset: 0x30,
            kind: RelocKind::Jump26,
            target: Some(TargetRef::Sym {
                name: "tail_target".to_string(),
                weak: false,
            }),
            addend: 0,
        });
        let mach_tail = fn_lift::build_fn_mach_cfg(
            &bs_tail,
            &relocs_tail,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let lay_tail = fn_lift::infer_frame_layout(&mach_tail, 0, &[]).unwrap();
        assert!(!lay_tail.alloca_sizes().is_empty());
        let hints_tail = fn_lift::compute_fn_hints(&mach_tail, lay_tail, &[0], &[0]).unwrap();
        let ir_tail = fn_lift::lift_fn(&mach_tail, &hints_tail)
            .expect("jump26 tail call with non-empty allocas should lift");
        assert!(!ir_tail.allocas.is_empty());
        assert!(matches!(
            ir_tail.blocks[0].term,
            lift::Term::TailCall { sym_id: 1, .. }
        ));

        // 2. Single-register SP pre-index STR / post-index LDR + large frame (8192 > 4096):
        //    str x30, [sp, #-16]!
        //    sub sp, sp, #2, lsl #12    (frame_size = 8208 > 4096)
        //    add x0, sp, #0
        //    bl helper
        //    add sp, sp, #2, lsl #12
        //    ldr x30, [sp], #16
        //    ret
        let words2: &[u32] = &[
            0xf81f_0ffe, // str x30, [sp, #-16]!
            0xd140_0bff, // sub sp, sp, #2, lsl #12 (#8192)
            0x9100_03e0, // add x0, sp, #0
            0x9400_0000, // bl helper (reloc at +0x0c)
            0x9140_0bff, // add sp, sp, #2, lsl #12 (#8192)
            0xf841_07fe, // ldr x30, [sp], #16
            0xd65f_03c0, // ret
        ];
        let bs2 = words_to_bytes(words2);
        let relocs2 = vec![ParsedReloc {
            offset: 0x0c,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "helper".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let mach2 = fn_lift::build_fn_mach_cfg(
            &bs2,
            &relocs2,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .expect("single-reg SP pre/post + large frame CFG should build");
        let lay2 = fn_lift::infer_frame_layout(&mach2, 0, &[])
            .expect("frame_size 8208 (> 4096) with single-reg SP pre/post should succeed");
        assert_eq!(lay2.frame_size, 8208);
        let hints2 = fn_lift::compute_fn_hints(&mach2, lay2, &[], &[0]).unwrap();
        let ir2 = fn_lift::lift_fn(&mach2, &hints2)
            .expect("single-reg SP pre/post + large frame should lift");
        assert!(!ir2.allocas.is_empty());
    }

    #[test]
    fn wave75_ldst128_lo12_and_v0_entry_param() {
        use crate::atoms::{ParsedReloc, RelocKind, TargetRef};
        // 1. `.ldst128Lo12` relocation: `adrp x8, sym; ldr q0, [x8, :lo12:sym]; str q0, [x0]; ret`
        let words: &[u32] = &[
            0x9000_0008, // adrp x8, #0 (reloc adrPrePage21)
            0x3dc0_0100, // ldr q0, [x8, #0] (reloc ldst128Lo12)
            0x3d80_0000, // str q0, [x0, #0]
            0xd65f_03c0, // ret
        ];
        let bs = words_to_bytes(words);
        let relocs = vec![
            ParsedReloc {
                offset: 0x0,
                kind: RelocKind::AdrpHi21,
                target: Some(TargetRef::Sym {
                    name: "const_vec".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x4,
                kind: RelocKind::Ldst128Lo12,
                target: Some(TargetRef::Sym {
                    name: "const_vec".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
        ];
        let mach = fn_lift::build_fn_mach_cfg(&bs, &relocs, &[], &fn_lift::IndirectSigs::default())
            .expect("ldst128Lo12 CFG should build");
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).expect("ldst128Lo12 should lift");
        assert!(ir.blocks[0].ops.iter().any(|o| matches!(o, lift::Op::LoadQ { .. })));
        assert!(ir.blocks[0].ops.iter().any(|o| matches!(o, lift::Op::StoreQ { .. })));

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "copyVecConst",
            atom_import: "MyLib.Generated.MyLibAtoms",
            atom_expr: "MyLib.copyVecConstAtom",
            debug_name: ".text.copyVecConst",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(emitted.contains(".ldstLo12 0 (.sym \"const_vec\" false) (0) .ldst128Lo12"));

        // 2. Live-in `v0` FP/SIMD entry argument (`fmov x0, d0; ret`):
        let words_v0: &[u32] = &[
            0x9e66_0000, // fmov x0, d0
            0xd65f_03c0, // ret
        ];
        let bs_v0 = words_to_bytes(words_v0);
        let mach_v0 = fn_lift::build_fn_mach_cfg(&bs_v0, &[], &[], &fn_lift::IndirectSigs::default())
            .unwrap();
        let lay_v0 = fn_lift::infer_frame_layout(&mach_v0, 0, &[]).unwrap();
        let hints_v0 = fn_lift::compute_fn_hints(&mach_v0, lay_v0, &[], &[0]).unwrap();
        assert_eq!(
            hints_v0.block_ins[0].ssa_locs,
            vec![(fn_lift::Loc::Vreg(0), cfg::IrTy::V128)]
        );
        let ir_v0 = fn_lift::lift_fn(&mach_v0, &hints_v0).expect("v0 entry param should lift");
        assert_eq!(ir_v0.params, vec![lift::ParamTy::V128]);
    }

    #[test]
    fn cli_prove_equiv_and_config_equiv_end_to_end() {
        // Two equivalent AArch64 implementations of `f(x0, x1) = (x0 + x1) * 2`
        // plus one buggy implementation `(x0 + x1) * 4`:
        //   o0:    add x0, x0, x1; add x0, x0, x0; ret
        //   o2:    add x8, x0, x1; lsl x0, x8, #1; ret
        //   buggy: add x8, x0, x1; lsl x0, x8, #2; ret
        let o0_words: &[u32] = &[
            0x8b01_0000, // add x0, x0, x1
            0x8b00_0000, // add x0, x0, x0
            0xd65f_03c0, // ret
        ];
        let o2_words: &[u32] = &[
            0x8b01_0008, // add x8, x0, x1
            0xd37f_f900, // lsl x0, x8, #1 (ubfm x0, x8, #63, #62)
            0xd65f_03c0, // ret
        ];
        let buggy_words: &[u32] = &[
            0x8b01_0008, // add x8, x0, x1
            0xd37e_f500, // lsl x0, x8, #2 (ubfm x0, x8, #62, #61)
            0xd65f_03c0, // ret
        ];

        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../target/test_prove_equiv_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let gen_dir = dir.join("Generated");
        let build_dir = dir.join("Proofs/Build");
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&build_dir).unwrap();

        let atoms_lean = format!(
            r#"namespace TestPkg.Generated

@[expose] def doubleSumO0Atom : AtomSep.ObjLink.CodeAtom :=
  {{ id := 1,
    debugName := "double_sum_o0",
    bytes := [{o0}],
    relocs := []
  }}

@[expose] def doubleSumO2Atom : AtomSep.ObjLink.CodeAtom :=
  {{ id := 2,
    debugName := "double_sum_o2",
    bytes := [{o2}],
    relocs := []
  }}

@[expose] def doubleSumBuggyAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := 3,
    debugName := "double_sum_buggy",
    bytes := [{buggy}],
    relocs := []
  }}

end TestPkg.Generated
"#,
            o0 = fmt_inline_bytes(o0_words),
            o2 = fmt_inline_bytes(o2_words),
            buggy = fmt_inline_bytes(buggy_words),
        );
        let atoms_path = gen_dir.join("DemoAtoms.lean");
        fs::write(&atoms_path, atoms_lean).unwrap();

        // 1. CLI `--prove-equiv --z3-check` parsing & execution on equivalent pair.
        let out_equiv = gen_dir.join("DoubleSumEquiv.lean");
        let cli = Cli::try_parse_from([
            "arm64-decompile",
            "--prove-equiv",
            "--z3-check",
            "--no-dwarf",
            "--quiet",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--src-atoms",
            atoms_path.to_str().unwrap(),
            "--src-atom",
            "doubleSumO0",
            "--atom",
            "doubleSumO2",
            "--src-import",
            "TestPkg.Generated.DemoAtoms",
            "--atom-import",
            "TestPkg.Generated.DemoAtoms",
            "--src-decomp-import",
            "TestPkg.Generated.DoubleSumO0Decomp",
            "--bin-decomp-import",
            "TestPkg.Generated.DoubleSumO2Decomp",
            "--src-fn-name",
            "doubleSumO0",
            "--bin-fn-name",
            "doubleSumO2",
            "--fn-name",
            "doubleSumEquiv",
            "--namespace",
            "TestPkg.Generated.DoubleSumEquiv",
            "--out",
            out_equiv.to_str().unwrap(),
        ])
        .expect("CLI --prove-equiv flags should parse");
        run(cli).expect("--prove-equiv --z3-check should succeed on equivalent pair");
        let emitted = fs::read_to_string(&out_equiv).unwrap();
        assert!(emitted.contains("public import ProofLib.VDec.Transfer.AutoEquiv"));
        assert!(emitted.contains("public import TestPkg.Generated.DoubleSumO0Decomp"));
        assert!(emitted.contains("public import TestPkg.Generated.DoubleSumO2Decomp"));
        assert!(emitted.contains("public theorem doubleSumEquiv_pure_equiv"));
        assert!(emitted.contains("doubleSumO0Pure x0 x1 = doubleSumO2Pure x0 x1"));
        assert!(emitted.contains("vdec_tv_pure"));
        assert!(emitted.contains("VDec.Transfer.liftFnAtom_autoEquiv_pure_reg"));
        assert!(!emitted.contains("sorry"));
        assert!(!emitted.contains("bv_decide"));
        assert!(!emitted.contains("bv_oracle"));

        // 2. CLI `--prove-equiv --z3-check` must abort on a buggy pair when `z3` is on PATH.
        let out_buggy = gen_dir.join("BuggyEquiv.lean");
        let cli_buggy = Cli::try_parse_from([
            "arm64-decompile",
            "--prove-equiv",
            "--z3-check",
            "--no-dwarf",
            "--quiet",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--src-atom",
            "doubleSumO0",
            "--atom",
            "doubleSumBuggy",
            "--namespace",
            "TestPkg.Generated.BuggyEquiv",
            "--out",
            out_buggy.to_str().unwrap(),
        ])
        .unwrap();
        let has_z3 = std::process::Command::new("z3")
            .arg("--version")
            .output()
            .is_ok();
        if has_z3 {
            let err = run(cli_buggy).unwrap_err();
            assert!(
                err.to_string().contains("counterexample"),
                "expected Z3 counterexample error, got: {}",
                err
            );
            assert!(
                !out_buggy.exists(),
                "must not write Lean file when Z3 finds a counterexample"
            );
        }

        // 3. `decompile.toml` with `[[fn]]` + `[[equiv]]` + `--out-manifest`.
        let toml_path = build_dir.join("decompile.toml");
        let manifest_path = gen_dir.join("vdec.manifest");
        fs::write(
            &toml_path,
            r#"
base_dir = "../.."
atoms = "Generated/DemoAtoms.lean"
out_dir = "Generated"
no_dwarf = true

[[fn]]
atom = "doubleSumO0"
out = "DoubleSumO0Decomp.lean"
namespace = "TestPkg.Generated.DoubleSumO0Decomp"
atom_import = "TestPkg.Generated.DemoAtoms"

[[fn]]
atom = "doubleSumO2"
out = "DoubleSumO2Decomp.lean"
namespace = "TestPkg.Generated.DoubleSumO2Decomp"
atom_import = "TestPkg.Generated.DemoAtoms"

[[equiv]]
src_atom = "doubleSumO0"
bin_atom = "doubleSumO2"
cert_name = "doubleSumToml"
src_decomp_import = "TestPkg.Generated.DoubleSumO0Decomp"
bin_decomp_import = "TestPkg.Generated.DoubleSumO2Decomp"
namespace = "TestPkg.Generated.DoubleSumTomlEquiv"
out = "DoubleSumTomlEquiv.lean"
z3_check = true
"#,
        )
        .unwrap();

        let cfg_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            toml_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(cfg_cli).expect("--config with [[fn]] + [[equiv]] should succeed");

        let manifest = fs::read_to_string(&manifest_path).unwrap();
        assert!(manifest.contains("Generated/DoubleSumO0Decomp.lean"));
        assert!(manifest.contains("Generated/DoubleSumO2Decomp.lean"));
        assert!(manifest.contains("Generated/DoubleSumTomlEquiv.lean"));

        let toml_equiv = fs::read_to_string(gen_dir.join("DoubleSumTomlEquiv.lean")).unwrap();
        assert!(toml_equiv.contains("public theorem doubleSumToml_pure_equiv"));
        assert!(toml_equiv.contains("doubleSumO0Pure x0 x1 = doubleSumO2Pure x0 x1"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn w8_2_whole_crate_18_fns_plan_toml_shared_lenses_and_clone_transfer() {
        let scratch = std::env::temp_dir().join(format!(
            "arm64_decompile_w8_2_e2e_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let pkg_dir = scratch.join("W82Crate");
        let gen_dir = pkg_dir.join("Generated");
        let impl_dir = pkg_dir.join("Implementation");
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&impl_dir).unwrap();

        let c_path = impl_dir.join("w82_crate.c");
        let o_path = impl_dir.join("w82_crate.o");
        fs::write(
            &c_path,
            r#"#include <stdint.h>

struct NodeHdr {
    uint64_t id;
    uint32_t tag;
    uint32_t flags;
};

struct AccumState {
    uint64_t sum;
    uint64_t count;
};

// === Wave 0: Leaves (9 functions, including 3 monomorphized clones) ===

__attribute__((noinline))
uint64_t leaf_hdr_hash(const struct NodeHdr *hdr) {
    uint64_t h = hdr->id ^ ((uint64_t)hdr->tag << 32) ^ (uint64_t)hdr->flags;
    return (h * 0x9e3779b97f4a7c15ULL) ^ (h >> 17);
}

__attribute__((noinline))
uint64_t leaf_hdr_flags_ok(const struct NodeHdr *hdr, uint64_t mask) {
    if ((hdr->flags & (uint32_t)mask) != 0) {
        return hdr->id + (uint64_t)hdr->tag;
    }
    return (uint64_t)hdr->flags + 1ULL;
}

__attribute__((noinline))
uint64_t leaf_accum_add(struct AccumState *acc, uint64_t delta) {
    uint64_t next = acc->sum + delta;
    acc->sum = next;
    if (delta != 0) {
        acc->count = acc->count + 1ULL;
    }
    return next;
}

__attribute__((noinline))
uint64_t leaf_accum_merge(struct AccumState *dst, const struct AccumState *src) {
    uint64_t s = dst->sum + src->sum;
    dst->sum = s;
    if (src->count != 0) {
        dst->count = dst->count + src->count;
    }
    return s;
}

__attribute__((noinline))
uint64_t leaf_accum_transfer(struct AccumState *dst, struct AccumState *src, uint64_t amount) {
    uint64_t moved = (src->sum >= amount) ? amount : src->sum;
    src->sum = src->sum - moved;
    dst->sum = dst->sum + moved;
    if (moved != 0) {
        dst->count = dst->count + 1ULL;
    }
    return moved;
}

__attribute__((noinline))
uint64_t leaf_mix_scalar(uint64_t a, uint64_t b) {
    return ((a ^ (b << 7)) + (b >> 3)) ^ 0x517cc1b727220a95ULL;
}

__attribute__((noinline))
uint64_t slice_mix_u64(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t t = (a ^ (b << 3)) + (c * 17ULL);
    return t ^ (t >> 5) ^ a;
}

__attribute__((noinline))
uint64_t slice_mix_usize(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t t = (a ^ (b << 3)) + (c * 17ULL);
    return t ^ (t >> 5) ^ a;
}

__attribute__((noinline))
uint64_t slice_mix_key(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t t = (a ^ (b << 3)) + (c * 17ULL);
    return t ^ (t >> 5) ^ a;
}

// === Wave 1: Mid-level callers (4 functions) ===

__attribute__((noinline))
uint64_t mid_score_node(const struct NodeHdr *hdr, uint64_t salt) {
    uint64_t h = leaf_hdr_hash(hdr);
    return leaf_mix_scalar(h, salt) ^ 1ULL;
}

__attribute__((noinline))
uint64_t mid_apply_node(const struct NodeHdr *hdr, struct AccumState *acc) {
    uint64_t h = leaf_hdr_hash(hdr);
    return leaf_accum_add(acc, h) + 1ULL;
}

__attribute__((noinline))
uint64_t mid_fold_clones(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t r1 = slice_mix_u64(a, b, c);
    uint64_t r2 = slice_mix_usize(b, c, r1);
    uint64_t r3 = slice_mix_key(c, r1, r2);
    return r1 ^ r2 ^ r3;
}

__attribute__((noinline))
uint64_t mid_rebalance(struct AccumState *dst, struct AccumState *src, const struct NodeHdr *hdr) {
    uint64_t amt = leaf_hdr_flags_ok(hdr, 0xffULL);
    return leaf_accum_transfer(dst, src, amt) + 1ULL;
}

// === Wave 2: Top-level callers (2 functions) ===

__attribute__((noinline))
uint64_t top_process_pair(
    const struct NodeHdr *hdr,
    struct AccumState *primary,
    struct AccumState *backup
) {
    uint64_t s1 = mid_apply_node(hdr, primary);
    uint64_t s2 = mid_rebalance(primary, backup, hdr);
    uint64_t s3 = leaf_accum_merge(backup, primary);
    return s1 + s2 + s3;
}

__attribute__((noinline))
uint64_t top_summarize(const struct NodeHdr *hdr, struct AccumState *acc, uint64_t seed) {
    uint64_t sc = mid_score_node(hdr, seed);
    uint64_t fl = mid_fold_clones(sc, seed, hdr->id);
    return leaf_accum_add(acc, fl) ^ seed;
}

// === Wave 3: Crate entry root (1 function) ===

__attribute__((noinline))
uint64_t crate_entry(
    const struct NodeHdr *hdr,
    struct AccumState *primary,
    struct AccumState *backup,
    uint64_t seed
) {
    uint64_t a = top_process_pair(hdr, primary, backup);
    uint64_t b = top_summarize(hdr, primary, seed ^ a);
    return a ^ b;
}

// === Unreachable cold/dead helpers (2 functions, pruned by --roots crate_entry) ===

__attribute__((noinline))
uint64_t dead_cold_helper_1(uint64_t x) {
    return (x * 31ULL) ^ 0x9e3779b97f4a7c15ULL;
}

__attribute__((noinline))
uint64_t dead_cold_helper_2(uint64_t x, uint64_t y) {
    return dead_cold_helper_1(x + y) ^ y;
}
"#,
        )
        .unwrap();

        let compiled = test_compile_aarch64_c(
            &c_path,
            &o_path,
            &[
                "-O2",
                "-g",
                "-fno-slp-vectorize",
                "-fno-vectorize",
                "-ffunction-sections",
                "-fdata-sections",
            ],
        );
        if !compiled {
            let _ = fs::remove_dir_all(&scratch);
            return;
        }

        let elf_bytes = fs::read(&o_path).unwrap();
        let obj = rust_obj2lean::trusted_extractor::parse_c_object("w82_crate.o", elf_bytes)
            .expect("parse_c_object");
        let bundle = rust_obj2lean::untrusted_atoms::extract::extract_atoms_from_objects(
            &[obj],
            &rust_obj2lean::untrusted_atoms::extract::ExtractOptions::default(),
        )
        .expect("extract_atoms_from_objects");

        let atoms_path = gen_dir.join("W82CrateAtoms.lean");
        let emit_opts = rust_obj2lean::untrusted_atoms::emit::EmitAtomsOptions {
            namespace: Some("W82CrateAtoms".to_string()),
            ..Default::default()
        };
        let emitted = rust_obj2lean::untrusted_atoms::emit::emit_atoms_module(&emit_opts, &bundle);
        fs::write(&atoms_path, &emitted.lean_src).unwrap();

        // 1. Run `--plan --roots crate_entry --plan-json ... --emit-toml ...`
        let plan_md_path = pkg_dir.join("plan.md");
        let plan_json_path = pkg_dir.join("plan.json");
        let toml_path = pkg_dir.join("decompile.toml");
        let plan_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--plan",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--dwarf",
            o_path.to_str().unwrap(),
            "--roots",
            "crate_entry",
            "--plan-json",
            plan_json_path.to_str().unwrap(),
            "--emit-toml",
            toml_path.to_str().unwrap(),
            "--out",
            plan_md_path.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(plan_cli).expect("--plan on 18-function crate should succeed");

        let plan_md = fs::read_to_string(&plan_md_path).unwrap();
        assert!(plan_md.contains("# Whole-Crate Verification Plan"));
        assert!(plan_md.contains("## Topological Wave Schedule"));
        assert!(plan_md.contains("| 0 |"));
        assert!(plan_md.contains("| 3 |"));

        let plan_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&plan_json_path).unwrap()).unwrap();
        let total_atoms = plan_json["total_atoms"].as_u64().unwrap();
        let reachable_atoms = plan_json["reachable_atoms"].as_u64().unwrap();
        let lifted_atoms = plan_json["lifted_atoms"].as_u64().unwrap();
        let pruned_atoms = plan_json["pruned_atoms"].as_array().unwrap();
        let waves = plan_json["waves"].as_array().unwrap();
        let dedup_clones = plan_json["deduplicated_clones"].as_u64().unwrap();
        let shared_structs = plan_json["shared_structs"].as_array().unwrap();

        assert!(total_atoms >= 18, "expected >= 18 total atoms, got {}", total_atoms);
        assert!(
            pruned_atoms.len() >= 2
                && pruned_atoms.iter().any(|v| v.as_str() == Some("dead_cold_helper_1"))
                && pruned_atoms.iter().any(|v| v.as_str() == Some("dead_cold_helper_2")),
            "expected dead_cold_helper_1 and dead_cold_helper_2 pruned: {:?}",
            pruned_atoms
        );
        assert!(waves.len() >= 4, "expected >= 4 topological SCC waves, got {}", waves.len());
        assert!(lifted_atoms >= 15, "expected >= 15 lifted atoms, got {}", lifted_atoms);
        assert_eq!(
            lifted_atoms, reachable_atoms,
            "expected 100% of reachable atoms lifted ({} / {})",
            lifted_atoms, reachable_atoms
        );
        assert!(
            dedup_clones >= 2,
            "expected >= 2 deduplicated monomorphized clones, got {}",
            dedup_clones
        );
        assert!(
            shared_structs.iter().any(|v| v.as_str() == Some("NodeHdr"))
                && shared_structs.iter().any(|v| v.as_str() == Some("AccumState")),
            "expected NodeHdr and AccumState in shared_structs: {:?}",
            shared_structs
        );

        // Verify interprocedural RO/RW/Struct pointer summaries + disjoint RW pairs + stack depth
        // propagated all the way up to `crate_entry` (Wave 3) and `top_process_pair` (Wave 2).
        let nodes = plan_json["nodes"].as_object().unwrap();
        let entry_node = nodes
            .values()
            .find(|n| n["exported_syms"].as_array().unwrap().iter().any(|s| s == "crate_entry"))
            .expect("crate_entry node must exist");
        let entry_params = entry_node["params"].as_array().unwrap();
        assert_eq!(
            entry_params[0]["access"],
            serde_json::json!({"StructReadOnly": "NodeHdr"}),
            "crate_entry param 0 should propagate StructReadOnly(NodeHdr): {:?}",
            entry_params
        );
        assert_eq!(
            entry_params[1]["access"],
            serde_json::json!({"StructReadWrite": "AccumState"}),
            "crate_entry param 1 should propagate StructReadWrite(AccumState): {:?}",
            entry_params
        );
        assert_eq!(
            entry_params[2]["access"],
            serde_json::json!({"StructReadWrite": "AccumState"}),
            "crate_entry param 2 should propagate StructReadWrite(AccumState): {:?}",
            entry_params
        );
        assert!(
            !entry_node["disjoint_rw_pairs"].as_array().unwrap().is_empty(),
            "crate_entry should have non-empty disjoint_rw_pairs"
        );
        assert!(
            entry_node["max_callee_stack"].as_u64().unwrap() > 0,
            "crate_entry should propagate max_callee_stack > 0"
        );

        let toml_src = fs::read_to_string(&toml_path).unwrap();
        assert!(
            toml_src.contains("out_dir = \"Generated/VDec\""),
            "emitted TOML missing Generated/VDec out_dir:\n{}",
            toml_src
        );
        assert!(
            toml_src.contains("atom_import = \"W82CrateAtoms\""),
            "emitted TOML missing atom_import:\n{}",
            toml_src
        );
        assert!(
            toml_src.contains("shared_lenses = \"W82CrateLenses.lean\""),
            "emitted TOML missing shared_lenses:\n{}",
            toml_src
        );
        assert!(
            toml_src.contains("[[equiv]]"),
            "emitted TOML missing [[equiv]] entries for monomorphized clones:\n{}",
            toml_src
        );

        // 2. Run `--config decompile.toml --out-manifest manifest.txt`
        let manifest_path = pkg_dir.join("manifest.txt");
        let batch_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            toml_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(batch_cli).expect("--config on planned decompile.toml should succeed");

        let manifest = fs::read_to_string(&manifest_path).unwrap();
        let manifest_lines: Vec<&str> = manifest.lines().filter(|l| !l.trim().is_empty()).collect();
        assert!(
            manifest_lines.iter().any(|l| l.ends_with("W82CrateLenses.lean")),
            "manifest missing shared lenses module:\n{}",
            manifest
        );
        let decomp_count = manifest_lines.iter().filter(|l| l.ends_with("Decomp.lean")).count();
        let equiv_count = manifest_lines.iter().filter(|l| l.ends_with("Equiv.lean")).count();
        assert_eq!(decomp_count as u64, lifted_atoms, "expected one *Decomp.lean per lifted fn");
        assert_eq!(equiv_count as u64, dedup_clones, "expected one *Equiv.lean per deduplicated clone");

        // Shared lenses module defines both structs once.
        let lenses_lean = fs::read_to_string(gen_dir.join("VDec").join("W82CrateLenses.lean")).unwrap();
        assert!(lenses_lean.contains("structure NodeHdr where"));
        assert!(lenses_lean.contains("structure AccumState where"));
        assert!(lenses_lean.contains("AccumState.sumLens"));
        assert!(lenses_lean.contains("NodeHdr.idLens"));

        // Every generated `.lean` file has zero sorry / bv_decide / bv_oracle, and individual
        // `*Decomp.lean` files import `W82CrateLenses` without duplicating `structure`/`FieldLens`.
        let mut saw_lens_rewrite_in_decomp = false;
        for rel in &manifest_lines {
            let full = pkg_dir.join(rel);
            let src = fs::read_to_string(&full)
                .unwrap_or_else(|e| panic!("failed reading {}: {}", full.display(), e));
            assert!(!src.contains("sorry"), "{} contains sorry", rel);
            assert!(!src.contains("bv_decide"), "{} contains bv_decide", rel);
            assert!(!src.contains("bv_oracle"), "{} contains bv_oracle", rel);
            if rel.ends_with("Decomp.lean") {
                assert!(
                    src.contains("public import W82CrateLenses"),
                    "{} missing shared lenses import",
                    rel
                );
                assert!(
                    !src.contains("structure NodeHdr where")
                        && !src.contains("structure AccumState where")
                        && !src.contains("def AccumState.sumLens")
                        && !src.contains("def NodeHdr.idLens"),
                    "{} must not duplicate shared struct lenses",
                    rel
                );
                if src.contains("AccumState.sumLens") || src.contains("NodeHdr.idLens") {
                    saw_lens_rewrite_in_decomp = true;
                }
            }
        }
        assert!(
            saw_lens_rewrite_in_decomp,
            "expected at least one *Decomp.lean to apply shared FieldLens rewrites in --emit-high"
        );

        // 3. Standalone `--emit-shared-lenses` and `--emit-skeleton --shared-lenses-import`.
        let standalone_lenses = gen_dir.join("StandaloneLenses.lean");
        let sl_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--emit-shared-lenses",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--dwarf",
            o_path.to_str().unwrap(),
            "--out",
            standalone_lenses.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(sl_cli).expect("--emit-shared-lenses should succeed");
        let sl_src = fs::read_to_string(&standalone_lenses).unwrap();
        assert!(sl_src.contains("structure NodeHdr where"));
        assert!(sl_src.contains("structure AccumState where"));

        let skel_decomp = gen_dir.join("TopProcessPairSkelDecomp.lean");
        let skel_path = gen_dir.join("TopProcessPairProof.lean");
        let skel_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "top_process_pair",
            "--dwarf",
            o_path.to_str().unwrap(),
            "--emit-high",
            "--emit-monadic",
            "--shared-lenses-import",
            "W82CrateLenses",
            "--shared-lenses-namespace",
            "W82CrateTypes",
            "--emit-skeleton",
            "--skeleton-out",
            skel_path.to_str().unwrap(),
            "--out",
            skel_decomp.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(skel_cli).expect("--emit-skeleton --shared-lenses-import should succeed");
        let skel_decomp_src = fs::read_to_string(&skel_decomp).unwrap();
        assert!(
            skel_decomp_src.contains("public import W82CrateLenses"),
            "decomp missing shared lenses import"
        );
        assert!(
            skel_decomp_src.contains("open Arm64") && skel_decomp_src.contains("W82CrateTypes"),
            "decomp should open shared_lenses_namespace `W82CrateTypes`"
        );
        assert!(
            !skel_decomp_src
                .lines()
                .any(|l| l.starts_with("open ") && l.contains("W82CrateLenses")),
            "decomp must not open module import path `W82CrateLenses` when `shared_lenses_namespace` differs"
        );
        let skel_src = fs::read_to_string(&skel_path).unwrap();
        assert!(
            skel_src.contains("import W82CrateLenses"),
            "interproc skeleton missing shared lenses import:\n{}",
            skel_src
        );
        assert!(
            skel_src
                .lines()
                .any(|l| l.starts_with("open ") && l.contains("W82CrateTypes")),
            "interproc skeleton should open `W82CrateTypes`:\n{}",
            skel_src
        );
        assert!(
            !skel_src
                .lines()
                .any(|l| l.starts_with("open ") && l.contains("W82CrateLenses")),
            "interproc skeleton must not open `W82CrateLenses` when `shared_lenses_namespace` differs:\n{}",
            skel_src
        );
        assert!(
            skel_src.contains("mid_apply_node") || skel_src.contains("CalleeEnv"),
            "interproc skeleton missing callee adapter scaffolding:\n{}",
            skel_src
        );
        // Verify `top_process_pair_callees` matches `top_process_pairMachCFG.symSigs` order verbatim,
        // even when explicit `--call-sig` order is non-alphabetical (`mid_rebalance`, `mid_apply_node`, `leaf_accum_merge`).
        let ordered_decomp = gen_dir.join("TopProcessPairOrderedDecomp.lean");
        let ordered_skel = gen_dir.join("TopProcessPairOrderedProof.lean");
        let ordered_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "top_process_pair",
            "--dwarf",
            o_path.to_str().unwrap(),
            "--call-sig",
            "mid_rebalance:3:1",
            "--call-sig",
            "mid_apply_node:2:1",
            "--call-sig",
            "leaf_accum_merge:2:1",
            "--emit-high",
            "--emit-monadic",
            "--shared-lenses-import",
            "W82CrateLenses",
            "--shared-lenses-namespace",
            "W82CrateTypes",
            "--emit-skeleton",
            "--skeleton-out",
            ordered_skel.to_str().unwrap(),
            "--out",
            ordered_decomp.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(ordered_cli).expect("--emit-skeleton with explicit non-alphabetical --call-sig should succeed");
        let ord_skel_src = fs::read_to_string(&ordered_skel).unwrap();
        let pos_rebal = ord_skel_src
            .find("calleeSpec_mid_rebalance spec_mid_rebalance,")
            .expect("SymId 0 mid_rebalance missing");
        let pos_apply = ord_skel_src
            .find("calleeSpec_mid_apply_node spec_mid_apply_node,")
            .expect("SymId 1 mid_apply_node missing");
        let pos_merge = ord_skel_src
            .find("calleeSpec_leaf_accum_merge spec_leaf_accum_merge")
            .expect("SymId 2 leaf_accum_merge missing");
        assert!(
            pos_rebal < pos_apply && pos_apply < pos_merge,
            "top_process_pair_callees must preserve exact mach.sym_sigs SymId order (not alphabetical):\n{}",
            ord_skel_src
        );

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn w9_1_cli_synth_invariants_and_skeleton_injection() {
        use std::process::{Command, Stdio};

        let scratch = std::env::temp_dir().join(format!(
            "arm64_decompile_w91_synth_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&scratch);
        let gen_dir = scratch.join("Generated");
        fs::create_dir_all(&gen_dir).unwrap();

        let c_path = scratch.join("w91_loops.c");
        let o_path = scratch.join("w91_loops.o");
        fs::write(
            &c_path,
            r#"#include <stdint.h>

void scale_inplace(uint64_t *dst, uint64_t n, uint64_t k) {
    for (uint64_t i = 0; i < n; ++i) {
        dst[i] = dst[i] * k;
    }
}

struct Counter {
    uint64_t sum;
    uint64_t tag;
};

void accum_counter(struct Counter *ctr, const uint64_t *arr, uint64_t n) {
    for (uint64_t i = 0; i < n; ++i) {
        ctr->sum += arr[i];
    }
}
"#,
        )
        .unwrap();

        let compiled = test_compile_aarch64_c(
            &c_path,
            &o_path,
            &[
                "-O2",
                "-g",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-unroll-loops",
                "-ffunction-sections",
                "-fdata-sections",
            ],
        );
        if !compiled {
            let _ = fs::remove_dir_all(&scratch);
            return;
        }

        let has_z3 = Command::new("z3")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success());

        let elf_bytes = fs::read(&o_path).unwrap();
        let obj = rust_obj2lean::trusted_extractor::parse_c_object("w91_loops.o", elf_bytes)
            .expect("parse_c_object");
        let bundle = rust_obj2lean::untrusted_atoms::extract::extract_atoms_from_objects(
            &[obj],
            &rust_obj2lean::untrusted_atoms::extract::ExtractOptions::default(),
        )
        .expect("extract_atoms_from_objects");

        let atoms_path = gen_dir.join("W91LoopsAtoms.lean");
        let emit_opts = rust_obj2lean::untrusted_atoms::emit::EmitAtomsOptions {
            namespace: Some("W91LoopsAtoms".to_string()),
            ..Default::default()
        };
        let emitted = rust_obj2lean::untrusted_atoms::emit::emit_atoms_module(&emit_opts, &bundle);
        fs::write(&atoms_path, &emitted.lean_src).unwrap();

        for (fn_sym, stem) in [
            ("scale_inplace", "ScaleInplace"),
            ("accum_counter", "AccumCounter"),
        ] {
            let decomp_path = gen_dir.join(format!("{}Decomp.lean", stem));
            let skel_path = gen_dir.join(format!("{}Proof.lean", stem));
            let json_path = scratch.join(format!("{}_synth.json", fn_sym));

            let cli = Cli::try_parse_from([
                "arm64-decompile",
                "--atoms",
                atoms_path.to_str().unwrap(),
                "--atom",
                fn_sym,
                "--dwarf",
                o_path.to_str().unwrap(),
                "--emit-high",
                "--emit-lenses",
                "--emit-skeleton",
                "--skeleton-out",
                skel_path.to_str().unwrap(),
                "--out",
                decomp_path.to_str().unwrap(),
                "--synth-invariants",
                "--synth-json",
                json_path.to_str().unwrap(),
                "--quiet",
            ])
            .unwrap();
            run(cli).unwrap_or_else(|e| {
                panic!("--synth-invariants + --emit-skeleton failed for {}: {}", fn_sym, e)
            });

            let json_text = fs::read_to_string(&json_path).unwrap();
            let report: serde_json::Value = serde_json::from_str(&json_text).unwrap();
            assert_eq!(report["fn_name"].as_str(), Some(fn_sym));
            let loops = report["loops"].as_array().unwrap();
            assert_eq!(loops.len(), 1, "{} expected 1 natural loop", fn_sym);
            let lp = &loops[0];
            assert!(
                lp["iterations_observed"].as_u64().unwrap() >= 20,
                "{} expected >= 20 observed iterations",
                fn_sym
            );
            let invs = lp["invariants"].as_array().unwrap();
            assert!(
                !invs.is_empty(),
                "{} expected synthesized invariants in JSON:\n{}",
                fn_sym,
                json_text
            );

            let skel_src = fs::read_to_string(&skel_path).unwrap();
            assert!(
                skel_src.contains(&format!("private def {}LoopInv_blk", fn_sym)),
                "{} skeleton missing {}LoopInv_blk*:\n{}",
                fn_sym,
                fn_sym,
                skel_src
            );
            assert!(
                skel_src.contains(&format!("private def {}LoopMeas_blk", fn_sym)),
                "{} skeleton missing {}LoopMeas_blk*:\n{}",
                fn_sym,
                fn_sym,
                skel_src
            );
            let inv_def_line = skel_src
                .lines()
                .find(|l| l.starts_with(&format!("private def {}LoopInv_blk", fn_sym)))
                .unwrap();
            assert!(
                inv_def_line.contains("_0 : "),
                "{} LoopInv signature must bind `_0` initial-state variables, got: {}",
                fn_sym,
                inv_def_line
            );
            assert!(
                skel_src.contains("List RWRegion) → Prop :="),
                "{} stateful loop template must include `List RWRegion` in state tuple:\n{}",
                fn_sym,
                skel_src
            );
            assert!(
                !skel_src.contains("readFieldRW rw "),
                "{} skeleton must use `readFieldRW <Lens> ro rw <base>` argument order",
                fn_sym
            );
            for forbidden in ["bv_decide", "bv_oracle", "import Z3", "Z3."] {
                assert!(
                    !skel_src.contains(forbidden),
                    "{} skeleton must never contain `{}`:\n{}",
                    fn_sym,
                    forbidden,
                    skel_src
                );
            }

            if has_z3 {
                let has_z3_inv = invs
                    .iter()
                    .any(|inv| inv["provenance"].as_str() == Some("Z3Inductive"));
                assert!(
                    has_z3_inv,
                    "{} JSON missing Z3Inductive invariants:\n{}",
                    fn_sym,
                    json_text
                );
                let meas = &lp["measure"];
                assert_eq!(
                    meas["z3_verified"].as_bool(),
                    Some(true),
                    "{} measure must be Z3-verified: {}",
                    fn_sym,
                    meas
                );
                assert_eq!(
                    meas["lean_expr"].as_str(),
                    Some("n.toNat"),
                    "{} expected termination measure `n.toNat`, got: {}",
                    fn_sym,
                    meas
                );
                assert!(
                    skel_src.contains("[Houdini-inductive]"),
                    "{} skeleton missing `[Houdini-inductive]` tag:\n{}",
                    fn_sym,
                    skel_src
                );
            }
        }

        // Verify standalone `--synth-invariants --no-z3 --synth-json` (trace-only mode).
        let noz3_json_path = scratch.join("scale_inplace_noz3.json");
        let noz3_cli = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "scale_inplace",
            "--dwarf",
            o_path.to_str().unwrap(),
            "--synth-invariants",
            "--no-z3",
            "--synth-json",
            noz3_json_path.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(noz3_cli).expect("standalone --synth-invariants --no-z3 should succeed");
        let noz3_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&noz3_json_path).unwrap()).unwrap();
        let noz3_loop = &noz3_json["loops"][0];
        assert_eq!(noz3_loop["houdini_rounds"].as_u64(), Some(0));
        assert!(
            noz3_loop["invariants"]
                .as_array()
                .unwrap()
                .iter()
                .all(|inv| inv["provenance"].as_str() == Some("TraceOnly")),
            "--no-z3 should emit only TraceOnly invariants"
        );

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn cli_bv_oracle_skeleton_and_default_has_zero_bv_oracle() {
        let scratch = std::env::temp_dir().join(format!(
            "arm64_decompile_bv_oracle_cli_{}",
            std::process::id()
        ));
        let gen_dir = scratch.join("MyPkg/Generated");
        let prf_dir = scratch.join("MyPkg/Proofs");
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&prf_dir).unwrap();

        let add_bytes = fmt_inline_bytes(&[0x8b01_0000u32, 0xd65f_03c0]);
        let atoms_src = format!(
            r#"namespace MyPkg

@[expose] def add_twoAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := add_twoAtomId,
    debugName := ".text.add_two",
    bytes := [{add_bytes}],
    relocs := []
  }}
"#
        );
        let atoms_path = gen_dir.join("WidgetAtoms.lean");
        fs::write(&atoms_path, atoms_src).unwrap();

        let decomp_default = prf_dir.join("AddTwoDefaultDecomp.lean");
        let skel_default = prf_dir.join("AddTwoDefaultProof.lean");
        let cli_default = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--emit-skeleton",
            "--skeleton-out",
            skel_default.to_str().unwrap(),
            "--out",
            decomp_default.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        assert!(!cli_default.bv_oracle);
        run(cli_default).expect("default --emit-skeleton should succeed");
        let default_src = fs::read_to_string(&skel_default).unwrap();
        assert!(!default_src.contains("bv_oracle"));
        assert!(!default_src.contains("ProofLib.BV.SmtOracle"));
        assert!(!default_src.contains("bv-discharge"));

        let decomp_oracle = prf_dir.join("AddTwoOracleDecomp.lean");
        let skel_oracle = prf_dir.join("AddTwoOracleProof.lean");
        let cli_oracle = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--emit-skeleton",
            "--bv-oracle",
            "--skeleton-out",
            skel_oracle.to_str().unwrap(),
            "--out",
            decomp_oracle.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        assert!(cli_oracle.bv_oracle);
        run(cli_oracle).expect("--emit-skeleton --bv-oracle should succeed");
        let oracle_src = fs::read_to_string(&skel_oracle).unwrap();
        assert!(oracle_src.contains("\nimport ProofLib.BV.SmtOracle\n"));
        assert!(!oracle_src.contains("public import ProofLib.BV.SmtOracle"));
        assert!(oracle_src.contains(
            ".agents/skills/lean-ide/lean-ide check <Proof.lean>` (target: `add_two_spec_lemma`)"
        ));
        assert!(oracle_src.contains(
            ".agents/skills/lean-ide/bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply"
        ));
        assert!(oracle_src.contains(
            "  -- replace via: bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply\n  bv_oracle\n"
        ));

        // `--bv-oracle` without `--emit-skeleton`/`--skeleton-out` must fail fast.
        let cli_no_skel = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--bv-oracle",
            "--out",
            decomp_oracle.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        let err = run(cli_no_skel).unwrap_err();
        assert!(format!("{err:#}").contains("--bv-oracle requires --emit-skeleton or --skeleton-out"));

        // `--bv-oracle` in `--mode leaf` must fail fast.
        let cli_leaf = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "leaf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "add_two",
            "--bv-oracle",
            "--out",
            decomp_oracle.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        let err_leaf = run(cli_leaf).unwrap_err();
        assert!(format!("{err_leaf:#}").contains("--mode fn"));

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn cli_oracle_flag_wires_sret_and_plan_disjoint_gating() {
        let scratch = std::env::temp_dir().join(format!(
            "arm64_decompile_cli_oracle_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&scratch).unwrap();

        // Two synthetic atoms:
        // 1. `write_sret`: `str x0, [x8]; ret`
        // 2. `copy_at`: `add x9, x1, x2; ldr x10, [x9]; add x11, x0, x2; str x10, [x11]; ret`
        let sret_bytes = fmt_inline_bytes(&[0xf900_0100u32, 0xd65f_03c0]);
        let copy_bytes = fmt_inline_bytes(&[
            0x8b02_0029u32,
            0xf940_012a,
            0x8b02_000b,
            0xf900_016a,
            0xd65f_03c0,
        ]);
        let atoms_src = format!(
            r#"namespace OracleCliTest
@[expose] def write_sretAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := write_sretAtomId,
    debugName := ".text.write_sret",
    bytes := [{sret_bytes}],
    relocs := []
  }}
@[expose] def copy_atAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := copy_atAtomId,
    debugName := ".text.copy_at",
    bytes := [{copy_bytes}],
    relocs := []
  }}
end OracleCliTest
"#
        );
        let atoms_path = scratch.join("OracleTestAtoms.lean");
        let ll_path = scratch.join("unit.ll");
        let out_lean = scratch.join("WriteSretDecomp.lean");
        let plan_json = scratch.join("plan.json");
        let plan_md = scratch.join("plan.md");

        fs::write(&atoms_path, atoms_src).unwrap();
        fs::write(
            &ll_path,
            r#"
define void @write_sret(ptr sret(%Big) %out, i64 %val) {
entry:
  ret void
}
define void @copy_at(ptr noalias %dst, ptr readonly %src, i64 %off) {
entry:
  ret void
}
"#,
        )
        .unwrap();

        // 1. Single-atom `--mode fn --oracle <unit.ll>` lifts `write_sret` with `x8` first!
        let cli_fn = Cli::try_parse_from([
            "arm64-decompile",
            "--mode",
            "fn",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "write_sret",
            "--no-dwarf",
            "--oracle",
            ll_path.to_str().unwrap(),
            "--out",
            out_lean.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        assert_eq!(cli_fn.oracle_paths, vec![ll_path.clone()]);
        run(cli_fn).unwrap();
        let emitted = fs::read_to_string(&out_lean).unwrap();
        assert!(
            emitted.contains("(.gpr 8#5, .i64), (.gpr 0#5, .i64)"),
            "expected x8 sret ordered first in emitted hints:\n{emitted}"
        );

        // 2. `--plan --oracle <unit.ll>` gates `copy_at` `disjoint_rw_pairs` to `[[0, 1]]` only!
        let cli_plan = Cli::try_parse_from([
            "arm64-decompile",
            "--plan",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--no-dwarf",
            "--oracle",
            ll_path.to_str().unwrap(),
            "--plan-json",
            plan_json.to_str().unwrap(),
            "--out",
            plan_md.to_str().unwrap(),
            "--quiet",
        ])
        .unwrap();
        run(cli_plan).unwrap();
        let json_txt = fs::read_to_string(&plan_json).unwrap();
        let parsed_json: serde_json::Value = serde_json::from_str(&json_txt).unwrap();
        let pairs = parsed_json["nodes"]["copy_at"]["disjoint_rw_pairs"]
            .as_array()
            .unwrap();
        assert_eq!(pairs.len(), 1);
        assert_eq!(pairs[0], serde_json::json!([0, 1]));

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn sret_order_alignment_and_sret_callee_lift_emit_and_infer() {
        use crate::atoms::{ParsedCodeAtom, ParsedReloc, RelocKind, TargetRef};

        // 1. `compute_fn_hints` normalizes `[0, 8]` into `[x8, x0]` to match `abiEntryLocsSret`.
        let sret_callee_words = [
            0xf900_0100u32, // str x0, [x8]
            0xd65f_03c0,    // ret
        ];
        let sret_callee_bs = words_to_bytes(&sret_callee_words);
        let mach_callee = fn_lift::build_fn_mach_cfg(
            &sret_callee_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let lay_callee = fn_lift::infer_frame_layout(&mach_callee, 0, &[]).unwrap();
        let hints_callee =
            fn_lift::compute_fn_hints(&mach_callee, lay_callee, &[0, 8], &[]).unwrap();
        assert_eq!(
            hints_callee.block_ins[0].ssa_locs,
            vec![
                (fn_lift::Loc::Gpr(8), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(0), cfg::IrTy::I64),
            ]
        );

        // 2. `parse_call_sigs` parses optional `:sret` suffix.
        let parsed = parse_call_sigs(&["sret_callee:1:0:sret".to_string()]).unwrap();
        assert_eq!(parsed.len(), 1);
        assert!(parsed[0].uses_sret);
        assert_eq!(parsed[0].arg_count, 1);
        assert_eq!(parsed[0].ret_count, 0);

        // 3. Caller invoking `bl sret_callee` with `x8 = sp + 16`, `x0 = x0` lifts `Call26Sret`,
        //    emits `.call26Sret` + `sretSyms := [0]`, and passes `[x8, x0]` in `Op::Call`.
        //    +0x00: stp x29, x30, [sp, #-32]!
        //    +0x04: mov x29, sp
        //    +0x08: add x8, sp, #16
        //    +0x0c: bl sret_callee
        //    +0x10: ldr x0, [sp, #16]
        //    +0x14: ldp x29, x30, [sp], #32
        //    +0x18: ret
        let caller_words = [
            0xa9be_7bfdu32, // stp x29, x30, [sp, #-32]!
            0x9100_03fd,    // mov x29, sp
            0x9100_43e8,    // add x8, sp, #16
            0x9400_0000,    // bl sret_callee
            0xf940_0be0,    // ldr x0, [sp, #16]
            0xa8c2_7bfd,    // ldp x29, x30, [sp], #32
            0xd65f_03c0,    // ret
        ];
        let caller_bs = words_to_bytes(&caller_words);
        let caller_relocs = vec![ParsedReloc {
            offset: 0x0c,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "sret_callee".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let mach_caller = fn_lift::build_fn_mach_cfg(
            &caller_bs,
            &caller_relocs,
            &parsed,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert_eq!(mach_caller.sret_syms, vec![0]);
        let lay_caller = fn_lift::infer_frame_layout(&mach_caller, 0, &[]).unwrap();
        let hints_caller =
            fn_lift::compute_fn_hints(&mach_caller, lay_caller, &[0], &[0]).unwrap();
        let ir_caller = fn_lift::lift_fn(&mach_caller, &hints_caller).unwrap();
        let call_op = ir_caller.blocks[0]
            .ops
            .iter()
            .find_map(|op| match op {
                lift::Op::Call {
                    sym,
                    args,
                    ret_count,
                    ..
                } => Some((*sym, args.clone(), *ret_count)),
                _ => None,
            })
            .expect("expected Op::Call");
        assert_eq!(call_op.0, 0);
        assert_eq!(call_op.1.len(), 2, "sret call must pass [x8, x0]");
        assert_eq!(call_op.2, 0);
        // `x8` (allocaAddr 0 0) is emitted just before `Op::Call` (de Bruijn 0), while `x0` is param 0 (de Bruijn 1).
        assert_eq!(call_op.1, vec![0, 1]);

        let emit_cfg = emit::EmitConfig {
            namespace: "TestPkg.Proofs",
            atom_import: "TestPkg.Generated.Atoms",
            atom_expr: "callerAtom",
            fn_name: "caller",
            debug_name: ".text.caller",
            extra_imports: &[],
            extra_opens: &[],
        };
        let lean_caller = emit::emit_fn_lean_module(
            &emit_cfg,
            &caller_bs,
            &mach_caller,
            &hints_caller,
            &ir_caller,
            false,
        )
        .unwrap();
        assert!(
            lean_caller.contains(".call26Sret 0 (.sym \"sret_callee\" false) 1 0"),
            "missing .call26Sret:\n{}",
            lean_caller
        );
        assert!(
            lean_caller.contains("sretSyms := [0],"),
            "missing sretSyms:\n{}",
            lean_caller
        );

        // 4. Tail-call `Jump26Sret` (`b sret_tail` forwarding `x8` and `x0`).
        let tail_words = [0x1400_0000u32]; // b sret_tail
        let tail_bs = words_to_bytes(&tail_words);
        let tail_sigs = parse_call_sigs(&["sret_tail:1:0:sret".to_string()]).unwrap();
        let tail_relocs = vec![ParsedReloc {
            offset: 0x00,
            kind: RelocKind::Jump26,
            target: Some(TargetRef::Sym {
                name: "sret_tail".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let mach_tail = fn_lift::build_fn_mach_cfg(
            &tail_bs,
            &tail_relocs,
            &tail_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert_eq!(mach_tail.sret_syms, vec![0]);
        let lay_tail = fn_lift::infer_frame_layout(&mach_tail, 0, &[]).unwrap();
        let hints_tail = fn_lift::compute_fn_hints(&mach_tail, lay_tail, &[8, 0], &[]).unwrap();
        let ir_tail = fn_lift::lift_fn(&mach_tail, &hints_tail).unwrap();
        assert_eq!(
            ir_tail.blocks[0].term,
            lift::Term::TailCall {
                sym_id: 0,
                args: vec![1, 0], // env = [x0 (db 0), x8 (db 1)] -> [x8, x0]
            }
        );
        let lean_tail = emit::emit_fn_lean_module(
            &emit_cfg,
            &tail_bs,
            &mach_tail,
            &hints_tail,
            &ir_tail,
            false,
        )
        .unwrap();
        assert!(
            lean_tail.contains(".jump26Sret 0 (.sym \"sret_tail\" false) 1"),
            "missing .jump26Sret:\n{}",
            lean_tail
        );
        assert!(lean_tail.contains("sretSyms := [0],"));

        // 5. Auto-inference (`infer_fn_abi`) calling a sibling `sret` atom infers `uses_sret = true`.
        let callee_atom = ParsedCodeAtom {
            ident: "sret_callee".to_string(),
            debug_name: ".text.sret_callee".to_string(),
            namespace: None,
            bytes: atoms::AtomBytesSource::Inline(sret_callee_bs),
            relocs: vec![],
            has_relocs: false,
        };
        let caller_atom = ParsedCodeAtom {
            ident: "caller".to_string(),
            debug_name: ".text.caller".to_string(),
            namespace: None,
            bytes: atoms::AtomBytesSource::Inline(caller_bs.clone()),
            relocs: caller_relocs,
            has_relocs: true,
        };
        let abi = infer::infer_fn_abi(
            &caller_atom,
            &caller_bs,
            &[caller_atom.clone(), callee_atom],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs.len(), 1);
        assert!(abi.call_sigs[0].uses_sret);
        assert_eq!(abi.call_sigs[0].arg_count, 1);
        assert_eq!(abi.call_sigs[0].ret_count, 0);
    }

    #[test]
    fn mach_cfg_auto_splits_self_ref_eor_diamonds_and_movk_chains() {
        // 1. 8 self-referencing `eor x0, x0, x0, lsr #1` + `ret` (9 insns <= 64) auto-splits.
        let mut eor_words = vec![0xca40_0400u32; 8]; // eor x0, x0, x0, lsr #1
        eor_words.push(0xd65f_03c0); // ret
        let eor_bs = words_to_bytes(&eor_words);
        let eor_cfg = fn_lift::build_fn_mach_cfg_with_max_block(
            &eor_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(
            eor_cfg.blocks.len() >= 3,
            "expected >= 3 blocks after auto-splitting 8 self-ref EOR diamonds, got {}",
            eor_cfg.blocks.len()
        );
        // Verify it lifts cleanly after synthetic splits.
        let lay = fn_lift::infer_frame_layout(&eor_cfg, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&eor_cfg, lay, &[0], &[0]).unwrap();
        let _ = fn_lift::lift_fn(&eor_cfg, &hints).unwrap();

        // 2. 36 `movk x0, #1, lsl #16` + `ret` (37 insns <= 64) auto-splits via weighted IR cap.
        let mut movk_words = vec![0xf2a0_0020u32; 36]; // movk x0, #1, lsl #16
        movk_words.push(0xd65f_03c0); // ret
        let movk_bs = words_to_bytes(&movk_words);
        let movk_cfg = fn_lift::build_fn_mach_cfg_with_max_block(
            &movk_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(
            movk_cfg.blocks.len() >= 2,
            "expected >= 2 blocks after auto-splitting 36 MOVKs, got {}",
            movk_cfg.blocks.len()
        );
        let lay_m = fn_lift::infer_frame_layout(&movk_cfg, 0, &[]).unwrap();
        let hints_m = fn_lift::compute_fn_hints(&movk_cfg, lay_m, &[0], &[0]).unwrap();
        let _ = fn_lift::lift_fn(&movk_cfg, &hints_m).unwrap();
    }

    #[test]
    fn x29_cross_alloca_addressing_resolves_target_alloca() {
        // Frame has 2 allocas: Alloca 0 at [0, 16) and Alloca 1 at [16, 32), frameSize = 48.
        let lay = fn_lift::FrameLayout {
            frame_size: 48,
            max_callee_stack: 0,
            regions: vec![
                fn_lift::FrameRegion::Alloca {
                    id: 0,
                    off: 0,
                    sz: 16,
                },
                fn_lift::FrameRegion::Alloca {
                    id: 1,
                    off: 16,
                    sz: 16,
                },
                fn_lift::FrameRegion::Slot {
                    id: 0,
                    off: 32,
                    width: 8,
                },
                fn_lift::FrameRegion::Slot {
                    id: 1,
                    off: 40,
                    width: 8,
                },
            ],
            stack_args_bytes: 0,
        };

        // Case 1: `x29` sits at `rel = 16` (upper boundary of Alloca 0 AND start of Alloca 1).
        // Strict-first `find_alloca_ptr` resolves `rel = 16` to Alloca 1 (offset 0), so
        // `ldr x0, [x29, #8]` stays inside Alloca 1 (`Add64(AllocaAddr(1, 0), 8)`), NOT Alloca 0.
        let boundary_words = [
            0xd100_c3ffu32, // sub sp, sp, #48
            0xa902_7bfd,    // stp x29, x30, [sp, #32]
            0x9100_43fd,    // add x29, sp, #16
            0xf940_07a0,    // ldr x0, [x29, #8]
            0xa942_7bfd,    // ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // add sp, sp, #48
            0xd65f_03c0,    // ret
        ];
        let mach1 = fn_lift::build_fn_mach_cfg(
            &words_to_bytes(&boundary_words),
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let hints1 = fn_lift::compute_fn_hints(&mach1, lay.clone(), &[], &[0]).unwrap();
        let ir1 = fn_lift::lift_fn(&mach1, &hints1).unwrap();
        assert!(
            ir1.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::AllocaAddr(1, 0), _))),
            "expected AllocaAddr(1, 0) in lifted ops, got: {:?}",
            ir1.blocks[0].ops
        );
        assert!(
            !ir1.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::AllocaAddr(0, _), _))),
            "must not resolve [x29, #8] through Alloca 0, got: {:?}",
            ir1.blocks[0].ops
        );

        // Case 2: true cross-alloca addressing (`x29` at `rel = 0` in Alloca 0, `ldr x0, [x29, #24]`
        // targeting `rel = 24` in Alloca 1) directly emits `AllocaAddr(1, 8)`.
        let cross_words = [
            0xd100_c3ffu32, // sub sp, sp, #48
            0xa902_7bfd,    // stp x29, x30, [sp, #32]
            0x9100_03fd,    // add x29, sp, #0
            0xf940_0fa0,    // ldr x0, [x29, #24]
            0xa942_7bfd,    // ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // add sp, sp, #48
            0xd65f_03c0,    // ret
        ];
        let mach2 = fn_lift::build_fn_mach_cfg(
            &words_to_bytes(&cross_words),
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let hints2 = fn_lift::compute_fn_hints(&mach2, lay, &[], &[0]).unwrap();
        let ir2 = fn_lift::lift_fn(&mach2, &hints2).unwrap();
        assert!(
            ir2.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::AllocaAddr(1, 8), _))),
            "expected direct AllocaAddr(1, 8) for cross-alloca load, got: {:?}",
            ir2.blocks[0].ops
        );
        assert!(
            !ir2.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::AllocaAddr(0, _), _))),
            "must not resolve cross-alloca [x29, #24] through Alloca 0, got: {:?}",
            ir2.blocks[0].ops
        );
    }

    #[test]
    fn noreturn_entry_block_call_no_ret_and_symbol_table() {
        assert!(fn_lift::is_noreturn_symbol("_ZSt20__throw_length_errorPKc"));
        assert!(fn_lift::is_noreturn_symbol("rust_begin_unwind"));
        assert!(fn_lift::is_noreturn_symbol("_ZN4core9panicking9panic_fmtE"));
        assert!(fn_lift::is_noreturn_symbol("_ZSt9terminatev"));
        assert!(fn_lift::is_noreturn_symbol("OUTLINED_FUNCTION_0"));

        // Single-block function terminating in a noreturn `bl` followed by a dead trap word.
        let words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9100_03fd,    // 0x04: mov x29, sp
            0x9400_0000,    // 0x08: bl #0 (.call26 -> __throw_length_error)
            0xd420_0020,    // 0x0c: brk #1 (dead fallthrough after noreturn call)
        ];
        let bs = words_to_bytes(&words);
        let relocs = vec![atoms::ParsedReloc {
            offset: 8,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "__throw_length_error".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let call_sigs = vec![fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Sym {
                name: "__throw_length_error".to_string(),
                weak: false,
            },
            arg_count: 1,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let mach = fn_lift::build_fn_mach_cfg(
            &bs,
            &relocs,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert_eq!(mach.blocks.len(), 1);
        assert!(!mach.blocks[0].is_unreachable);
        assert!(matches!(
            mach.blocks[0].term,
            Some(fn_lift::FnMachInst {
                reloc: fn_lift::RelocExpect::Call26 { sym_id: 0, arg_count: 1, ret_count: 0, .. },
                ..
            })
        ));
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(
            ir.blocks[0].term,
            lift::Term::CallNoRet {
                sym: 0,
                args: vec![0],
            }
        );

        let emit_cfg = emit::EmitConfig {
            namespace: "TestNs",
            fn_name: "throwStub",
            atom_import: "TestAtoms",
            atom_expr: "throwStubAtom",
            debug_name: "throw_stub",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains(".callNoRet 0 [0]"),
            "expected .callNoRet terminator in emitted Lean:\n{}",
            emitted
        );
        let mon = monadic_emit::emit_monadic_section(
            "throwStub",
            &ir,
            &dwarf_hints::DwarfHints::default(),
        )
        .unwrap();
        assert!(
            mon.code.contains("MProg.callNoRet 0 [.i64 p0]"),
            "expected MProg.callNoRet in monadic section:\n{}",
            mon.code
        );
    }

    #[test]
    fn callee_saved_simd_d8_d15_save_restore_and_mask() {
        // Save d8/d9, conditionally write d8 in block 1, join at block 2 (dSaved = 0xfe),
        // restore d8/d9, and return.
        let words = [
            0x6dbf_27e8u32, // 0x00: stp d8, d9, [sp, #-16]!
            0xb400_0062,    // 0x04: cbz x2, +12 (-> 0x10)
            0xfd40_0008,    // 0x08: ldr d8, [x0]
            0xfd00_0028,    // 0x0c: str d8, [x1]
            0x6cc1_27e8,    // 0x10: ldp d8, d9, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(layout.frame_size, 16);
        assert_eq!(layout.num_slots(), 2);

        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1, 2], &[]).unwrap();
        assert_eq!(hints.block_ins[0].d_saved, 0xff);
        assert_eq!(hints.block_ins[1].d_saved, 0xff);
        assert_eq!(hints.block_ins[2].d_saved, 0xfe);

        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 3);

        let emit_cfg = emit::EmitConfig {
            namespace: "TestNs",
            fn_name: "simdCallee",
            atom_import: "TestAtoms",
            atom_expr: "simdCalleeAtom",
            debug_name: "simd_callee",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains("(.slot 0, .savedD .d8), (.slot 1, .savedD .d9)"),
            "expected .savedD .d8/.d9 in symLocs:\n{}",
            emitted
        );
        assert!(
            emitted.contains(", dSaved := 0xfe#8"),
            "expected non-default dSaved := 0xfe#8 on join block:\n{}",
            emitted
        );
        assert!(
            !emitted.contains("dSaved := 0xff#8"),
            "default dSaved := 0xff#8 must be omitted:\n{}",
            emitted
        );

        // Negative test: modifying d8 without restoring before `ret` must fail lifting.
        let bad_words = [
            0xfd40_0008u32, // 0x00: ldr d8, [x0]
            0xd65f_03c0,    // 0x04: ret
        ];
        let bad_bs = words_to_bytes(&bad_words);
        let bad_mach =
            fn_lift::build_fn_mach_cfg(&bad_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        let bad_layout = fn_lift::infer_frame_layout(&bad_mach, 0, &[]).unwrap();
        let bad_hints = fn_lift::compute_fn_hints(&bad_mach, bad_layout, &[0], &[]).unwrap();
        let err = fn_lift::lift_fn(&bad_mach, &bad_hints).unwrap_err();
        assert!(
            err.to_string().contains("d8..d15 not restored"),
            "unexpected error: {}",
            err
        );
    }

    #[test]
    fn self_recursive_bl_zero_offset_and_sret() {
        // Non-sret self-recursive function: `bl #-12` at +0x0c targets offset 0 with no reloc.
        let words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xb400_0080,    // 0x04: cbz x0, +16 (-> 0x14)
            0xd100_0400,    // 0x08: sub x0, x0, #1
            0x97ff_fffd,    // 0x0c: bl #-12 (-> 0x00)
            0x9100_0400,    // 0x10: add x0, x0, #1
            0xa8c1_7bfd,    // 0x14: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x18: ret
        ];
        let bs = words_to_bytes(&words);
        let self_sig = fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Atom {
                id_expr: "recCountAtomId".to_string(),
                sec_off: 0,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        };
        let mach = fn_lift::build_fn_mach_cfg_with_self(
            &bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
            &std::collections::BTreeSet::new(),
            &atoms::RodataStore::default(),
            Some(&self_sig),
        )
        .unwrap();
        assert_eq!(mach.sym_sigs.len(), 1);
        assert!(mach.sret_syms.is_empty());
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert!(
            ir.blocks[1]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Call { sym: 0, ret_count: 1, .. })),
            "expected Op::Call in recursive branch: {:?}",
            ir.blocks[1].ops
        );
        let emit_cfg = emit::EmitConfig {
            namespace: "TestNs",
            fn_name: "recCount",
            atom_import: "TestAtoms",
            atom_expr: "recCountAtom",
            debug_name: "rec_count",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains(".selfCall 0 1 1"),
            "expected .selfCall 0 1 1 in emitted Lean:\n{}",
            emitted
        );
        assert!(
            !emitted.contains(".selfCall 0 1 1 true"),
            "non-sret .selfCall must omit trailing true:\n{}",
            emitted
        );

        // sret self-recursive function: emits `.selfCall 0 1 0 true` and `sretSyms := [0]`.
        let sret_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xb400_0060,    // 0x04: cbz x0, +12 (-> 0x10)
            0xd100_0400,    // 0x08: sub x0, x0, #1
            0x97ff_fffd,    // 0x0c: bl #-12 (-> 0x00)
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let sret_bs = words_to_bytes(&sret_words);
        let sret_self = fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Atom {
                id_expr: "recSretAtomId".to_string(),
                sec_off: 0,
            },
            arg_count: 1,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: true,
            sret_override: None,
        };
        let sret_mach = fn_lift::build_fn_mach_cfg_with_self(
            &sret_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
            &std::collections::BTreeSet::new(),
            &atoms::RodataStore::default(),
            Some(&sret_self),
        )
        .unwrap();
        assert_eq!(sret_mach.sret_syms, vec![0]);
        let sret_lay = fn_lift::infer_frame_layout(&sret_mach, 0, &[]).unwrap();
        let sret_hints = fn_lift::compute_fn_hints(&sret_mach, sret_lay, &[8, 0], &[]).unwrap();
        let sret_ir = fn_lift::lift_fn(&sret_mach, &sret_hints).unwrap();
        let sret_emitted = emit::emit_fn_lean_module(
            &emit_cfg,
            &sret_bs,
            &sret_mach,
            &sret_hints,
            &sret_ir,
            false,
        )
        .unwrap();
        assert!(
            sret_emitted.contains(".selfCall 0 1 0 true"),
            "expected .selfCall 0 1 0 true:\n{}",
            sret_emitted
        );
        assert!(
            sret_emitted.contains("sretSyms := [0],"),
            "expected sretSyms := [0]:\n{}",
            sret_emitted
        );
    }

    #[test]
    fn q128_reg_offset_lsl4_load_and_store() {
        let words = [
            0x3ce1_7800u32, // 0x00: ldr q0, [x0, x1, lsl #4]
            0x3ca1_5800,    // 0x04: str q0, [x0, w1, uxtw #4]
            0xd65f_03c0,    // 0x08: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let shl4_count = ir.blocks[0]
            .ops
            .iter()
            .filter(|op| matches!(op, lift::Op::Pure(lift::PureOp::Shl64Imm(4), _)))
            .count();
        assert_eq!(shl4_count, 2, "expected two Shl64Imm(4) ops: {:?}", ir.blocks[0].ops);
        assert!(
            ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::LoadQ { .. }))
        );
        assert!(
            ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::StoreQ { .. }))
        );
    }

    #[test]
    fn generic_neon_alu_decode_lift_emit_and_fp_rejection() {
        let words = [
            0x4ea1_1c02u32, // 0x00: orr v2.16b, v0.16b, v1.16b
            0x6e60_8842,    // 0x04: cmge v2.8h, v2.8h, #0
            0x4e61_b442,    // 0x08: sqdmulh v2.8h, v2.8h, v1.8h
            0x4e61_9440,    // 0x0c: mla v0.8h, v2.8h, v1.8h (RMW)
            0x6e62_1c20,    // 0x10: bsl v0.16b, v1.16b, v2.16b (RMW)
            0x6f1c_1420,    // 0x14: usra v0.8h, v1.8h, #4 (RMW)
            0x4e02_2003,    // 0x18: tbl v3.16b, {v0.16b, v1.16b}, v2.16b
            0x4e02_3863,    // 0x1c: zip1 v3.16b, v3.16b, v2.16b
            0x6e02_2863,    // 0x20: ext v3.16b, v3.16b, v2.16b, #5
            0x0e61_c064,    // 0x24: smull v4.4s, v3.4h, v1.4h
            0x0e21_e084,    // 0x28: pmull v4.8h, v4.8b, v1.8b
            0x5ef1_b885,    // 0x2c: addp d5, v4.2d
            0x5e18_0485,    // 0x30: dup d5, v4.d[1]
            0x5f43_54a5,    // 0x34: shl d5, d5, #3
            0x9eae_00a0,    // 0x38: fmov x0, v5.d[1]
            0x9eaf_0005,    // 0x3c: fmov v5.d[1], x0 (RMW)
            0x1e27_0006,    // 0x40: fmov s6, w0
            0x4e18_1c05,    // 0x44: ins v5.d[1], x0 (RMW)
            0x4f00_3425,    // 0x48: orr v5.4s, #1, lsl #8 (SimdModImmRmw)
            0x4e31_b8a6,    // 0x4c: addv b6, v5.16b
            0x6e26_1ca5,    // 0x50: eor v5.16b, v5.16b, v6.16b
            0x4e18_3ca0,    // 0x54: umov x0, v5.d[1]
            0xd65f_03c0,    // 0x58: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "NeonAluTest",
            fn_name: "neonAlu",
            atom_import: "TestAtoms",
            atom_expr: "neonAluAtom",
            debug_name: "neon_alu",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        for needle in [
            ".simdThreeSame true false 2#2 3#5",
            ".simdTwoRegMisc true true 1#2 8#5",
            ".simdThreeSame true false 1#2 22#5",
            ".simdThreeSame true false 1#2 18#5",
            ".simdThreeSame true true 1#2 3#5",
            ".simdImmShift true true 3#4 4#3 2#5",
            ".simdTbl true 1#2 false",
            ".simdPermute true 0#2 3#3",
            ".simdExt true 5#4",
            ".simdThreeDiff false false 1#2 12#4",
            ".simdPmull false false",
            ".simdAddpScalar",
            ".simdDupScalar 24#5",
            ".simdShlScalar 3#6",
            ".fmov64FromHiD",
            ".fmovHiDFrom64",
            ".fmovSFrom32",
            ".simdInsDup true false 24#5 3#4",
            ".simdModImmRmw true false 0#3 6#5 1#5",
            ".simdAcrossLanes true false 0#2 27#5",
            ".simdInsDup true false 24#5 7#4",
        ] {
            assert!(
                emitted.contains(needle),
                "expected `{}` in emitted Lean:\n{}",
                needle,
                emitted
            );
        }
        // Verify pure and high emitters also handle all new PureOps cleanly.
        let pure_out = pure_emit::emit_pure_section("neonAlu", &ir).unwrap();
        assert!(pure_out.code.contains("evalSimdThreeSameVal"));
        assert!(pure_out.code.contains("evalSimdTblVal"));
        assert!(pure_out.code.contains("Arm64.evalSimdThreeDiff"));
        assert!(high_emit::can_emit_monadic_high(&ir));

        // Vector-FP encodings must be rejected cleanly so Lean FnCert never sees them.
        for bad_word in [
            0x4e21_d400u32, // fadd v0.4s, v0.4s, v1.4s
            0x6e30_f800,    // fmaxv s0, v0.4s
            0x4f3c_e400,    // scvtf v0.4s, v0.4s, #4
        ] {
            let bad_bs = words_to_bytes(&[bad_word, 0xd65f_03c0]);
            let bad_mach =
                fn_lift::build_fn_mach_cfg(&bad_bs, &[], &[], &fn_lift::IndirectSigs::default())
                    .unwrap();
            let bad_lay = fn_lift::infer_frame_layout(&bad_mach, 0, &[]).unwrap();
            assert!(
                fn_lift::compute_fn_hints(&bad_mach, bad_lay, &[0], &[]).is_err(),
                "expected vector-FP word {:#010x} to be rejected",
                bad_word
            );
        }
    }

    #[test]
    fn neon_memory_ld1_ld1r_ld4r_ld2_ld4_st1_st4_decode_lift_and_emit() {
        let words = [
            0x4d40_c000u32, // 0x00: ld1r {v0.16b}, [x0]
            0x0ddf_0c00,    // 0x04: ld1 {v0.b}[3], [x0], #1 (RMW on v0, post-index x0)
            0x0d9f_0c20,    // 0x08: st1 {v0.b}[3], [x1], #1 (St1SinglePost, post-index x1)
            0x4cdf_a000,    // 0x0c: ld1 {v0.16b, v1.16b}, [x0], #32
            0x4c00_a020,    // 0x10: st1 {v0.16b, v1.16b}, [x1]
            0x4cdf_8402,    // 0x14: ld2 {v2.8h, v3.8h}, [x0], #32
            0x4cc2_0004,    // 0x18: ld4 {v4.16b..v7.16b}, [x0], x2
            0x4c9f_0024,    // 0x1c: st4 {v4.16b..v7.16b}, [x1], #64
            0x4d60_e800,    // 0x20: ld4r {v0.4s..v3.4s}, [x0]
            0x4dff_ec04,    // 0x24: ld4r {v4.2d..v7.2d}, [x0], #32
            0xd65f_03c0,    // 0x28: ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1, 2], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "NeonMemTest",
            fn_name: "neonMem",
            atom_import: "TestAtoms",
            atom_expr: "neonMemAtom",
            debug_name: "neon_mem",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        for needle in [
            ".simdLd1r true 0#2 (.gpr 0#5) false 0#5 0#5",
            ".simdLdSt1Single true false true 31#5 0#3 false 3#2 (.gpr 0#5) 0#5",
            ".st1SinglePost false 31#5 0#3 false 3#2 (.gpr 1#5) 0#5",
            ".simdLdSt1Multi true true 0#2 2 (.gpr 0#5) true 31#5 0#5",
            ".simdLdSt1Multi false true 0#2 2 (.gpr 1#5) false 0#5 0#5",
            ".simdLdStMulti true true 1#2 2 (.gpr 0#5) true 31#5 2#5",
            ".simdLdStMulti true true 0#2 4 (.gpr 0#5) true 2#5 4#5",
            ".simdLdStMulti false true 0#2 4 (.gpr 1#5) true 31#5 4#5",
            ".simdLd4r true 2#2 (.gpr 0#5) false 0#5 0#5",
            ".simdLd4r true 3#2 (.gpr 0#5) true 31#5 4#5",
            ".simdReplicate true .B8",
            ".simdSetLane 1 3",
            ".simdGetLane 1 3",
            ".loadVecN true 2",
            ".storeVecN true",
            ".simdDeinterleave true 1#2 2 0",
            ".simdInterleave true 0#2 4 0",
            ".simdLd4rLane true 2#2 0",
            ".simdLd4rLane true 3#2 3",
        ] {
            assert!(
                emitted.contains(needle),
                "expected `{}` in emitted Lean:\n{}",
                needle,
                emitted
            );
        }
        let mon_out = monadic_emit::emit_monadic_section(
            "neonMem",
            &ir,
            &dwarf_hints::DwarfHints::default(),
        )
        .unwrap();
        assert!(mon_out.code.contains("MProg.loadN"));
        assert!(mon_out.code.contains("encodeVecN true"));
        assert!(mon_out.code.contains("evalMonadicOps_loadVecN_step"));
        assert!(mon_out.code.contains("evalMonadicOps_storeVecN_step"));
        assert!(mon_out.code.contains("have _hstep"));
        assert!(
            mon_out
                .code
                .contains("refine (fun (h : ∀ _x : Val, (evalMonadicOps _ _ _ (_x :: _)).bind _ = _) => h _) (fun _ => ?_)")
        );
        assert!(high_emit::can_emit_monadic_high(&ir));
    }

    #[test]
    fn neon_single_struct_ld2_st2_ld4_st4_lift_and_emit() {
        let words = [
            0x4d40_c000u32, // ld1r {v0.16b}, [x0]
            0x4d40_c001,    // ld1r {v1.16b}, [x0]
            0x4d40_c002,    // ld1r {v2.16b}, [x0]
            0x4d40_c003,    // ld1r {v3.16b}, [x0]
            0x0dbf_a020,    // st4 {v0.s, v1.s, v2.s, v3.s}[0], [x1], #16
            0x0d20_0020,    // st2 {v0.b, v1.b}[0], [x1]
            0x4dff_a000,    // ld4 {v0.s, v1.s, v2.s, v3.s}[2], [x0], #16
            0x4d60_8400,    // ld2 {v0.d, v1.d}[1], [x0]
            0x4dbf_a420,    // st4 {v0.d, v1.d, v2.d, v3.d}[1], [x1], #32
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1], &[]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let emit_cfg = emit::EmitConfig {
            namespace: "NeonSingleStructTest",
            fn_name: "neonSingleStruct",
            atom_import: "TestAtoms",
            atom_expr: "neonSingleStructAtom",
            debug_name: "neon_single_struct",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        for needle in [
            ".simdLdStSingle false false true 4 31#5 2#2 false 0#2 (.gpr 1#5) 0#5",
            ".simdLdStSingle false false false 2 0#5 0#2 false 0#2 (.gpr 1#5) 0#5",
            ".simdLdStSingle true true true 4 31#5 2#2 false 0#2 (.gpr 0#5) 0#5",
            ".simdLdStSingle true true false 2 0#5 2#2 false 1#2 (.gpr 0#5) 0#5",
            ".simdLdStSingle false true true 4 31#5 2#2 false 1#2 (.gpr 1#5) 0#5",
            ".simdPackSingle .W32 0",
            ".simdPackSingle .B8 0",
            ".simdPackSingle .X64 1",
            ".simdSetLaneFromChunk .W32 2 0",
            ".simdSetLaneFromChunk .W32 2 3",
            ".simdSetLaneFromChunk .X64 1 1",
        ] {
            assert!(
                emitted.contains(needle),
                "expected `{}` in emitted Lean:\n{}",
                needle,
                emitted
            );
        }
        let mon_out = monadic_emit::emit_monadic_section(
            "neonSingleStruct",
            &ir,
            &dwarf_hints::DwarfHints::default(),
        )
        .unwrap();
        assert!(mon_out.code.contains("VDec.IR.evalSimdPackSingleBits"));
        assert!(mon_out.code.contains("VDec.IR.evalSimdSetLaneFromChunkVal"));
    }

    #[test]
    fn simd_tbl_and_permute_qualified_for_atomsep_parity() {
        // Ensure `evalSimdTblVal` and `evalSimdPermuteVal` are always `VDec.IR.`-qualified
        // in pure, monadic, and high views so they never collide with `AtomSep.evalSimd*Val`.
        let words = [
            0x4e01_0c00u32, // dup v0.16b, w0
            0x4e01_0c21,    // dup v1.16b, w1
            0x4e01_3802,    // zip1 v2.16b, v0.16b, v1.16b
            0x4e02_2003,    // tbl v3.16b, {v0.16b, v1.16b}, v2.16b
            0x4e08_3c60,    // umov x0, v3.d[0]
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let pure_out = pure_emit::emit_pure_section("simdQual", &ir).unwrap();
        let empty_hints = dwarf_hints::DwarfHints::default();
        let high_opts = high_emit::HighEmitOptions {
            hints: &empty_hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let high_out = high_emit::emit_high_section("simdQual", &ir, &high_opts).unwrap();
        let mon_out =
            monadic_emit::emit_monadic_section("simdQual", &ir, &empty_hints).unwrap();
        for (label, code) in [
            ("pure", pure_out.code.as_str()),
            ("high", high_out.as_str()),
            ("monadic", mon_out.code.as_str()),
        ] {
            assert!(
                code.contains("VDec.IR.evalSimdPermuteVal"),
                "{} missing VDec.IR.evalSimdPermuteVal",
                label
            );
            assert!(
                code.contains("VDec.IR.evalSimdTblVal"),
                "{} missing VDec.IR.evalSimdTblVal",
                label
            );
            assert!(
                !code.contains(" evalSimdPermuteVal ") && !code.contains(":= evalSimdPermuteVal "),
                "{} contains unqualified evalSimdPermuteVal",
                label
            );
            assert!(
                !code.contains(" evalSimdTblVal ") && !code.contains(":= evalSimdTblVal "),
                "{} contains unqualified evalSimdTblVal",
                label
            );
        }
        assert!(mon_out.code.contains("have _hstep"));
    }

    #[test]
    fn static_frame_relaxations_large_frame_saved_callee_undef_vreg_slot_and_post_sp() {
        // 1. Large frame (> 64 KiB, up to 1 MiB) accepted; > 1 MiB rejected.
        let large_words = [
            0xd140_83ffu32, // sub sp, sp, #32, lsl #12 (131072)
            0xf900_03e0,    // str x0, [sp]
            0xf940_03e0,    // ldr x0, [sp]
            0x9140_83ff,    // add sp, sp, #32, lsl #12 (131072)
            0xd65f_03c0,    // ret
        ];
        let bs = words_to_bytes(&large_words);
        let mach =
            fn_lift::build_fn_mach_cfg(&bs, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(layout.frame_size, 131_072);
        let hints = fn_lift::compute_fn_hints(&mach, layout, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.blocks.len(), 1);

        let huge_words = [
            0xd144_07ffu32, // sub sp, sp, #257, lsl #12 (1_052_672 > 1 MiB)
            0x9144_07ff,    // add sp, sp, #257, lsl #12
            0xd65f_03c0,    // ret
        ];
        let huge_bs = words_to_bytes(&huge_words);
        let huge_mach =
            fn_lift::build_fn_mach_cfg(&huge_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        let err = fn_lift::infer_frame_layout(&huge_mach, 0, &[]).unwrap_err();
        assert!(err.to_string().contains("1048576"), "unexpected error: {}", err);

        // 2. SavedCallee 64-bit & 32-bit materialization emits Undef64 + Trunc64to32.
        let callee_words = [
            0xaa13_03e0u32, // mov x0, x19
            0x0b00_0280,    // add w0, w20, w0
            0xd65f_03c0,    // ret
        ];
        let callee_bs = words_to_bytes(&callee_words);
        let callee_mach =
            fn_lift::build_fn_mach_cfg(&callee_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        let callee_lay = fn_lift::infer_frame_layout(&callee_mach, 0, &[]).unwrap();
        let callee_hints = fn_lift::compute_fn_hints(&callee_mach, callee_lay, &[], &[0]).unwrap();
        let callee_ir = fn_lift::lift_fn(&callee_mach, &callee_hints).unwrap();
        let undef_count = callee_ir.blocks[0]
            .ops
            .iter()
            .filter(|op| matches!(op, lift::Op::Undef64))
            .count();
        assert_eq!(undef_count, 2);

        // 3. Conditionally-undefined live-in Vreg (v16, non-arg) across CFG join emits
        //    Undef64 + Undef64 + FmovDFrom64 + FmovHiDFrom64.
        let vreg_words = [
            0xb400_0040u32, // cbz x0, +8
            0x9e67_0030,    // fmov d16, x1
            0x9e66_0200,    // fmov x0, d16
            0xd65f_03c0,    // ret
        ];
        let vreg_bs = words_to_bytes(&vreg_words);
        let vreg_mach =
            fn_lift::build_fn_mach_cfg(&vreg_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        let vreg_lay = fn_lift::infer_frame_layout(&vreg_mach, 0, &[]).unwrap();
        let vreg_hints = fn_lift::compute_fn_hints(&vreg_mach, vreg_lay, &[0, 1], &[0]).unwrap();
        let vreg_ir = fn_lift::lift_fn(&vreg_mach, &vreg_hints).unwrap();
        assert!(vreg_ir.blocks[0]
            .ops
            .iter()
            .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::FmovHiDFrom64, _))));

        // 4. Conditionally-undefined private Slot promoted to surgical Alloca by compute_fn_hints.
        let slot_words = [
            0xd100_43ffu32, // sub sp, sp, #16
            0xb400_0040,    // cbz x0, +8 (skip str x1, [sp])
            0xf900_03e1,    // str x1, [sp]
            0xb400_0060,    // cbz x0, +12 (skip ldr x0, [sp])
            0xf940_03e0,    // ldr x0, [sp]
            0x1400_0002,    // b +8
            0xaa1f_03e0,    // mov x0, xzr
            0x9100_43ff,    // add sp, sp, #16
            0xd65f_03c0,    // ret
        ];
        let slot_bs = words_to_bytes(&slot_words);
        let slot_mach =
            fn_lift::build_fn_mach_cfg(&slot_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        let slot_lay = fn_lift::infer_frame_layout(&slot_mach, 0, &[]).unwrap();
        assert_eq!(slot_lay.alloca_sizes(), Vec::<usize>::new());
        let slot_hints = fn_lift::compute_fn_hints(&slot_mach, slot_lay, &[0, 1], &[0]).unwrap();
        assert_eq!(slot_hints.layout.alloca_sizes(), vec![8]);
        let slot_ir = fn_lift::lift_fn(&slot_mach, &slot_hints).unwrap();
        assert_eq!(slot_ir.allocas, vec![8]);

        // 5. PostIndex SP 64-bit store (`str xzr, [sp], #-32`) works for both private slot & alloca.
        let post_sp_words = [
            0xd100_83ffu32, // sub sp, sp, #32
            0xf81e_07ff,    // str xzr, [sp], #-32
            0xf940_13e0,    // ldr x0, [sp, #32]
            0x9101_03ff,    // add sp, sp, #64
            0xd65f_03c0,    // ret
        ];
        let post_sp_bs = words_to_bytes(&post_sp_words);
        let post_sp_mach = fn_lift::build_fn_mach_cfg(
            &post_sp_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let post_sp_priv_lay = fn_lift::infer_frame_layout(&post_sp_mach, 0, &[]).unwrap();
        assert_eq!(post_sp_priv_lay.frame_size, 64);
        let post_sp_priv_hints =
            fn_lift::compute_fn_hints(&post_sp_mach, post_sp_priv_lay, &[], &[0]).unwrap();
        let post_sp_priv_ir = fn_lift::lift_fn(&post_sp_mach, &post_sp_priv_hints).unwrap();
        assert!(post_sp_priv_ir.allocas.is_empty());

        let post_sp_alloca_lay =
            fn_lift::infer_frame_layout(&post_sp_mach, 0, &[(0, 64)]).unwrap();
        let post_sp_alloca_hints =
            fn_lift::compute_fn_hints(&post_sp_mach, post_sp_alloca_lay, &[], &[0]).unwrap();
        let post_sp_alloca_ir = fn_lift::lift_fn(&post_sp_mach, &post_sp_alloca_hints).unwrap();
        assert_eq!(post_sp_alloca_ir.allocas, vec![64]);
        assert!(post_sp_alloca_ir.blocks[0]
            .ops
            .iter()
            .any(|op| matches!(op, lift::Op::Store { width: decode::MemWidth::X64, .. })));
    }

    #[test]
    fn stack_probe_loop_fuse_lift_and_emit() {
        // 1. `cmp` before `str` (`str_before_cmp = false`): 3-page loop hitting pads + private slot.
        let cmp_first_words = [
            0xd140_0fe9u32, // 0x00: sub x9, sp, #3, lsl #12
            0xd140_07ff,    // 0x04: sub sp, sp, #1, lsl #12
            0xeb29_63ff,    // 0x08: cmp sp, x9
            0xf900_03ff,    // 0x0c: str xzr, [sp]
            0x54ff_ffa1,    // 0x10: b.ne #-12
            0xf900_03e0,    // 0x14: str x0, [sp]
            0xf940_03e0,    // 0x18: ldr x0, [sp]
            0x9140_0fff,    // 0x1c: add sp, sp, #3, lsl #12
            0xd65f_03c0,    // 0x20: ret
        ];
        let cmp_first_bs = words_to_bytes(&cmp_first_words);
        let mach = fn_lift::build_fn_mach_cfg(
            &cmp_first_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert_eq!(mach.blocks.len(), 1, "stack probe loop must stay fused in one block");
        assert_eq!(mach.blocks[0].total_byte_len(), cmp_first_bs.len());
        assert_eq!(
            mach.blocks[0].insts[1].reloc,
            fn_lift::RelocExpect::StackProbeLoop {
                lim_reg: 9,
                step_pages: 1,
                str_before_cmp: false,
            }
        );
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        assert_eq!(lay.frame_size, 12288);
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert!(ir.allocas.is_empty());
        assert!(
            !ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Store { .. })),
            "pad and private-slot probes must emit zero Op::Store ops: {:?}",
            ir.blocks[0].ops
        );
        let emit_cfg = emit::EmitConfig {
            namespace: "TestNs",
            fn_name: "probeLoop",
            atom_import: "TestAtoms",
            atom_expr: "probeLoopAtom",
            debug_name: "probe_loop",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &cmp_first_bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains(".stackProbeLoop 9#5 1#12 false"),
            "expected `.stackProbeLoop 9#5 1#12 false` in emitted Lean:\n{}",
            emitted
        );

        // 2. `str` before `cmp` (`str_before_cmp = true`) probing an escaped alloca emits 3 zero stores.
        let str_first_words = [
            0xd140_0fe9u32, // 0x00: sub x9, sp, #3, lsl #12
            0xd140_07ff,    // 0x04: sub sp, sp, #1, lsl #12
            0xf900_03ff,    // 0x08: str xzr, [sp]
            0xeb29_63ff,    // 0x0c: cmp sp, x9
            0x54ff_ffa1,    // 0x10: b.ne #-12
            0xf900_03e0,    // 0x14: str x0, [sp]
            0xf940_03e0,    // 0x18: ldr x0, [sp]
            0x9140_0fff,    // 0x1c: add sp, sp, #3, lsl #12
            0xd65f_03c0,    // 0x20: ret
        ];
        let str_first_bs = words_to_bytes(&str_first_words);
        let mach2 = fn_lift::build_fn_mach_cfg(
            &str_first_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert_eq!(mach2.blocks.len(), 1);
        assert_eq!(
            mach2.blocks[0].insts[1].reloc,
            fn_lift::RelocExpect::StackProbeLoop {
                lim_reg: 9,
                step_pages: 1,
                str_before_cmp: true,
            }
        );
        let lay2 = fn_lift::infer_frame_layout(&mach2, 0, &[(0, 12288)]).unwrap();
        let hints2 = fn_lift::compute_fn_hints(&mach2, lay2, &[0], &[0]).unwrap();
        let ir2 = fn_lift::lift_fn(&mach2, &hints2).unwrap();
        assert_eq!(ir2.allocas, vec![12288]);
        let store_count = ir2.blocks[0]
            .ops
            .iter()
            .filter(|op| matches!(op, lift::Op::Store { width: decode::MemWidth::X64, .. }))
            .count();
        assert_eq!(store_count, 4, "expected 3 probe stores + 1 body store");
        let emitted2 =
            emit::emit_fn_lean_module(&emit_cfg, &str_first_bs, &mach2, &hints2, &ir2, false)
                .unwrap();
        assert!(
            emitted2.contains(".stackProbeLoop 9#5 1#12 true"),
            "expected `.stackProbeLoop 9#5 1#12 true` in emitted Lean:\n{}",
            emitted2
        );

        // 3. Probe landing on a private 8-byte slot forgets its prior value (`setLoc (.slot s) none`).
        let clobber_words = [
            0xd140_07ffu32, // 0x00: sub sp, sp, #1, lsl #12
            0xf900_03e0,    // 0x04: str x0, [sp]
            0x9140_07ff,    // 0x08: add sp, sp, #1, lsl #12
            0xd140_07e9,    // 0x0c: sub x9, sp, #1, lsl #12
            0xd140_07ff,    // 0x10: sub sp, sp, #1, lsl #12
            0xeb29_63ff,    // 0x14: cmp sp, x9
            0xf900_03ff,    // 0x18: str xzr, [sp]
            0x54ff_ffa1,    // 0x1c: b.ne #-12
            0xf940_03e0,    // 0x20: ldr x0, [sp] (must see uninit slot)
            0x9140_07ff,    // 0x24: add sp, sp, #1, lsl #12
            0xd65f_03c0,    // 0x28: ret
        ];
        let clobber_bs = words_to_bytes(&clobber_words);
        let clobber_mach = fn_lift::build_fn_mach_cfg(
            &clobber_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let clobber_lay = fn_lift::infer_frame_layout(&clobber_mach, 0, &[]).unwrap();
        let clobber_hints =
            fn_lift::compute_fn_hints(&clobber_mach, clobber_lay, &[0], &[0]).unwrap();
        assert!(
            fn_lift::lift_fn(&clobber_mach, &clobber_hints).is_err(),
            "reading a private slot clobbered by a stack probe must fail lifting"
        );

        // 4. Branch landing inside +4/+8/+12 disables stack-probe fusion.
        let mid_branch_words = [
            0xb400_0060u32, // 0x00: cbz x0, +12 (-> 0x0c, mid-loop)
            0xd140_07e9,    // 0x04: sub x9, sp, #1, lsl #12
            0xd140_07ff,    // 0x08: sub sp, sp, #1, lsl #12
            0xeb29_63ff,    // 0x0c: cmp sp, x9
            0xf900_03ff,    // 0x10: str xzr, [sp]
            0x54ff_ffa1,    // 0x14: b.ne #-12
            0xd65f_03c0,    // 0x18: ret
        ];
        let mid_branch_bs = words_to_bytes(&mid_branch_words);
        let mid_mach = fn_lift::build_fn_mach_cfg(
            &mid_branch_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        assert!(
            !mid_mach.blocks.iter().any(|b| b
                .insts
                .iter()
                .any(|mi| matches!(mi.reloc, fn_lift::RelocExpect::StackProbeLoop { .. }))),
            "branch into mid-loop must prevent StackProbeLoop fusion"
        );
    }

    #[test]
    fn preserve_d_mask_across_call26_and_self_call_emission() {
        // 1. Call26: d8 is live across helper1 (mask = 0x1), d9 is dead (not set),
        //    and both are dead across helper2 (mask = 0, omitted in Lean output).
        let words = [
            0xd100_83ffu32, // 0x00: sub sp, sp, #32
            0xa901_7bfd,    // 0x04: stp x29, x30, [sp, #16]
            0x6d00_27e8,    // 0x08: stp d8, d9, [sp]
            0xfd40_0008,    // 0x0c: ldr d8, [x0]
            0xfd40_0409,    // 0x10: ldr d9, [x0, #8]
            0x9400_0000,    // 0x14: bl helper1
            0x9e66_0100,    // 0x18: fmov x0, d8
            0x9400_0000,    // 0x1c: bl helper2
            0x6d40_27e8,    // 0x20: ldp d8, d9, [sp]
            0xa941_7bfd,    // 0x24: ldp x29, x30, [sp, #16]
            0x9100_83ff,    // 0x28: add sp, sp, #32
            0xd65f_03c0,    // 0x2c: ret
        ];
        let bs = words_to_bytes(&words);
        let relocs = vec![
            atoms::ParsedReloc {
                offset: 0x14,
                kind: atoms::RelocKind::Call26,
                target: Some(atoms::TargetRef::Sym {
                    name: "helper1".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x1c,
                kind: atoms::RelocKind::Call26,
                target: Some(atoms::TargetRef::Sym {
                    name: "helper2".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
        ];
        let call_sigs = vec![
            fn_lift::CallSig {
                sym_id: 0,
                target: atoms::TargetRef::Sym {
                    name: "helper1".to_string(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 0,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
            fn_lift::CallSig {
                sym_id: 1,
                target: atoms::TargetRef::Sym {
                    name: "helper2".to_string(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
        ];
        let mut mach = fn_lift::build_fn_mach_cfg(
            &bs,
            &relocs,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints_with_masks(&mut mach, layout, &[0], &[0]).unwrap();
        assert!(matches!(
            mach.blocks[0].insts[5].reloc,
            fn_lift::RelocExpect::Call26 {
                sym_id: 0,
                preserve_d_mask: 0x1,
                ..
            }
        ));
        assert!(matches!(
            mach.blocks[0].insts[7].reloc,
            fn_lift::RelocExpect::Call26 {
                sym_id: 1,
                preserve_d_mask: 0x0,
                ..
            }
        ));
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let hi_ins_count = ir.blocks[0]
            .ops
            .iter()
            .filter(|op| matches!(op, lift::Op::Pure(lift::PureOp::FmovHiDFrom64, _)))
            .count();
        assert_eq!(
            hi_ins_count, 1,
            "expected exactly one preserved d8 reconstruction op: {:?}",
            ir.blocks[0].ops
        );
        let emit_cfg = emit::EmitConfig {
            namespace: "TestNs",
            fn_name: "preserveDCall",
            atom_import: "TestAtoms",
            atom_expr: "preserveDCallAtom",
            debug_name: "preserve_d_call",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted =
            emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains(".call26 0 (.sym \"helper1\" false) 1 0 0x1#8"),
            "expected non-zero preserveDMask in emitted Lean:\n{}",
            emitted
        );
        assert!(
            emitted.contains(".call26 1 (.sym \"helper2\" false) 1 1")
                && !emitted.contains("0x0#8"),
            "zero preserveDMask must be omitted in emitted Lean:\n{}",
            emitted
        );

        // 2. Non-sret SelfCall with non-zero preserveDMask must emit BOTH `false` and `0x1#8`.
        let self_words = [
            0xd100_83ffu32, // 0x00: sub sp, sp, #32
            0xa901_7bfd,    // 0x04: stp x29, x30, [sp, #16]
            0xfd00_03e8,    // 0x08: str d8, [sp]
            0xb400_00c0,    // 0x0c: cbz x0, +24 (-> 0x24)
            0x9e67_0008,    // 0x10: fmov d8, x0
            0xd100_0400,    // 0x14: sub x0, x0, #1
            0x97ff_fffa,    // 0x18: bl #-24 (-> 0x00)
            0x9e66_0101,    // 0x1c: fmov x1, d8
            0x8b01_0000,    // 0x20: add x0, x0, x1
            0xfd40_03e8,    // 0x24: ldr d8, [sp]
            0xa941_7bfd,    // 0x28: ldp x29, x30, [sp, #16]
            0x9100_83ff,    // 0x2c: add sp, sp, #32
            0xd65f_03c0,    // 0x30: ret
        ];
        let self_bs = words_to_bytes(&self_words);
        let self_sig = fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Atom {
                id_expr: "recD8AtomId".to_string(),
                sec_off: 0,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        };
        let mut self_mach = fn_lift::build_fn_mach_cfg_with_self(
            &self_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
            &std::collections::BTreeSet::new(),
            &atoms::RodataStore::default(),
            Some(&self_sig),
        )
        .unwrap();
        let self_lay = fn_lift::infer_frame_layout(&self_mach, 0, &[]).unwrap();
        let self_hints =
            fn_lift::compute_fn_hints_with_masks(&mut self_mach, self_lay, &[0], &[0]).unwrap();
        let self_ir = fn_lift::lift_fn(&self_mach, &self_hints).unwrap();
        let self_emitted =
            emit::emit_fn_lean_module(&emit_cfg, &self_bs, &self_mach, &self_hints, &self_ir, false)
                .unwrap();
        assert!(
            self_emitted.contains(".selfCall 0 1 1 false 0x1#8"),
            "expected `.selfCall 0 1 1 false 0x1#8` in emitted Lean:\n{}",
            self_emitted
        );
    }

    #[test]
    fn materialize_code_target_code_anchor_and_sym_page_to_undef64() {
        // 1. SymPage materialized to Undef64 on a branch merge edge.
        let sym_words = [
            0xb400_0060u32, // 0x00: cbz x0, +12 (-> 0x0c)
            0x9000_0001,    // 0x04: adrp x1, sym
            0x1400_0002,    // 0x08: b +8 (-> 0x10)
            0xd280_00a1,    // 0x0c: mov x1, #5
            0xaa01_03e0,    // 0x10: mov x0, x1
            0xd65f_03c0,    // 0x14: ret
        ];
        let sym_bs = words_to_bytes(&sym_words);
        let sym_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::AdrpHi21,
            target: Some(atoms::TargetRef::Sym {
                name: "sym_glob".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let mut sym_mach = fn_lift::build_fn_mach_cfg(
            &sym_bs,
            &sym_relocs,
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let sym_lay = fn_lift::infer_frame_layout(&sym_mach, 0, &[]).unwrap();
        let sym_hints =
            fn_lift::compute_fn_hints_with_masks(&mut sym_mach, sym_lay, &[0], &[0]).unwrap();
        let sym_ir = fn_lift::lift_fn(&sym_mach, &sym_hints).unwrap();
        assert!(
            sym_ir
                .blocks
                .iter()
                .flat_map(|b| &b.ops)
                .any(|op| matches!(op, lift::Op::Undef64)),
            "expected Op::Undef64 when materializing SymPage across join: {:?}",
            sym_ir.blocks
        );

        // 2. CodeTarget (adrAnchor + add x9, x9, x0, lsl #2) materialized as 64-bit Undef64.
        let ct_words = [
            0x1000_0009u32, // 0x00: adr x9, #0 (annotated as AdrAnchor)
            0x8b00_0929,    // 0x04: add x9, x9, x0, lsl #2 -> CodeTarget
            0x9100_0520,    // 0x08: add x0, x9, #1 -> materialize64(CodeTarget)
            0xd65f_03c0,    // 0x0c: ret
        ];
        let ct_bs = words_to_bytes(&ct_words);
        let mut ct_mach =
            fn_lift::build_fn_mach_cfg(&ct_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        ct_mach.blocks[0].insts[0].reloc = fn_lift::RelocExpect::AdrAnchor { anchor_off: 0 };
        let ct_lay = fn_lift::infer_frame_layout(&ct_mach, 0, &[]).unwrap();
        let ct_hints =
            fn_lift::compute_fn_hints_with_masks(&mut ct_mach, ct_lay, &[0], &[0]).unwrap();
        let ct_ir = fn_lift::lift_fn(&ct_mach, &ct_hints).unwrap();
        assert!(
            ct_ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Undef64)),
            "expected Op::Undef64 when materializing CodeTarget: {:?}",
            ct_ir.blocks[0].ops
        );

        // 3. CodeAnchor materialized as 32-bit (Undef64 + Trunc64to32).
        let ca_words = [
            0x1000_0009u32, // 0x00: adr x9, #0 (annotated as AdrAnchor)
            0x1100_0520,    // 0x04: add w0, w9, #1 -> materialize32(CodeAnchor)
            0xd65f_03c0,    // 0x08: ret
        ];
        let ca_bs = words_to_bytes(&ca_words);
        let mut ca_mach =
            fn_lift::build_fn_mach_cfg(&ca_bs, &[], &[], &fn_lift::IndirectSigs::default())
                .unwrap();
        ca_mach.blocks[0].insts[0].reloc = fn_lift::RelocExpect::AdrAnchor { anchor_off: 0 };
        let ca_lay = fn_lift::infer_frame_layout(&ca_mach, 0, &[]).unwrap();
        let ca_hints =
            fn_lift::compute_fn_hints_with_masks(&mut ca_mach, ca_lay, &[], &[0]).unwrap();
        let ca_ir = fn_lift::lift_fn(&ca_mach, &ca_hints).unwrap();
        assert!(
            ca_ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Undef64))
                && ca_ir.blocks[0]
                    .ops
                    .iter()
                    .any(|op| matches!(op, lift::Op::Pure(lift::PureOp::Trunc64to32, _))),
            "expected Undef64 + Trunc64to32 when materializing CodeAnchor as 32-bit: {:?}",
            ca_ir.blocks[0].ops
        );
    }

    #[test]
    fn undef64_fallback_for_sparse_call_args_and_uninit_stores() {
        // 1. Sparse call argument hole: caller takes (x0, x1), sets x3, calls 4-arg callee with x2 undef.
        let call_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xd280_00e3,    // 0x04: mov x3, #7
            0x9400_0000,    // 0x08: bl callee4
            0xa8c1_7bfd,    // 0x0c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x10: ret
        ];
        let call_bs = words_to_bytes(&call_words);
        let call_relocs = vec![atoms::ParsedReloc {
            offset: 0x08,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "callee4".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let call_sigs = vec![fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Sym {
                name: "callee4".to_string(),
                weak: false,
            },
            arg_count: 4,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let mut call_mach = fn_lift::build_fn_mach_cfg(
            &call_bs,
            &call_relocs,
            &call_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let call_lay = fn_lift::infer_frame_layout(&call_mach, 0, &[]).unwrap();
        let call_hints =
            fn_lift::compute_fn_hints_with_masks(&mut call_mach, call_lay, &[0, 1], &[0]).unwrap();
        assert_eq!(
            call_hints.block_ins[0].ssa_locs,
            vec![
                (fn_lift::Loc::Gpr(0), cfg::IrTy::I64),
                (fn_lift::Loc::Gpr(1), cfg::IrTy::I64),
            ],
            "sparse undefined call arg x2 must not pollute entry ssa_locs"
        );
        let call_ir = fn_lift::lift_fn(&call_mach, &call_hints).unwrap();
        assert!(
            call_ir.blocks[0]
                .ops
                .iter()
                .any(|op| matches!(op, lift::Op::Undef64)),
            "expected Op::Undef64 for sparse call arg x2: {:?}",
            call_ir.blocks[0].ops
        );

        // 2. Uninitialized store values after a void call clobbers x0/x1:
        //    private-slot str64, general str64/str32, general stp64/stp32 all materialize Undef64.
        let store_words = [
            0xd100_c3ffu32, // 0x00: sub sp, sp, #48
            0xa902_7bfd,    // 0x04: stp x29, x30, [sp, #32]
            0xf900_0ff3,    // 0x08: str x19, [sp, #24]
            0xaa00_03f3,    // 0x0c: mov x19, x0
            0x9400_0000,    // 0x10: bl void_fn (clobbers x0, x1)
            0xf900_07e0,    // 0x14: str x0, [sp, #8]   (private slot 64-bit)
            0xf900_0260,    // 0x18: str x0, [x19]      (general 64-bit)
            0xb900_0a61,    // 0x1c: str w1, [x19, #8]  (general 32-bit)
            0xa901_0660,    // 0x20: stp x0, x1, [x19, #16]
            0x2904_0660,    // 0x24: stp w0, w1, [x19, #32]
            0xf940_07e0,    // 0x28: ldr x0, [sp, #8]
            0xf940_0ff3,    // 0x2c: ldr x19, [sp, #24]
            0xa942_7bfd,    // 0x30: ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // 0x34: add sp, sp, #48
            0xd65f_03c0,    // 0x38: ret
        ];
        let store_bs = words_to_bytes(&store_words);
        let store_relocs = vec![atoms::ParsedReloc {
            offset: 0x10,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "void_fn".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let store_sigs = vec![fn_lift::CallSig {
            sym_id: 0,
            target: atoms::TargetRef::Sym {
                name: "void_fn".to_string(),
                weak: false,
            },
            arg_count: 0,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let mut store_mach = fn_lift::build_fn_mach_cfg(
            &store_bs,
            &store_relocs,
            &store_sigs,
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let store_lay = fn_lift::infer_frame_layout(&store_mach, 0, &[]).unwrap();
        let store_hints =
            fn_lift::compute_fn_hints_with_masks(&mut store_mach, store_lay, &[0], &[0]).unwrap();
        let store_ir = fn_lift::lift_fn(&store_mach, &store_hints).unwrap();
        let undef_count = store_ir.blocks[0]
            .ops
            .iter()
            .filter(|op| matches!(op, lift::Op::Undef64))
            .count();
        assert_eq!(
            undef_count, 7,
            "expected 7 Undef64 ops (slot str64 + str64 + str32 + stp64x2 + stp32x2): {:?}",
            store_ir.blocks[0].ops
        );

        // 3. Strict negative checks: undefined base address in `str` and undefined `blr` target must still fail.
        let bad_addr_words = [
            0xf900_0120u32, // 0x00: str x0, [x9] (x9 undef!)
            0xd65f_03c0,    // 0x04: ret
        ];
        let bad_addr_bs = words_to_bytes(&bad_addr_words);
        let mut bad_addr_mach = fn_lift::build_fn_mach_cfg(
            &bad_addr_bs,
            &[],
            &[],
            &fn_lift::IndirectSigs::default(),
        )
        .unwrap();
        let bad_addr_lay = fn_lift::infer_frame_layout(&bad_addr_mach, 0, &[]).unwrap();
        let bad_addr_hints =
            fn_lift::compute_fn_hints_with_masks(&mut bad_addr_mach, bad_addr_lay, &[0], &[])
                .unwrap();
        assert!(
            fn_lift::lift_fn(&bad_addr_mach, &bad_addr_hints).is_err(),
            "undefined store address base x9 must still fail lifting"
        );
    }

    #[test]
    fn multi_table_rodata_jump_table_cap() {
        // Two compact halfword jump tables packed back-to-back in a single `.rodata` atom
        // (`addend = 0` and `addend = 4`). Table 0 has no dominating `cmp` (`max_idx = None`)
        // and table 1 contains entry `0x0003` (`+12`), which added to table 0's anchor (`0x18`)
        // would jump to `0x24` right inside table 1's `adrp+add` pair if not capped at `addend = 4`.
        let words = [
            0x9000_0009u32, // 0x00: adrp x9, #0        [reloc: jtBundleAtomId +0]
            0x9100_0129,    // 0x04: add x9, x9, #0     [reloc: jtBundleAtomId +0]
            0x1000_008a,    // 0x08: adr x10, #16       (anchor0 = 0x18)
            0x7860_792b,    // 0x0c: ldrh w11, [x9, x0, lsl #1]
            0x8b0b_094a,    // 0x10: add x10, x10, x11, lsl #2
            0xd61f_0140,    // 0x14: br x10
            0xd280_0140,    // 0x18: mov x0, #10        (jt0 arm 0)
            0xd65f_03c0,    // 0x1c: ret
            0x9000_0009,    // 0x20: adrp x9, #0        (jt0 arm 1) [reloc: jtBundleAtomId +4]
            0x9100_0129,    // 0x24: add x9, x9, #0     [reloc: jtBundleAtomId +4]
            0x1000_008a,    // 0x28: adr x10, #16       (anchor1 = 0x38)
            0x7861_792b,    // 0x2c: ldrh w11, [x9, x1, lsl #1]
            0x8b0b_094a,    // 0x30: add x10, x10, x11, lsl #2
            0xd61f_0140,    // 0x34: br x10
            0xd280_0280,    // 0x38: mov x0, #20        (jt1 arm 0)
            0xd503_201f,    // 0x3c: nop
            0xd65f_03c0,    // 0x40: ret
            0xd280_03c0,    // 0x44: mov x0, #30        (jt1 arm 1 = anchor1 + 12)
            0xd65f_03c0,    // 0x48: ret
        ];
        let bs = words_to_bytes(&words);
        let jt_target = atoms::TargetRef::Atom {
            id_expr: "jtBundleAtomId".to_string(),
            sec_off: 0,
        };
        let relocs = vec![
            atoms::ParsedReloc {
                offset: 0x00,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(jt_target.clone()),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x04,
                kind: atoms::RelocKind::AddLo12,
                target: Some(jt_target.clone()),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x20,
                kind: atoms::RelocKind::AdrpHi21,
                target: Some(jt_target.clone()),
                addend: 4,
            },
            atoms::ParsedReloc {
                offset: 0x24,
                kind: atoms::RelocKind::AddLo12,
                target: Some(jt_target),
                addend: 4,
            },
        ];
        let mut rodata = atoms::RodataStore::default();
        // Table 0 (bytes 0..4): [0, 2] -> targets 0x18, 0x20.
        // Table 1 (bytes 4..8): [0, 3] -> targets 0x38, 0x44.
        rodata.insert_rodata("jtBundle", vec![0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00]);

        let mach = fn_lift::build_fn_mach_cfg_with_rodata(
            &bs,
            &relocs,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
            &std::collections::BTreeSet::new(),
            &rodata,
        )
        .unwrap();
        let jt0 = mach
            .blocks
            .iter()
            .filter_map(|b| match b.term.as_ref().map(|t| &t.reloc) {
                Some(fn_lift::RelocExpect::JumpTable { cases }) if b.term_off() == 0x14 => {
                    Some(cases.clone())
                }
                _ => None,
            })
            .next()
            .expect("expected recovered jump table at 0x14");
        assert_eq!(jt0.len(), 2, "table 0 must stop at addend +4: {:?}", jt0);
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.ret_tys.len(), 1);
    }

    #[test]
    fn abi_infer_validated_return_and_mixed_ret_tailcall() {
        let mk_atom = |ident: &str, words: &[u32], relocs: Vec<atoms::ParsedReloc>| {
            let has_relocs = !relocs.is_empty();
            atoms::ParsedCodeAtom {
                ident: ident.to_string(),
                debug_name: format!(".text.{}", ident),
                namespace: None,
                bytes: atoms::AtomBytesSource::Inline(words_to_bytes(words)),
                relocs,
                has_relocs,
            }
        };

        // 1. Validated-then-returned `x0` (non-call write + side effect + `cbz x0`):
        //    `ldr x0, [x0]; str x1, [x2]; cbz x0, +8; nop; ret` -> ret `[0]`.
        let val_words = [
            0xf940_0000u32, // 0x00: ldr x0, [x0]
            0xf900_0041,    // 0x04: str x1, [x2]
            0xb400_0040,    // 0x08: cbz x0, +8 -> 0x10
            0xd503_201f,    // 0x0c: nop
            0xd65f_03c0,    // 0x10: ret
        ];
        let val_atom = mk_atom("loadChecked", &val_words, vec![]);
        let val_abi = infer::infer_fn_abi(
            &val_atom,
            &words_to_bytes(&val_words),
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert_eq!(val_abi.ret_regs, vec![0]);

        // 1b. Negative check: a void function testing a callee's bool return (`bl pred; tbz w0, #0`)
        //     must NOT be falsely promoted to returning `x0`.
        let pred_call_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // 0x04: bl pred
            0x3600_0040,    // 0x08: tbz w0, #0, +8 -> 0x10
            0xd503_201f,    // 0x0c: nop
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let pred_call_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "is_empty_pred".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let pred_call_atom = mk_atom("voidPredGuard", &pred_call_words, pred_call_relocs);
        let pred_call_abi = infer::infer_fn_abi(
            &pred_call_atom,
            &words_to_bytes(&pred_call_words),
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert_eq!(pred_call_abi.ret_regs, Vec::<u8>::new());

        // 2. Mixed `ret` + tailcall: `cbz x0, ret_zero; b tailCallee; ret_zero: mov x0, #0; ret`
        //    where `tailCallee` returns `x0`.
        let tail_callee_words = [0xd280_0540u32, 0xd65f_03c0]; // mov x0, #42; ret
        let tail_callee = mk_atom("tailCallee", &tail_callee_words, vec![]);
        let mixed_words = [
            0xb400_0040u32, // 0x00: cbz x0, +8 -> 0x08
            0x1400_0000,    // 0x04: b tailCallee [reloc: Jump26]
            0xd280_0000,    // 0x08: mov x0, #0
            0xd65f_03c0,    // 0x0c: ret
        ];
        let mixed_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::Jump26,
            target: Some(atoms::TargetRef::Atom {
                id_expr: "tailCalleeAtomId".to_string(),
                sec_off: 0,
            }),
            addend: 0,
        }];
        let mixed_atom = mk_atom("mixedExit", &mixed_words, mixed_relocs);
        let mixed_abi = infer::infer_fn_abi(
            &mixed_atom,
            &words_to_bytes(&mixed_words),
            &[tail_callee, mixed_atom.clone()],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert_eq!(mixed_abi.ret_regs, vec![0]);

        // 3. Negative check: side-effecting store with untouched entry `x0` still infers void `[]`.
        let void_words = [0xf900_001fu32, 0xd65f_03c0]; // str xzr, [x0]; ret
        let void_atom = mk_atom("zeroSlot", &void_words, vec![]);
        let void_abi = infer::infer_fn_abi(
            &void_atom,
            &words_to_bytes(&void_words),
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert!(void_abi.ret_regs.is_empty());
    }

    #[test]
    fn abi_infer_two_reg_return_forwarding() {
        let mk_atom = |ident: &str, words: &[u32], relocs: Vec<atoms::ParsedReloc>| {
            let has_relocs = !relocs.is_empty();
            atoms::ParsedCodeAtom {
                ident: ident.to_string(),
                debug_name: format!(".text.{}", ident),
                namespace: None,
                bytes: atoms::AtomBytesSource::Inline(words_to_bytes(words)),
                relocs,
                has_relocs,
            }
        };

        // Fast path writes `(x0, x1)` and returns; slow path forwards `(x0, x1)` from `extPairSlow`.
        let fwd_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xb400_00a0,    // 0x04: cbz x0, +20 -> 0x18 (slow)
            0xd280_00e1,    // 0x08: mov x1, #7
            0xd280_0000,    // 0x0c: mov x0, #0
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
            0x9400_0000,    // 0x18: bl extPairSlow
            0xa8c1_7bfd,    // 0x1c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x20: ret
        ];
        let slow_target = atoms::TargetRef::Sym {
            name: "ext_pair_slow".to_string(),
            weak: false,
        };
        let fwd_relocs = vec![atoms::ParsedReloc {
            offset: 0x18,
            kind: atoms::RelocKind::Call26,
            target: Some(slow_target.clone()),
            addend: 0,
        }];
        let fwd_atom = mk_atom("decodeFastSlow", &fwd_words, fwd_relocs);
        let fwd_bs = words_to_bytes(&fwd_words);
        let fwd_abi = infer::infer_fn_abi(
            &fwd_atom,
            &fwd_bs,
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let slow_sig = fwd_abi
            .call_sigs
            .iter()
            .find(|c| c.target == slow_target)
            .unwrap();
        assert_eq!(slow_sig.ret_count, 2);
        assert_eq!(fwd_abi.ret_regs, vec![0, 1]);

        // Negative check: 1-reg forwarding wrapper with no `x1` evidence stays `ret_count = 1`.
        let one_words = [
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0x9400_0000,    // bl ext_one
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ];
        let one_target = atoms::TargetRef::Sym {
            name: "ext_one".to_string(),
            weak: false,
        };
        let one_atom = mk_atom(
            "wrapOne",
            &one_words,
            vec![atoms::ParsedReloc {
                offset: 0x04,
                kind: atoms::RelocKind::Call26,
                target: Some(one_target.clone()),
                addend: 0,
            }],
        );
        let one_abi = infer::infer_fn_abi(
            &one_atom,
            &words_to_bytes(&one_words),
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let one_sig = one_abi
            .call_sigs
            .iter()
            .find(|c| c.target == one_target)
            .unwrap();
        assert_eq!(one_sig.ret_count, 1);
        assert_eq!(one_abi.ret_regs, vec![0]);
    }

    #[test]
    fn abi_infer_builder_chain_two_pass_and_same_atoms_site_rets() {
        let mk_atom = |ident: &str, words: &[u32], relocs: Vec<atoms::ParsedReloc>| {
            let has_relocs = !relocs.is_empty();
            atoms::ParsedCodeAtom {
                ident: ident.to_string(),
                debug_name: format!(".text.{}", ident),
                namespace: None,
                bytes: atoms::AtomBytesSource::Inline(words_to_bytes(words)),
                relocs,
                has_relocs,
            }
        };

        // 1. Builder chaining: `bl ext_builder` returns `x0` which is reused as arg 0 of the
        //    second `bl ext_builder` without being rewritten, then ignored before void return.
        let chain_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xd280_0021,    // 0x04: mov x1, #1
            0x9400_0000,    // 0x08: bl ext_builder
            0xd280_0041,    // 0x0c: mov x1, #2
            0x9400_0000,    // 0x10: bl ext_builder
            0xa8c1_7bfd,    // 0x14: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x18: ret
        ];
        let b_target = atoms::TargetRef::Sym {
            name: "ext_builder".to_string(),
            weak: false,
        };
        let chain_relocs = vec![
            atoms::ParsedReloc {
                offset: 0x08,
                kind: atoms::RelocKind::Call26,
                target: Some(b_target.clone()),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x10,
                kind: atoms::RelocKind::Call26,
                target: Some(b_target.clone()),
                addend: 0,
            },
        ];
        let chain_atom = mk_atom("builderChain", &chain_words, chain_relocs);
        let chain_bs = words_to_bytes(&chain_words);
        let chain_abi = infer::infer_fn_abi(
            &chain_atom,
            &chain_bs,
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let b_sig = chain_abi
            .call_sigs
            .iter()
            .find(|c| c.target == b_target)
            .unwrap();
        assert_eq!((b_sig.arg_count, b_sig.ret_count), (2, 1));
        let chain_mach = fn_lift::build_fn_mach_cfg(
            &chain_bs,
            &chain_atom.relocs,
            &chain_abi.call_sigs,
            &chain_abi.indirect_sigs,
        )
        .unwrap();
        let chain_lay = fn_lift::infer_frame_layout(&chain_mach, 0, &[]).unwrap();
        let chain_hints = fn_lift::compute_fn_hints(
            &chain_mach,
            chain_lay,
            &chain_abi.entry_args,
            &chain_abi.ret_regs,
        )
        .unwrap();
        let _ = fn_lift::lift_fn(&chain_mach, &chain_hints).unwrap();

        // 2. `SameAtoms` merges caller `site_rets`: 1-instruction `ret` passthrough callee
        //    statically infers `ret = []`, but caller reads `x0` post-call and must upgrade to 1.
        let id_words = [0xd65f_03c0u32]; // ret
        let id_atom = mk_atom("passthroughRet", &id_words, vec![]);
        let caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // 0x04: bl passthroughRet
            0x9100_0400,    // 0x08: add x0, x0, #1
            0xa8c1_7bfd,    // 0x0c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x10: ret
        ];
        let id_target = atoms::TargetRef::Atom {
            id_expr: "passthroughRetAtomId".to_string(),
            sec_off: 0,
        };
        let caller_relocs = vec![atoms::ParsedReloc {
            offset: 0x04,
            kind: atoms::RelocKind::Call26,
            target: Some(id_target.clone()),
            addend: 0,
        }];
        let caller_atom = mk_atom("callsPassthrough", &caller_words, caller_relocs);
        let caller_bs = words_to_bytes(&caller_words);
        let caller_abi = infer::infer_fn_abi(
            &caller_atom,
            &caller_bs,
            &[id_atom, caller_atom.clone()],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let id_sig = caller_abi
            .call_sigs
            .iter()
            .find(|c| c.target == id_target)
            .unwrap();
        assert_eq!(id_sig.ret_count, 1);
        let caller_mach = fn_lift::build_fn_mach_cfg(
            &caller_bs,
            &caller_atom.relocs,
            &caller_abi.call_sigs,
            &caller_abi.indirect_sigs,
        )
        .unwrap();
        let caller_lay = fn_lift::infer_frame_layout(&caller_mach, 0, &[]).unwrap();
        let caller_hints = fn_lift::compute_fn_hints(
            &caller_mach,
            caller_lay,
            &caller_abi.entry_args,
            &caller_abi.ret_regs,
        )
        .unwrap();
        let _ = fn_lift::lift_fn(&caller_mach, &caller_hints).unwrap();
    }

    #[test]
    fn abi_infer_varargs_prologue_and_same_atoms_arg_clamping() {
        let mk_atom = |ident: &str, words: &[u32], relocs: Vec<atoms::ParsedReloc>| {
            let has_relocs = !relocs.is_empty();
            atoms::ParsedCodeAtom {
                ident: ident.to_string(),
                debug_name: format!(".text.{}", ident),
                namespace: None,
                bytes: atoms::AtomBytesSource::Inline(words_to_bytes(words)),
                relocs,
                has_relocs,
            }
        };

        // 1. AAPCS64 variadic prologue spilling `x1..x7` + `q0..q7` to frame (`fixed = 1`).
        let va_words = [
            0xd104_03ffu32, // sub sp, sp, #256
            0xa90f_7bfd,    // stp x29, x30, [sp, #240]
            0x9103_c3fd,    // add x29, sp, #240
            0xaa00_03e8,    // mov x8, x0
            0xa938_8ba1,    // stp x1, x2, [x29, #-120]
            0xa939_93a3,    // stp x3, x4, [x29, #-104]
            0xa93a_9ba5,    // stp x5, x6, [x29, #-88]
            0xf81b_83a7,    // stur x7, [x29, #-72]
            0xad00_07e0,    // stp q0, q1, [sp]
            0xad01_0fe2,    // stp q2, q3, [sp, #32]
            0xad02_17e4,    // stp q4, q5, [sp, #64]
            0xad03_1fe6,    // stp q6, q7, [sp, #96]
            0xaa08_03e0,    // mov x0, x8
            0xa94f_7bfd,    // ldp x29, x30, [sp, #240]
            0x9104_03ff,    // add sp, sp, #256
            0xd65f_03c0,    // ret
        ];
        let va_atom = mk_atom("varargsFmt", &va_words, vec![]);
        let va_abi = infer::infer_fn_abi(
            &va_atom,
            &words_to_bytes(&va_words),
            &[],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert_eq!(va_abi.varargs_fixed_args, Some(1));

        // Caller calls `ext_prep` (clobbering x2..x7), sets `x1 = #42`, and calls `varargsFmt`.
        let caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // 0x04: bl ext_prep
            0xd280_0541,    // 0x08: mov x1, #42
            0x9400_0000,    // 0x0c: bl varargsFmt
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let va_target = atoms::TargetRef::Atom {
            id_expr: "varargsFmtAtomId".to_string(),
            sec_off: 0,
        };
        let caller_relocs = vec![
            atoms::ParsedReloc {
                offset: 0x04,
                kind: atoms::RelocKind::Call26,
                target: Some(atoms::TargetRef::Sym {
                    name: "ext_prep".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x0c,
                kind: atoms::RelocKind::Call26,
                target: Some(va_target.clone()),
                addend: 0,
            },
        ];
        let caller_atom = mk_atom("callsVarargs", &caller_words, caller_relocs);
        let caller_bs = words_to_bytes(&caller_words);
        let caller_abi = infer::infer_fn_abi(
            &caller_atom,
            &caller_bs,
            &[va_atom, caller_atom.clone()],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let va_sig = caller_abi
            .call_sigs
            .iter()
            .find(|c| c.target == va_target)
            .unwrap();
        assert_eq!(va_sig.arg_count, 2);
        assert!(caller_abi.entry_args.is_empty());
        let caller_mach = fn_lift::build_fn_mach_cfg(
            &caller_bs,
            &caller_atom.relocs,
            &caller_abi.call_sigs,
            &caller_abi.indirect_sigs,
        )
        .unwrap();
        let caller_lay = fn_lift::infer_frame_layout(&caller_mach, 0, &[]).unwrap();
        let caller_hints = fn_lift::compute_fn_hints(
            &caller_mach,
            caller_lay,
            &caller_abi.entry_args,
            &caller_abi.ret_regs,
        )
        .unwrap();
        let _ = fn_lift::lift_fn(&caller_mach, &caller_hints).unwrap();

        // 2. Non-varargs `SameAtoms` callee with dead/unmaterialized arg clamped to `exact_k_max`.
        let skip_words = [0x8b02_0000u32, 0xd65f_03c0]; // add x0, x0, x2; ret (arg_count = 3)
        let skip_atom = mk_atom("skipMidArg", &skip_words, vec![]);
        let clamp_target = atoms::TargetRef::Atom {
            id_expr: "skipMidArgAtomId".to_string(),
            sec_off: 0,
        };
        let clamp_relocs = vec![
            atoms::ParsedReloc {
                offset: 0x04,
                kind: atoms::RelocKind::Call26,
                target: Some(atoms::TargetRef::Sym {
                    name: "ext_prep".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
            atoms::ParsedReloc {
                offset: 0x0c,
                kind: atoms::RelocKind::Call26,
                target: Some(clamp_target.clone()),
                addend: 0,
            },
        ];
        let clamp_atom = mk_atom("callsClamped", &caller_words, clamp_relocs);
        let clamp_abi = infer::infer_fn_abi(
            &clamp_atom,
            &caller_bs,
            &[skip_atom, clamp_atom.clone()],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &[],
            &fn_lift::IndirectSigs::default(),
            0,
        )
        .unwrap();
        let clamp_sig = clamp_abi
            .call_sigs
            .iter()
            .find(|c| c.target == clamp_target)
            .unwrap();
        assert_eq!(clamp_sig.arg_count, 3);
        let clamp_mach = fn_lift::build_fn_mach_cfg(
            &caller_bs,
            &clamp_atom.relocs,
            &clamp_abi.call_sigs,
            &clamp_abi.indirect_sigs,
        )
        .unwrap();
        let clamp_lay = fn_lift::infer_frame_layout(&clamp_mach, 0, &[]).unwrap();
        let clamp_hints = fn_lift::compute_fn_hints(
            &clamp_mach,
            clamp_lay,
            &clamp_abi.entry_args,
            &clamp_abi.ret_regs,
        )
        .unwrap();
        let _ = fn_lift::lift_fn(&clamp_mach, &clamp_hints).unwrap();
    }

    #[test]
    fn parse_call_sigs_tristate_and_planned_vdec_out_dir_helpers() {
        // 1. `parse_call_sigs` tri-state: omitted -> None, `:sret` -> Some(true), `:nosret` -> Some(false).
        let sigs = parse_call_sigs(&[
            "alpha_fn:3:0".to_string(),
            "beta_fn:2:0:sret".to_string(),
            "gamma_fn:2:0:nosret".to_string(),
            "atom:deltaAtomId:1:0".to_string(),
            "atom:epsAtomId:0x10:2:0:nosret".to_string(),
            "atom:zetaAtomId:0x20:1:0:sret".to_string(),
        ])
        .unwrap();
        assert_eq!(sigs[0].sret_override, None);
        assert!(!sigs[0].uses_sret);
        assert_eq!(sigs[1].sret_override, Some(true));
        assert!(sigs[1].uses_sret);
        assert_eq!(sigs[2].sret_override, Some(false));
        assert!(!sigs[2].uses_sret);
        assert_eq!(sigs[3].sret_override, None);
        assert_eq!(sigs[4].sret_override, Some(false));
        assert_eq!(sigs[5].sret_override, Some(true));
        assert!(sigs[5].uses_sret);
        assert!(parse_call_sigs(&["bad_fn:1:0:bogus".to_string()]).is_err());

        // 2. End-to-end `parse_call_sigs` without `:sret` preserves sibling `sret` through `infer_fn_abi` + `build_fn_mach_cfg`.
        let callee_words = [0xf900_0100u32, 0xd65f_03c0]; // str x0, [x8]; ret
        let callee_atom = atoms::ParsedCodeAtom {
            ident: "sret_worker".to_string(),
            debug_name: ".text.sret_worker".to_string(),
            namespace: None,
            bytes: atoms::AtomBytesSource::Inline(words_to_bytes(&callee_words)),
            relocs: vec![],
            has_relocs: false,
        };
        let caller_words = [
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0x9100_03fd,    // mov x29, sp
            0x9400_0000,    // bl sret_worker
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ];
        let caller_bs = words_to_bytes(&caller_words);
        let caller_relocs = vec![atoms::ParsedReloc {
            offset: 0x08,
            kind: atoms::RelocKind::Call26,
            target: Some(atoms::TargetRef::Sym {
                name: "sret_worker".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let caller_atom = atoms::ParsedCodeAtom {
            ident: "sret_caller".to_string(),
            debug_name: ".text.sret_caller".to_string(),
            namespace: None,
            bytes: atoms::AtomBytesSource::Inline(caller_bs.clone()),
            relocs: caller_relocs.clone(),
            has_relocs: true,
        };
        let explicit = parse_call_sigs(&["sret_worker:3:0".to_string()]).unwrap();
        let abi = infer::infer_fn_abi(
            &caller_atom,
            &caller_bs,
            &[caller_atom.clone(), callee_atom],
            &std::collections::BTreeMap::new(),
            std::path::Path::new("."),
            &dwarf::DwarfIndex::default(),
            None,
            None,
            &explicit,
            &fn_lift::IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs[0].arg_count, 3);
        assert!(abi.call_sigs[0].uses_sret);
        assert!(abi.entry_args.contains(&8));
        assert!(abi.ret_regs.is_empty());
        let mach = fn_lift::build_fn_mach_cfg(
            &caller_bs,
            &caller_relocs,
            &abi.call_sigs,
            &abi.indirect_sigs,
        )
        .unwrap();
        assert_eq!(mach.sret_syms, vec![0]);

        // 3. `planned_vdec_out_dir` appends `/VDec` cleanly across relative paths.
        assert_eq!(
            planned_vdec_out_dir(std::path::Path::new("Generated")),
            "Generated/VDec"
        );
        assert_eq!(
            planned_vdec_out_dir(std::path::Path::new("../../Generated")),
            "../../Generated/VDec"
        );
        assert_eq!(planned_vdec_out_dir(std::path::Path::new(".")), "VDec");
        assert_eq!(
            planned_vdec_out_dir(std::path::Path::new("Generated/VDec")),
            "Generated/VDec"
        );
        assert_eq!(planned_vdec_out_dir(std::path::Path::new("VDec")), "VDec");
    }

    #[test]
    fn shards_honors_namespace_under_hidden_generated_lean_and_split_arms_toml() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_shards_hidden_dir_and_split_arms");
        let _ = fs::remove_dir_all(&scratch);
        let build_dir = scratch.join("Pkg/Proofs/Build");
        let gen_vdec = scratch.join(".GeneratedLean/GeneratedLean/VDec");
        let custom_gen = scratch.join("custom_src/GeneratedLean/VDec");
        fs::create_dir_all(&build_dir).unwrap();
        fs::create_dir_all(&gen_vdec).unwrap();
        fs::create_dir_all(&custom_gen).unwrap();
        fs::write(scratch.join("lakefile.lean"), "-- fake root\n").unwrap();
        fs::create_dir_all(scratch.join(".git")).unwrap();

        // 4-arm dispatch function so both `--shards 2` and `split_arms` exercise multiple blocks/arms.
        let dispatch_bytes = fmt_inline_bytes(&[
            0xf100_041f, // 0x00: cmp x0, #1
            0x5400_00a0, // 0x04: b.eq +20 (-> 0x18)
            0xf100_081f, // 0x08: cmp x0, #2
            0x5400_00c0, // 0x0c: b.eq +24 (-> 0x24)
            0xd280_0140, // 0x10: mov x0, #10
            0xd65f_03c0, // 0x14: ret
            0xd280_0280, // 0x18: mov x0, #20
            0x9100_0400, // 0x1c: add x0, x0, #1
            0xd65f_03c0, // 0x20: ret
            0xd280_03c0, // 0x24: mov x0, #30
            0xd65f_03c0, // 0x28: ret
        ]);
        let atoms_src = format!(
            r#"namespace GeneratedLean.Atoms

@[expose] def dispatch_fnAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := dispatch_fnAtomId,
    debugName := ".text.dispatch_fn",
    bytes := [{dispatch_bytes}],
    relocs := []
  }}

end GeneratedLean.Atoms
"#
        );
        fs::write(gen_vdec.join("DemoAtoms.lean"), &atoms_src).unwrap();

        let cfg_path = build_dir.join("decompile.toml");
        fs::write(
            &cfg_path,
            r#"
base_dir = "../../../.GeneratedLean"
atoms = "GeneratedLean/VDec/DemoAtoms.lean"
atom_import = "GeneratedLean.VDec.DemoAtoms"
out_dir = "GeneratedLean/VDec"
no_dwarf = true

[[fn]]
atom = "dispatch_fn"
fn_name = "dispatchFullNs"
out = "DispatchFullNsDecomp.lean"
namespace = "GeneratedLean.VDec.DispatchFullNsDecomp"
shards = 2
split_arms = "DispatchArms"
max_arms = 2

[[fn]]
atom = "dispatch_fn"
fn_name = "dispatchParentNs"
out = "DispatchParentNsDecomp.lean"
namespace = "GeneratedLean.VDec"
shards = 2
"#,
        )
        .unwrap();

        let manifest_path = gen_vdec.join(".decompile.outputs");
        let cli = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            cfg_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli).unwrap();

        let full_top = fs::read_to_string(gen_vdec.join("DispatchFullNsDecomp.lean")).unwrap();
        let full_s0 =
            fs::read_to_string(gen_vdec.join("DispatchFullNsDecomp/Shard0.lean")).unwrap();
        assert!(
            full_top.contains("public import GeneratedLean.VDec.DispatchFullNsDecomp.Meta"),
            "missing valid Meta import:\n{}",
            full_top
        );
        assert!(
            full_top.contains("public import GeneratedLean.VDec.DispatchFullNsDecomp.Shard0"),
            "missing valid Shard0 import:\n{}",
            full_top
        );
        assert!(
            full_s0.contains("public import GeneratedLean.VDec.DispatchFullNsDecomp.Meta"),
            "shard0 missing valid Meta import:\n{}",
            full_s0
        );
        assert!(
            !full_top.contains(".GeneratedLean.") && !full_s0.contains(".GeneratedLean."),
            "hidden .GeneratedLean directory leaked into Lean import"
        );

        let parent_top =
            fs::read_to_string(gen_vdec.join("DispatchParentNsDecomp.lean")).unwrap();
        assert!(
            parent_top.contains("public import GeneratedLean.VDec.DispatchParentNsDecomp.Meta"),
            "parent namespace target should still import valid Meta:\n{}",
            parent_top
        );
        assert!(!parent_top.contains(".GeneratedLean."));

        // `split_arms` configured via `decompile.toml` must emit Common/Arm*/Dispatch modules
        // with clean module imports and register them in `--out-manifest`.
        let arms_dir = gen_vdec.join("DispatchArms");
        assert!(arms_dir.join("Common.lean").is_file());
        assert!(arms_dir.join("Arm0.lean").is_file());
        assert!(arms_dir.join("Dispatch.lean").is_file());
        let common_txt = fs::read_to_string(arms_dir.join("Common.lean")).unwrap();
        assert!(
            common_txt.contains("import GeneratedLean.VDec.DispatchFullNsDecomp"),
            "split_arms Common.lean missing decomp import:\n{}",
            common_txt
        );
        assert!(!common_txt.contains(".GeneratedLean."));
        let manifest = fs::read_to_string(&manifest_path).unwrap();
        assert!(manifest.contains("GeneratedLean/VDec/DispatchArms/Common.lean"));
        assert!(manifest.contains("GeneratedLean/VDec/DispatchArms/Dispatch.lean"));

        // Non-dot custom `base_dir` (e.g. Lake `srcDir := "custom_src"`) with matching `namespace`
        // must honor `namespace` as the shard module prefix rather than leaking `custom_src.`.
        fs::write(custom_gen.join("DemoAtoms.lean"), &atoms_src).unwrap();
        let custom_cfg = build_dir.join("decompile_custom.toml");
        fs::write(
            &custom_cfg,
            r#"
base_dir = "../../../custom_src"
atoms = "GeneratedLean/VDec/DemoAtoms.lean"
atom_import = "GeneratedLean.VDec.DemoAtoms"
out_dir = "GeneratedLean/VDec"
no_dwarf = true

[[fn]]
atom = "dispatch_fn"
fn_name = "dispatchCustomSrc"
out = "DispatchCustomSrcDecomp.lean"
namespace = "GeneratedLean.VDec.DispatchCustomSrcDecomp"
shards = 2
"#,
        )
        .unwrap();
        let cli_custom = Cli::try_parse_from([
            "arm64-decompile",
            "--config",
            custom_cfg.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_custom).unwrap();
        let custom_top =
            fs::read_to_string(custom_gen.join("DispatchCustomSrcDecomp.lean")).unwrap();
        assert!(
            custom_top.contains("public import GeneratedLean.VDec.DispatchCustomSrcDecomp.Meta"),
            "expected explicit namespace honored for shard prefix:\n{}",
            custom_top
        );
        assert!(!custom_top.contains("custom_src."));

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn partial_lane_simd_writes_eliminate_spurious_vreg_entry_args() {
        // 1. Entry block after prologue: `ins v2.d[0..1]` and `ins v3.d[0..1]` initialize full
        //    128-bit vectors before `stp q2, q3, [sp]`. Neither `v2` nor `v3` may appear in
        //    entry `ssa_locs`, and `lift_fn` must succeed via synthetic undef-v128 edge split.
        let entry_ins_words: &[u32] = &[
            0xd100_83ff, // 0x00: sub sp, sp, #32
            0x4e08_1c02, // 0x04: ins v2.d[0], x0
            0x4e18_1c22, // 0x08: ins v2.d[1], x1
            0x4e08_1c43, // 0x0c: ins v3.d[0], x2
            0x4e18_1c63, // 0x10: ins v3.d[1], x3
            0xad00_0fe2, // 0x14: stp q2, q3, [sp]
            0x9100_83ff, // 0x18: add sp, sp, #32
            0xd65f_03c0, // 0x1c: ret
        ];
        let bs1 = words_to_bytes(entry_ins_words);
        let mach1 =
            fn_lift::build_fn_mach_cfg(&bs1, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let lay1 = fn_lift::infer_frame_layout(&mach1, 0, &[]).unwrap();
        let hints1 = fn_lift::compute_fn_hints(&mach1, lay1, &[0, 1, 2, 3], &[]).unwrap();
        assert!(
            hints1.block_ins[mach1.entry]
                .ssa_locs
                .iter()
                .all(|(loc, _)| !matches!(loc, fn_lift::Loc::Vreg(_))),
            "spurious vreg entry args in entry_ins: {:?}",
            hints1.block_ins[mach1.entry].ssa_locs
        );
        let ir1 = fn_lift::lift_fn(&mach1, &hints1).expect("entry ins v2/v3 should lift cleanly");
        assert_eq!(
            ir1.params,
            vec![
                lift::ParamTy::I64,
                lift::ParamTy::I64,
                lift::ParamTy::I64,
                lift::ParamTy::I64,
            ]
        );

        // 2. Non-entry block after branch: `ins v2.d[0], x0; ins v2.d[1], x1; str q2, [x2]; ret`.
        let branch_ins_words: &[u32] = &[
            0xb400_00a0, // 0x00: cbz x0, +20 (-> 0x14)
            0x4e08_1c02, // 0x04: ins v2.d[0], x0
            0x4e18_1c22, // 0x08: ins v2.d[1], x1
            0x3d80_0042, // 0x0c: str q2, [x2]
            0xd65f_03c0, // 0x10: ret
            0xd65f_03c0, // 0x14: ret
        ];
        let bs2 = words_to_bytes(branch_ins_words);
        let mach2 =
            fn_lift::build_fn_mach_cfg(&bs2, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let lay2 = fn_lift::infer_frame_layout(&mach2, 0, &[]).unwrap();
        let hints2 = fn_lift::compute_fn_hints(&mach2, lay2, &[0, 1, 2], &[]).unwrap();
        assert!(
            hints2.block_ins[mach2.entry]
                .ssa_locs
                .iter()
                .all(|(loc, _)| !matches!(loc, fn_lift::Loc::Vreg(_))),
            "spurious vreg entry args in branch_ins: {:?}",
            hints2.block_ins[mach2.entry].ssa_locs
        );
        let ir2 = fn_lift::lift_fn(&mach2, &hints2).expect("branch ins v2 should lift cleanly");
        assert_eq!(
            ir2.params,
            vec![lift::ParamTy::I64, lift::ParamTy::I64, lift::ParamTy::I64]
        );

        // 3. Single-lane `ld1` pair initializing `v2` (`ld1 {v2.d}[0], [x0]; ld1 {v2.d}[1], [x1]`).
        let ld1_words: &[u32] = &[
            0xd100_43ff, // 0x00: sub sp, sp, #16
            0x0d40_8402, // 0x04: ld1 {v2.d}[0], [x0]
            0x4d40_8422, // 0x08: ld1 {v2.d}[1], [x1]
            0x3d80_03e2, // 0x0c: str q2, [sp]
            0x9100_43ff, // 0x10: add sp, sp, #16
            0xd65f_03c0, // 0x14: ret
        ];
        let bs3 = words_to_bytes(ld1_words);
        let mach3 =
            fn_lift::build_fn_mach_cfg(&bs3, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let lay3 = fn_lift::infer_frame_layout(&mach3, 0, &[]).unwrap();
        let hints3 = fn_lift::compute_fn_hints(&mach3, lay3, &[0, 1], &[]).unwrap();
        assert!(
            hints3.block_ins[mach3.entry]
                .ssa_locs
                .iter()
                .all(|(loc, _)| !matches!(loc, fn_lift::Loc::Vreg(_))),
            "spurious vreg entry args in ld1_words: {:?}",
            hints3.block_ins[mach3.entry].ssa_locs
        );
        fn_lift::lift_fn(&mach3, &hints3).expect("ld1 pair init should lift cleanly");

        // 4. Sub-width partial-lane write (`ins v2.s[0], w0; str s2, [sp]`): only bytes 0..4 read.
        let sub_words: &[u32] = &[
            0xd100_43ff, // 0x00: sub sp, sp, #16
            0x4e04_1c02, // 0x04: ins v2.s[0], w0
            0xbd00_03e2, // 0x08: str s2, [sp]
            0x9100_43ff, // 0x0c: add sp, sp, #16
            0xd65f_03c0, // 0x10: ret
        ];
        let bs4 = words_to_bytes(sub_words);
        let mach4 =
            fn_lift::build_fn_mach_cfg(&bs4, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let lay4 = fn_lift::infer_frame_layout(&mach4, 0, &[]).unwrap();
        let hints4 = fn_lift::compute_fn_hints(&mach4, lay4, &[0], &[]).unwrap();
        assert!(
            hints4.block_ins[mach4.entry]
                .ssa_locs
                .iter()
                .all(|(loc, _)| !matches!(loc, fn_lift::Loc::Vreg(_))),
            "spurious vreg entry args in sub_words: {:?}",
            hints4.block_ins[mach4.entry].ssa_locs
        );
        fn_lift::lift_fn(&mach4, &hints4).expect("sub-width ins+str should lift cleanly");

        // 5. Partial-lane `ins` immediately after a `bl` call in the same block.
        let post_call_words: &[u32] = &[
            0xa9be_7bfd, // 0x00: stp x29, x30, [sp, #-32]!
            0x9400_0000, // 0x04: bl helper (clobbers v0..v31)
            0x4e08_1c02, // 0x08: ins v2.d[0], x0
            0x4e18_1c22, // 0x0c: ins v2.d[1], x1
            0x3d80_07e2, // 0x10: str q2, [sp, #16]
            0xa8c2_7bfd, // 0x14: ldp x29, x30, [sp], #32
            0xd65f_03c0, // 0x18: ret
        ];
        let bs5 = words_to_bytes(post_call_words);
        let target5 = atoms::TargetRef::Sym {
            name: "helper".to_string(),
            weak: false,
        };
        let relocs5 = vec![atoms::ParsedReloc {
            offset: 4,
            kind: atoms::RelocKind::Call26,
            target: Some(target5.clone()),
            addend: 0,
        }];
        let sigs5 = vec![fn_lift::CallSig {
            sym_id: 0,
            target: target5,
            arg_count: 0,
            ret_count: 2,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let mut mach5 =
            fn_lift::build_fn_mach_cfg(&bs5, &relocs5, &sigs5, &fn_lift::IndirectSigs::default())
                .unwrap();
        let lay5 = fn_lift::infer_frame_layout(&mach5, 0, &[]).unwrap();
        let hints5 = fn_lift::compute_fn_hints_with_masks(&mut mach5, lay5, &[], &[]).unwrap();
        assert!(
            hints5.block_ins[mach5.entry]
                .ssa_locs
                .iter()
                .all(|(loc, _)| !matches!(loc, fn_lift::Loc::Vreg(_))),
            "spurious vreg entry args after bl: {:?}",
            hints5.block_ins[mach5.entry].ssa_locs
        );
        fn_lift::lift_fn(&mach5, &hints5).expect("ins after bl should lift cleanly");

        // 6. Positive preservation: genuine entry arg `v0` where only lane 1 is overwritten
        //    (`ins v0.d[1], x0; str q0, [sp]`) MUST retain `(Loc::Vreg(0), V128)` at entry.
        let genuine_v0_words: &[u32] = &[
            0xd100_43ff, // 0x00: sub sp, sp, #16
            0x4e18_1c00, // 0x04: ins v0.d[1], x0
            0x3d80_03e0, // 0x08: str q0, [sp]
            0x9100_43ff, // 0x0c: add sp, sp, #16
            0xd65f_03c0, // 0x10: ret
        ];
        let bs6 = words_to_bytes(genuine_v0_words);
        let mach6 =
            fn_lift::build_fn_mach_cfg(&bs6, &[], &[], &fn_lift::IndirectSigs::default()).unwrap();
        let lay6 = fn_lift::infer_frame_layout(&mach6, 0, &[]).unwrap();
        let hints6 = fn_lift::compute_fn_hints(&mach6, lay6, &[0], &[]).unwrap();
        assert!(
            hints6.block_ins[mach6.entry]
                .ssa_locs
                .contains(&(fn_lift::Loc::Vreg(0), cfg::IrTy::V128)),
            "genuine live-in v0 lane 0 must remain in entry ssa_locs: {:?}",
            hints6.block_ins[mach6.entry].ssa_locs
        );
        fn_lift::lift_fn(&mach6, &hints6).expect("genuine v0 partial-overwrite should lift");

        // 7. Entry block reads genuine live-in `v0`, calls `bl helper` (clobbering `v0`), then
        //    re-initializes `v0` via partial-lane `ins` in the same block: must split after `bl`.
        let post_call_entry_v0_words: &[u32] = &[
            0xa9be_7bfd, // 0x00: stp x29, x30, [sp, #-32]!
            0x9e66_0000, // 0x04: fmov x0, d0
            0x9400_0000, // 0x08: bl helper (clobbers v0..v31)
            0x4e08_1c00, // 0x0c: ins v0.d[0], x0
            0x4e18_1c20, // 0x10: ins v0.d[1], x1
            0x3d80_07e0, // 0x14: str q0, [sp, #16]
            0xa8c2_7bfd, // 0x18: ldp x29, x30, [sp], #32
            0xd65f_03c0, // 0x1c: ret
        ];
        let bs7 = words_to_bytes(post_call_entry_v0_words);
        let target7 = atoms::TargetRef::Sym {
            name: "helper".to_string(),
            weak: false,
        };
        let relocs7 = vec![atoms::ParsedReloc {
            offset: 8,
            kind: atoms::RelocKind::Call26,
            target: Some(target7.clone()),
            addend: 0,
        }];
        let sigs7 = vec![fn_lift::CallSig {
            sym_id: 0,
            target: target7,
            arg_count: 1,
            ret_count: 2,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let mut mach7 =
            fn_lift::build_fn_mach_cfg(&bs7, &relocs7, &sigs7, &fn_lift::IndirectSigs::default())
                .unwrap();
        let lay7 = fn_lift::infer_frame_layout(&mach7, 0, &[]).unwrap();
        let hints7 = fn_lift::compute_fn_hints_with_masks(&mut mach7, lay7, &[], &[]).unwrap();
        assert!(
            hints7.block_ins[mach7.entry]
                .ssa_locs
                .contains(&(fn_lift::Loc::Vreg(0), cfg::IrTy::V128)),
            "genuine live-in v0 before bl must remain in entry ssa_locs: {:?}",
            hints7.block_ins[mach7.entry].ssa_locs
        );
        fn_lift::lift_fn(&mach7, &hints7)
            .expect("re-initializing clobbered entry v0 via ins after bl should lift cleanly");
    }

    #[test]
    fn blr_sret_lift_emit_and_monadic_emit() {
        // 1. `--indirect-sig` parsing for `:sret` / `:nosret` on offset and default entries,
        //    ensuring explicit per-offset overrides without `:sret`/`:nosret` do not inherit
        //    `blr_default_sret`.
        let parsed = parse_indirect_sigs(&[
            "0x14:2:0:sret".into(),
            "0x20:1:1".into(),
            "0x24:1:0:nosret".into(),
            "default:1:0:sret".into(),
        ])
        .unwrap();
        assert_eq!(parsed.lookup_blr(0x14), Some((2, 0)));
        assert_eq!(parsed.lookup_blr_sret(0x14), Some(true));
        assert_eq!(parsed.lookup_blr(0x20), Some((1, 1)));
        assert_eq!(parsed.lookup_blr_sret(0x20), None);
        assert_eq!(parsed.lookup_blr_sret(0x24), Some(false));
        assert_eq!(parsed.lookup_blr_sret(0x40), Some(true));

        let parsed_nosret_default = parse_indirect_sigs(&[
            "0x10:2:0".into(),
            "default:2:0:nosret".into(),
        ])
        .unwrap();
        assert_eq!(parsed_nosret_default.lookup_blr(0x10), Some((2, 0)));
        assert_eq!(parsed_nosret_default.lookup_blr_sret(0x10), None);
        assert_eq!(parsed_nosret_default.lookup_blr_sret(0x30), Some(false));

        // 2. End-to-end `add x8, sp, #8; mov x9, x2; blr x9; ldr x0, [sp, #8]; ret`
        //    lifts `Op::CallIndirect { is_sret: true }` with `x8` as arg 0, emits
        //    `.blr 2 0 0x0#8 true`, `.callIndirect ... 0 true`, and `MProg.doCallIndirectSret`.
        let words = [
            0xd100_c3ffu32, // 0x00: sub sp, sp, #48
            0xa902_7bfd,    // 0x04: stp x29, x30, [sp, #32]
            0x9100_23e8,    // 0x08: add x8, sp, #8
            0xaa02_03e9,    // 0x0c: mov x9, x2
            0xd63f_0120,    // 0x10: blr x9
            0xf940_07e0,    // 0x14: ldr x0, [sp, #8]
            0xa942_7bfd,    // 0x18: ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // 0x1c: add sp, sp, #48
            0xd65f_03c0,    // 0x20: ret
        ];
        let bs = words_to_bytes(&words);
        let indirect_sigs = parse_indirect_sigs(&["0x10:2:0:sret".into()]).unwrap();
        let mach = fn_lift::build_fn_mach_cfg(&bs, &[], &[], &indirect_sigs).unwrap();
        assert!(mach.blocks.iter().flat_map(|b| &b.insts).any(|mi| matches!(
            mi.reloc,
            fn_lift::RelocExpect::Blr {
                arg_count: 2,
                ret_count: 0,
                is_sret: true,
                ..
            }
        )));
        let lay = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, lay, &[0, 1, 2], &[0]).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        let call_ops: Vec<(usize, usize, bool)> = ir
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter_map(|op| match op {
                lift::Op::CallIndirect {
                    args,
                    ret_count,
                    is_sret,
                    ..
                } => Some((args.len(), *ret_count, *is_sret)),
                _ => None,
            })
            .collect();
        // `is_sret = true` with `arg_count = 2` passes `[x8, x0, x1]` (3 args).
        assert_eq!(call_ops, vec![(3, 0, true)]);

        let emit_cfg = emit::EmitConfig {
            namespace: "VDec.Decompiled",
            fn_name: "pollWrap",
            atom_import: "MyMod.Atoms",
            atom_expr: "pollWrapAtom",
            debug_name: "poll_wrap",
            extra_imports: &[],
            extra_opens: &[],
        };
        let emitted = emit::emit_fn_lean_module(&emit_cfg, &bs, &mach, &hints, &ir, false).unwrap();
        assert!(
            emitted.contains(".blr 2 0 0x0#8 true"),
            "expected `.blr 2 0 0x0#8 true` in emitted CFG:\n{}",
            emitted
        );
        assert!(
            emitted.contains(".callIndirect ") && emitted.contains(" 0 true"),
            "expected `.callIndirect ... 0 true` in emitted IR:\n{}",
            emitted
        );

        let monadic = monadic_emit::emit_monadic_section(
            "pollWrap",
            &ir,
            &dwarf_hints::DwarfHints::default(),
        )
        .expect("monadic emission for sret blr should succeed");
        assert!(
            monadic.code.contains("MProg.doCallIndirectSret"),
            "expected MProg.doCallIndirectSret:\n{}",
            monadic.code
        );
        assert!(
            monadic.code.contains("evalMonadicOps_callIndirectSret_step"),
            "expected evalMonadicOps_callIndirectSret_step:\n{}",
            monadic.code
        );
    }

    #[test]
    fn shards_meta_emits_atom_import_and_open_for_cross_block_adrp_atom() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_shards_meta_cross_block_adrp_atom");
        let _ = fs::remove_dir_all(&scratch);
        let gen_dir = scratch.join("GeneratedLean");
        fs::create_dir_all(&gen_dir).unwrap();
        fs::write(scratch.join("lakefile.lean"), "-- fake root\n").unwrap();
        fs::create_dir_all(scratch.join(".git")).unwrap();

        // Function with `adrp x13, #0` live across a conditional branch into both successors.
        let cross_block_bytes = fmt_inline_bytes(&[
            0x9000_000d, // 0x00: adrp x13, #0       [reloc: adrpHi21 -> .atom cst16_offcc0AtomId 0]
            0xb400_0060, // 0x04: cbz x0, +12 (-> 0x10)
            0x9100_01a0, // 0x08: add x0, x13, #0    [reloc: addLo12  -> .atom cst16_offcc0AtomId 0]
            0xd65f_03c0, // 0x0c: ret
            0x9100_01a0, // 0x10: add x0, x13, #0    [reloc: addLo12  -> .atom cst16_offcc0AtomId 0]
            0x9100_0400, // 0x14: add x0, x0, #1
            0xd65f_03c0, // 0x18: ret
        ]);
        // Sibling 2-block function with no `.atom` references.
        let plain_bytes = fmt_inline_bytes(&[
            0xb400_0040, // 0x00: cbz x0, +8 (-> 0x08)
            0xd65f_03c0, // 0x04: ret
            0x9100_0400, // 0x08: add x0, x0, #1
            0xd65f_03c0, // 0x0c: ret
        ]);
        let atoms_src = format!(
            r#"namespace GeneratedLean.WidgetAtoms

@[expose] def cst16_offcc0AtomId : AtomSep.ObjLink.AtomId := {{ unit := "widget.o", idx := 0 }}
@[expose] def cross_adrpAtomId : AtomSep.ObjLink.AtomId := {{ unit := "widget.o", idx := 1 }}
@[expose] def plain_branchAtomId : AtomSep.ObjLink.AtomId := {{ unit := "widget.o", idx := 2 }}

@[expose] def cross_adrpAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := cross_adrpAtomId,
    debugName := ".text.cross_adrp",
    bytes := [{cross_block_bytes}],
    relocs := [
      {{ offset := 0, kind := .adrpHi21, target := .atom cst16_offcc0AtomId 0, addend := 0 }},
      {{ offset := 8, kind := .addLo12, target := .atom cst16_offcc0AtomId 0, addend := 0 }},
      {{ offset := 16, kind := .addLo12, target := .atom cst16_offcc0AtomId 0, addend := 0 }}
    ]
  }}

@[expose] def plain_branchAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := plain_branchAtomId,
    debugName := ".text.plain_branch",
    bytes := [{plain_bytes}],
    relocs := []
  }}

end GeneratedLean.WidgetAtoms
"#
        );
        let atoms_path = gen_dir.join("WidgetAtoms.lean");
        fs::write(&atoms_path, &atoms_src).unwrap();

        let cross_out = gen_dir.join("CrossAdrpDecomp.lean");
        let cli_cross = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "cross_adrp",
            "--mode",
            "fn",
            "--shards",
            "2",
            "--no-dwarf",
            "--no-pure",
            "--out",
            cross_out.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_cross).unwrap();

        let cross_meta = fs::read_to_string(gen_dir.join("CrossAdrpDecomp/Meta.lean")).unwrap();
        assert!(
            cross_meta.contains(".symPage 0 (.atom cst16_offcc0AtomId 0) (0)"),
            "expected cross-block .symPage atom ref in Meta.lean:\n{}",
            cross_meta
        );
        assert!(
            cross_meta.contains("public import GeneratedLean.WidgetAtoms\n"),
            "Meta.lean missing public import for atom ref:\n{}",
            cross_meta
        );
        assert!(
            cross_meta.contains(
                "open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift GeneratedLean.WidgetAtoms\n"
            ),
            "Meta.lean missing open for atom namespace:\n{}",
            cross_meta
        );

        let plain_out = gen_dir.join("PlainBranchDecomp.lean");
        let cli_plain = Cli::try_parse_from([
            "arm64-decompile",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "plain_branch",
            "--mode",
            "fn",
            "--shards",
            "2",
            "--no-dwarf",
            "--no-pure",
            "--out",
            plain_out.to_str().unwrap(),
            "-q",
        ])
        .unwrap();
        run(cli_plain).unwrap();

        let plain_meta = fs::read_to_string(gen_dir.join("PlainBranchDecomp/Meta.lean")).unwrap();
        assert!(
            !plain_meta.contains("GeneratedLean.WidgetAtoms"),
            "Meta.lean without .atom refs must omit atom import/open:\n{}",
            plain_meta
        );

        let _ = fs::remove_dir_all(&scratch);
    }
}
