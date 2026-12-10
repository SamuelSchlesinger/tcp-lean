// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `layout` Subcommand (`untrusted_dwarf::cli`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (prints hints for spec authors and auditors; nothing here
//!   reaches a Lean definition).
//! - **`rust-obj2lean layout <INPUT> [FILTER] [--lean]`**: struct/union layouts from DWARF, where
//!   `INPUT` is a relocatable `.o` with DWARF, a `*Index.json` (its `dwarf_types`), or a
//!   `translation.toml` (compiled with `-g2` to inspect C struct/union layouts). Prints a table
//!   (byte offset, size, bit range, type) and ready-to-paste `abbrev off<Field> : Nat := 0x..`
//!   definitions (nested aggregates flattened as `offIn_B`).
//!
//! # Key Types & Functions
//! - [`run_layout_cli`] (dispatched from `cli_main`).
//! - [`render_layout_table`], [`render_layout_lean`], [`debug_prefix_map_flags`].
//!
//! # When to Read This File
//! - Read this file when changing the output of `layout`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, bail};
use clap::Parser;

use super::{DwarfTypeLayout, read_elf_dwarf};
use crate::untrusted_driver::{
    ExportConfig, NATIVE_CFLAGS, NATIVE_CXX_EXTRA_FLAGS, NativeDriver, NativeObjectConfig,
    Toolchain, c_stem_ident, extract, find_zig_binary, load_configs,
    resolve_cli_existing_or_repo_path, resolve_llvm,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("CARGO_MANIFEST_DIR must be at <repo>/tools/rust-obj2lean")
        .to_path_buf()
}

/// `-fdebug-prefix-map` flags making DWARF paths host-independent.
pub fn debug_prefix_map_flags(entries: &[(&Path, &str)]) -> Vec<String> {
    let mut real: Vec<(String, String)> = Vec::new();
    for (dir, to) in entries {
        let mut variants = vec![dir.to_path_buf()];
        if let Ok(c) = dir.canonicalize()
            && c != *dir
        {
            variants.push(c);
        }
        for v in variants {
            let s = v.to_string_lossy().into_owned();
            if s.is_empty() || s.contains('=') || s.chars().any(char::is_whitespace) {
                continue;
            }
            let flag = format!("-fdebug-prefix-map={s}={to}");
            if !real.iter().any(|(_, f)| *f == flag) {
                real.push((s, flag));
            }
        }
    }
    real.sort_by_key(|(d, _)| d.len());
    real.into_iter().map(|(_, f)| f).collect()
}

/// Resolved native compiler binary and driver kind for DWARF probe compilation.
#[derive(Clone, Debug)]
pub(crate) struct DwarfCompiler {
    pub driver: NativeDriver,
    pub binary: PathBuf,
    pub sysroot: Option<PathBuf>,
}

/// Resolve a native compiler for `is_cpp`: honors explicit `NativeDriver::Zig`, otherwise prefers
/// LLVM `clang` / `clang++` and falls back to `zig cc` / `zig c++` if clang is not installed.
pub(crate) fn resolve_dwarf_compiler(
    preferred: Option<NativeDriver>,
    sysroot: Option<&Path>,
    is_cpp: bool,
    context_what: &str,
) -> Result<DwarfCompiler> {
    let sysroot = sysroot.map(Path::to_path_buf);
    if preferred == Some(NativeDriver::Zig) {
        return Ok(DwarfCompiler {
            driver: NativeDriver::Zig,
            binary: find_zig_binary(context_what)?,
            sysroot: None,
        });
    }
    let llvm = resolve_llvm(None, sysroot.as_deref(), context_what);
    if let Ok(tc) = llvm {
        let binary = if is_cpp { tc.clangxx } else { tc.clang };
        return Ok(DwarfCompiler {
            driver: NativeDriver::Llvm,
            binary,
            sysroot: tc.sysroot,
        });
    }
    if let Ok(binary) = find_zig_binary(context_what) {
        return Ok(DwarfCompiler {
            driver: NativeDriver::Zig,
            binary,
            sysroot: None,
        });
    }
    Err(llvm.unwrap_err())
}

pub(crate) fn compile_native_with_dwarf(
    compiler: &DwarfCompiler,
    crate_dir: &Path,
    obj: &NativeObjectConfig,
    top_c_flags: &[String],
    top_cxx_flags: &[String],
    maps: &[String],
) -> Result<Vec<u8>> {
    let tmp = tempfile::Builder::new()
        .prefix("rust_obj2lean_dwarf_")
        .tempdir()?;
    let out = tmp.path().join(format!("{}.o", obj.name));
    let is_cpp = obj.is_cpp();
    let mut args: Vec<String> = Vec::new();
    if compiler.driver == NativeDriver::Zig {
        args.push(if is_cpp { "c++" } else { "cc" }.to_string());
    }
    args.extend(NATIVE_CFLAGS.iter().map(|s| (*s).to_string()));
    if is_cpp {
        args.extend(NATIVE_CXX_EXTRA_FLAGS.iter().map(|s| (*s).to_string()));
    }
    if let Some(sysroot) = &compiler.sysroot {
        args.push(format!("--sysroot={}", sysroot.display()));
        if is_cpp {
            let cxx_inc = sysroot.join("include/c++/v1");
            if cxx_inc.is_dir() {
                args.push("-isystem".to_string());
                args.push(cxx_inc.display().to_string());
            }
        }
    }
    args.extend(top_c_flags.iter().cloned());
    if is_cpp {
        args.extend(top_cxx_flags.iter().cloned());
    }
    args.push("-g2".to_string());
    args.extend(maps.iter().cloned());
    args.extend(debug_prefix_map_flags(&[(tmp.path(), "/build")]));
    args.extend(obj.c_flags.iter().cloned());
    if is_cpp {
        args.extend(obj.cxx_flags.iter().cloned());
    }
    args.extend(
        obj.include_dirs
            .iter()
            .map(|d| format!("-I{}", d.display())),
    );
    args.extend(obj.defines.iter().map(|d| format!("-D{d}")));
    args.extend([
        "-c".to_string(),
        obj.source.display().to_string(),
        "-o".to_string(),
        out.to_string_lossy().into_owned(),
    ]);
    let res = Command::new(&compiler.binary)
        .args(&args)
        .current_dir(crate_dir)
        .output()
        .with_context(|| format!("failed to spawn `{}`", compiler.binary.display()))?;
    if !res.status.success() {
        bail!(
            "DWARF compile of `{}` failed: {}",
            obj.name,
            String::from_utf8_lossy(&res.stderr)
        );
    }
    Ok(std::fs::read(&out)?)
}

fn native_sources(cfg: &ExportConfig) -> Vec<NativeObjectConfig> {
    let mut out: Vec<NativeObjectConfig> = cfg.native_objects.clone();
    let mut used: BTreeSet<String> = out.iter().map(|n| n.name.clone()).collect();
    for (sources, is_cxx) in [(&cfg.c_sources, None), (&cfg.cxx_sources, Some(true))] {
        for src in sources {
            let Ok(base) = c_stem_ident(src) else {
                continue;
            };
            let mut name = base.clone();
            let mut idx = 2usize;
            while !used.insert(name.clone()) {
                name = format!("{base}_{idx}");
                idx += 1;
            }
            out.push(NativeObjectConfig {
                name,
                source: src.clone(),
                include_dirs: Vec::new(),
                defines: Vec::new(),
                c_flags: Vec::new(),
                cxx_flags: Vec::new(),
                is_cxx,
            });
        }
    }
    out
}

/// Load one `translation.toml`, build its objects, and collect DWARF struct/union/class layouts.
fn config_layouts(config: &Path) -> Result<BTreeMap<String, DwarfTypeLayout>> {
    let root = repo_root();
    let path = resolve_cli_existing_or_repo_path(&root, config);
    let cfg = load_configs(&[path], &root, None)?
        .into_iter()
        .next()
        .context("no config loaded")?;
    let mut tc = Toolchain::new(root.clone())?;
    let ex =
        extract(&cfg, &mut tc).with_context(|| format!("cannot build `{}`", cfg.config_rel))?;
    let mut layouts = BTreeMap::new();
    for o in &ex.objects {
        if let Ok(dw) = read_elf_dwarf(&o.elf_bytes) {
            for (k, v) in dw.layouts {
                layouts.entry(k).or_insert(v);
            }
        }
    }
    let sources = native_sources(&cfg);
    if !sources.is_empty() {
        let preferred = cfg
            .native_compiler
            .as_ref()
            .and_then(|nc| nc.resolved_driver().ok());
        let sysroot = cfg
            .native_compiler
            .as_ref()
            .and_then(|nc| nc.sysroot.as_deref());
        let maps = debug_prefix_map_flags(&[(&root, "/repo"), (&cfg.crate_dir, "/src")]);
        let mut c_compiler: Option<Option<DwarfCompiler>> = None;
        let mut cxx_compiler: Option<Option<DwarfCompiler>> = None;
        for src in &sources {
            let is_cpp = src.is_cpp();
            let slot = if is_cpp {
                &mut cxx_compiler
            } else {
                &mut c_compiler
            };
            let compiler = slot.get_or_insert_with(|| {
                resolve_dwarf_compiler(preferred, sysroot, is_cpp, "layout").ok()
            });
            let Some(compiler) = compiler.as_ref() else {
                continue;
            };
            if let Ok(elf) = compile_native_with_dwarf(
                compiler,
                &cfg.crate_dir,
                src,
                &cfg.c_flags,
                &cfg.cxx_flags,
                &maps,
            ) && let Ok(dw) = read_elf_dwarf(&elf)
            {
                for (k, v) in dw.layouts {
                    layouts.entry(k).or_insert(v);
                }
            }
        }
    }
    Ok(layouts)
}

#[derive(Parser, Debug)]
#[command(
    name = "rust-obj2lean layout",
    about = "Print DWARF struct/union layouts",
    after_help = "Examples:\n  tools/target/release/rust-obj2lean layout Implementation/my_lib/translation.toml\n  tools/target/release/rust-obj2lean layout Examples/Generated/MyLibIndex.json Widget --lean"
)]
struct LayoutArgs {
    /// A relocatable `.o` with DWARF, a `*Index.json`, or a `translation.toml`.
    input: PathBuf,
    /// Only types whose name, tag or typedef contains this (exact matches win).
    filter: Option<String>,
    /// Print only the Lean `abbrev` definitions.
    #[arg(long)]
    lean: bool,
}

fn load_layouts(input: &Path) -> Result<BTreeMap<String, DwarfTypeLayout>> {
    let ext = input.extension().and_then(|e| e.to_str()).unwrap_or("");
    match ext {
        "json" => {
            let text = std::fs::read_to_string(input)?;
            let idx: crate::untrusted_index::TargetSymbolIndex = serde_json::from_str(&text)
                .with_context(|| format!("{} is not a *Index.json", input.display()))?;
            Ok(idx
                .dwarf_types
                .into_iter()
                .map(|l| (l.name.clone(), l))
                .collect())
        }
        "toml" => config_layouts(input),
        _ => Ok(read_elf_dwarf(&std::fs::read(input)?)?.layouts),
    }
}

/// Layouts selected by `filter` (all if `None`; exact name/tag/typedef matches beat substrings).
pub fn select_layouts<'a>(
    layouts: &'a BTreeMap<String, DwarfTypeLayout>,
    filter: Option<&str>,
) -> Vec<&'a DwarfTypeLayout> {
    let Some(f) = filter else {
        return layouts.values().collect();
    };
    let names = |l: &'a DwarfTypeLayout| {
        let tag = l.name.split_once(' ').map_or(l.name.as_str(), |(_, t)| t);
        std::iter::once(l.name.as_str())
            .chain([tag])
            .chain(l.typedefs.iter().map(String::as_str))
    };
    let exact: Vec<_> = layouts
        .values()
        .filter(|l| names(l).any(|n| n == f))
        .collect();
    if !exact.is_empty() {
        return exact;
    }
    layouts
        .values()
        .filter(|l| names(l).any(|n| n.contains(f)))
        .collect()
}

/// Human-readable layout table of `l`.
pub fn render_layout_table(l: &DwarfTypeLayout) -> String {
    let mut s = String::new();
    let td = if l.typedefs.is_empty() {
        String::new()
    } else {
        format!(" (typedef {})", l.typedefs.join(", "))
    };
    let _ = writeln!(
        s,
        "{}{td}: size {:#x} ({}), align {}  [{}:{}]",
        l.name, l.byte_size, l.byte_size, l.alignment, l.decl_file, l.decl_line
    );
    for m in &l.members {
        let bits = match (m.bit_offset, m.bit_size) {
            (Some(o), Some(n)) => format!(" bits {o}..{}", o + n),
            _ => String::new(),
        };
        let name = if m.name.is_empty() { "<anon>" } else { &m.name };
        let _ = writeln!(
            s,
            "  +{:#06x} {:>4}  {name}{bits} : {}",
            m.byte_offset, m.byte_size, m.c_type
        );
    }
    s
}

fn lean_ident(s: &str) -> String {
    let mut out: String = s
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if let Some(c) = out.get(0..1) {
        let up = c.to_ascii_uppercase();
        out.replace_range(0..1, &up);
    }
    out
}

fn lean_members(
    layouts: &BTreeMap<String, DwarfTypeLayout>,
    l: &DwarfTypeLayout,
    base: u64,
    prefix: &str,
    depth: usize,
    out: &mut String,
) {
    for m in &l.members {
        let off = base + m.byte_offset;
        // Anonymous members are accessed through the parent: flatten without a name component.
        let name = if m.name.is_empty() {
            prefix.to_string()
        } else if prefix.is_empty() {
            lean_ident(&m.name)
        } else {
            format!("{prefix}_{}", lean_ident(&m.name))
        };
        if !m.name.is_empty() {
            let bits = match (m.bit_offset, m.bit_size) {
                (Some(o), Some(n)) => format!(", bits {o}..{} of the containing bytes", o + n),
                _ => String::new(),
            };
            let _ = writeln!(
                out,
                "abbrev off{name} : Nat := {off:#x}  -- {} ({} B{bits})",
                m.c_type, m.byte_size
            );
        }
        if let Some(agg) = m.aggregate.as_ref().and_then(|a| layouts.get(a))
            && depth < 4
        {
            lean_members(layouts, agg, off, &name, depth + 1, out);
        }
    }
}

/// Lean offset definitions of `l` in `namespace <Type>Layout`.
pub fn render_layout_lean(
    layouts: &BTreeMap<String, DwarfTypeLayout>,
    l: &DwarfTypeLayout,
) -> String {
    let tag = l.typedefs.first().cloned().unwrap_or_else(|| {
        l.name
            .split_once(' ')
            .map_or(l.name.clone(), |(_, t)| t.to_string())
    });
    let ns = format!("{}Layout", lean_ident(&tag));
    let mut s = format!(
        "-- DWARF layout of `{}` ({}:{})\nnamespace {ns}\n",
        l.name, l.decl_file, l.decl_line
    );
    let _ = writeln!(s, "abbrev size : Nat := {:#x}", l.byte_size);
    lean_members(layouts, l, 0, "", 0, &mut s);
    let _ = writeln!(s, "end {ns}");
    s
}

/// `rust-obj2lean layout ...`.
pub fn run_layout_cli(args: &[String]) -> ExitCode {
    let a = match LayoutArgs::try_parse_from(
        std::iter::once("layout".to_string()).chain(args.iter().cloned()),
    ) {
        Ok(a) => a,
        Err(e) => {
            let _ = e.print();
            return if e.use_stderr() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }
    };
    let res = (|| -> Result<()> {
        let layouts = load_layouts(&a.input)?;
        let sel = select_layouts(&layouts, a.filter.as_deref());
        if sel.is_empty() {
            bail!(
                "no DWARF layout matches (input has {} layouts)",
                layouts.len()
            );
        }
        for l in sel {
            if !a.lean {
                println!("{}", render_layout_table(l));
            }
            println!("{}", render_layout_lean(&layouts, l));
        }
        Ok(())
    })();
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}
