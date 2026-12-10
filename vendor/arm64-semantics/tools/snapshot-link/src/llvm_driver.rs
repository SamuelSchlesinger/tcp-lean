// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Standard LLVM (`clang` / `clang++` + `ld.lld` + Rust `1.98.1` `self-contained` musl) driver
//! for `snapshot-link` (`[OUTSIDE TCB]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]`. Compiles C/C++ `main` drivers, assembles generated stub
//!   objects, and stages the SHA-256-verified musl C runtime + `compiler_builtins` from the
//!   pinned Rust `1.98.1` sysroot without invoking `zig`. Nothing it produces is trusted:
//!   `Arm64.Process.ElfImage.parse` and Lean proofs verify the resulting static ELF bytes.
//! - **Purpose:**
//!   - [`ConfigDriverHint`] and [`select_driver`]: pick between the standard LLVM driver and the
//!     legacy Zig driver based on `--native-driver` / `--llvm`, `--main-cxx`, and the loaded
//!     `--config` `[native_compiler]` sections, keeping existing Zig invocations unchanged.
//!   - [`LlvmLinkTools`] and [`LldBin`]: resolve `clang`, `clang++`, `llvm-objcopy`, `ld.lld`
//!     (falling back to bundled `rust-lld`), and the verified Rust `1.98.1` `self-contained/`
//!     musl runtime without touching `zig`.
//!   - [`compile_main_c_or_cxx`] and [`assemble_s`]: compile `--main-c` / `--main-cxx` (or the
//!     default trivial `main`) and assemble `.s` stubs with `clang` / `clang++`.
//!   - [`stage_self_contained_runtime`]: stage `crt1.o`, `crti.o`, `crtbegin.o`, `libc.a`,
//!     `compiler_builtins.a` (plus optional `libunwind.a`), `crtend.o`, and `crtn.o` from Rust
//!     `1.98.1`'s pinned `self-contained/` directory and target `libcompiler_builtins-*.rlib`.
//!
//! # Key Types & Functions
//! - [`ConfigDriverHint`], [`select_driver`], [`LldBin`], [`LlvmLinkTools`],
//!   [`build_compile_args`], [`compile_main_c_or_cxx`], [`assemble_s`],
//!   [`stage_self_contained_runtime`].
//!
//! # When to Read This File
//! - Read this file for how `snapshot-link` compiles, assembles, and stages musl runtime inputs
//!   under the standard LLVM driver.

use crate::link::{run_cmd, sha256, tool};
use crate::std_profile::{SELF_CONTAINED_CHECKSUMS, StdToolchain};
use crate::stock_std::InputNotes;
use crate::{Cli, NativeDriverArg};
use anyhow::{Context, Result, ensure};
use rust_obj2lean::untrusted_driver::config::{
    ExportConfig, NATIVE_CFLAGS, NATIVE_CXX_EXTRA_FLAGS, NativeDriver, resolve_path_from,
};
use rust_obj2lean::untrusted_driver::{self, LlvmToolchain};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Driver hints gathered from the `[native_compiler]` sections of loaded `--config` files.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConfigDriverHint {
    /// True if any loaded config resolves `[native_compiler]` to `NativeDriver::Llvm`.
    pub wants_llvm: bool,
    /// Optional pinned LLVM version from `[native_compiler].llvm_version`.
    pub llvm_version: Option<String>,
    /// Optional resolved sysroot path from `[native_compiler].sysroot`.
    pub sysroot: Option<PathBuf>,
}

impl ConfigDriverHint {
    /// Record any LLVM driver settings from `cfg`'s `[native_compiler]` section.
    pub fn record(&mut self, cfg: &ExportConfig) -> Result<()> {
        let Some(nc) = &cfg.native_compiler else {
            return Ok(());
        };
        if nc.resolved_driver()? != NativeDriver::Llvm {
            return Ok(());
        }
        self.wants_llvm = true;
        if let Some(ver) = &nc.llvm_version {
            if let Some(prev) = &self.llvm_version {
                ensure!(
                    prev == ver,
                    "conflicting `[native_compiler].llvm_version` across --config files: `{prev}` vs `{ver}`"
                );
            } else {
                self.llvm_version = Some(ver.clone());
            }
        }
        if let Some(sr) = &nc.sysroot {
            let resolved = resolve_path_from(&cfg.crate_dir, sr);
            if let Some(prev) = &self.sysroot {
                ensure!(
                    prev == &resolved,
                    "conflicting `[native_compiler].sysroot` across --config files: `{}` vs `{}`",
                    prev.display(),
                    resolved.display()
                );
            } else {
                self.sysroot = Some(resolved);
            }
        }
        Ok(())
    }
}

/// Resolve the active native compiler and C runtime driver for `cli` and `hint`.
///
/// Precedence:
/// 1. Explicit `--native-driver <llvm|zig>` or `--llvm` on the CLI (`--native-driver zig` rejects
///    `--main-cxx`).
/// 2. `--main-cxx` or any `--config` with `[native_compiler]` resolved to `driver = "llvm"`
///    automatically selects `Llvm`.
/// 3. Otherwise defaults to `Zig` for backwards compatibility with existing fixtures.
pub fn select_driver(cli: &Cli, hint: &ConfigDriverHint) -> Result<NativeDriverArg> {
    match cli.explicit_native_driver() {
        Some(NativeDriverArg::Llvm) => Ok(NativeDriverArg::Llvm),
        Some(NativeDriverArg::Zig) => {
            ensure!(
                cli.main_cxx.is_none(),
                "--main-cxx requires the LLVM driver (--native-driver llvm or --llvm)"
            );
            Ok(NativeDriverArg::Zig)
        }
        None => {
            if cli.main_cxx.is_some() || hint.wants_llvm {
                Ok(NativeDriverArg::Llvm)
            } else {
                Ok(NativeDriverArg::Zig)
            }
        }
    }
}

/// Linker invocation handle supporting both standalone `ld.lld` and bundled `rust-lld`.
#[derive(Clone, Debug)]
pub struct LldBin {
    pub bin: PathBuf,
    pub prefix_args: Vec<String>,
}

impl LldBin {
    pub fn from_path(bin: PathBuf) -> Self {
        Self {
            bin,
            prefix_args: Vec::new(),
        }
    }

    /// Resolve `ld.lld` via `$LLD`, `PATH`, sibling of `clang`, or bundled `rust-lld`.
    pub fn resolve(llvm: &LlvmToolchain, std_tc: &StdToolchain) -> Result<Self> {
        if std::env::var_os("LLD").is_some_and(|v| !v.is_empty()) {
            return Ok(Self::from_path(tool("LLD", "ld.lld")?));
        }
        if let Ok(p) = tool("LLD", "ld.lld") {
            return Ok(Self::from_path(p));
        }
        if let Some(p) = &llvm.lld {
            return Ok(Self::from_path(p.clone()));
        }
        Ok(Self {
            bin: std_tc.lld.bin.clone(),
            prefix_args: std_tc.lld.prefix_args.clone(),
        })
    }

    pub fn command(&self) -> Command {
        let mut c = Command::new(&self.bin);
        c.args(&self.prefix_args);
        c
    }

    pub fn version(&self) -> Result<String> {
        let mut c = self.command();
        c.arg("--version");
        let s = run_cmd(&mut c)?;
        Ok(s.lines().next().unwrap_or("").trim().to_string())
    }
}

/// Resolved LLVM compiler, linker, objcopy, and verified Rust `1.98.1` `self-contained` musl
/// toolchain (zero `zig` dependency).
#[derive(Clone, Debug)]
pub struct LlvmLinkTools {
    pub llvm: LlvmToolchain,
    pub std_tc: StdToolchain,
    pub objcopy: PathBuf,
    pub lld: LldBin,
}

impl LlvmLinkTools {
    /// Resolve `clang`/`clang++`, Rust `1.98.1` `self-contained/` musl, `llvm-objcopy`, and
    /// `ld.lld` (or `rust-lld`).
    pub fn resolve(hint: &ConfigDriverHint, self_contained_dir: Option<&Path>) -> Result<Self> {
        let llvm = untrusted_driver::resolve_llvm(
            hint.llvm_version.as_deref(),
            hint.sysroot.as_deref(),
            "snapshot-link",
        )?;
        let std_tc = StdToolchain::resolve_self_contained(self_contained_dir)?;
        let objcopy = if std::env::var_os("LLVM_OBJCOPY").is_some_and(|v| !v.is_empty()) {
            tool("LLVM_OBJCOPY", "llvm-objcopy")?
        } else if let Ok(p) = tool("LLVM_OBJCOPY", "llvm-objcopy") {
            p
        } else if let Some(p) = &llvm.llvm_objcopy {
            p.clone()
        } else {
            std_tc.resolve_objcopy()?
        };
        let lld = LldBin::resolve(&llvm, &std_tc)?;
        Ok(Self {
            llvm,
            std_tc,
            objcopy,
            lld,
        })
    }
}

/// Build the compiler binary path and argument list to compile `src_name` to `out_name` under
/// `llvm` (C when `is_cxx == false`, C++ when `is_cxx == true`).
pub fn build_compile_args(
    llvm: &LlvmToolchain,
    is_cxx: bool,
    src_name: &str,
    out_name: &str,
) -> (PathBuf, Vec<String>) {
    let compiler = if is_cxx {
        llvm.clangxx.clone()
    } else {
        llvm.clang.clone()
    };
    let mut args: Vec<String> = NATIVE_CFLAGS.iter().map(|s| (*s).to_string()).collect();
    if is_cxx {
        args.extend(NATIVE_CXX_EXTRA_FLAGS.iter().map(|s| (*s).to_string()));
    }
    if let Some(sysroot) = &llvm.sysroot {
        args.push(format!("--sysroot={}", sysroot.display()));
        if is_cxx {
            let cxx_inc = sysroot.join("include/c++/v1");
            if cxx_inc.is_dir() {
                args.push("-isystem".into());
                args.push(cxx_inc.display().to_string());
            }
        }
    }
    args.extend([
        "-c".into(),
        src_name.into(),
        "-o".into(),
        out_name.into(),
    ]);
    (compiler, args)
}

fn resolve_main_source(repo_root: &Path, p: &Path) -> PathBuf {
    let joined = repo_root.join(p);
    if joined.is_file() {
        joined
    } else {
        p.to_path_buf()
    }
}

/// Compile `--main-c`, `--main-cxx`, or a trivial default C `main` into `work/main.o` using
/// `clang` or `clang++` (relative paths in `work` for deterministic output).
pub fn compile_main_c_or_cxx(
    llvm: &LlvmToolchain,
    cli: &Cli,
    repo_root: &Path,
    work: &Path,
) -> Result<PathBuf> {
    let (is_cxx, src_name) = if let Some(cxx_path) = &cli.main_cxx {
        let src = resolve_main_source(repo_root, cxx_path);
        std::fs::copy(&src, work.join("main.cc"))
            .with_context(|| format!("cannot copy --main-cxx {}", src.display()))?;
        (true, "main.cc")
    } else {
        let main_c = work.join("main.c");
        match &cli.main_c {
            Some(c_path) => {
                let src = resolve_main_source(repo_root, c_path);
                std::fs::copy(&src, &main_c)
                    .with_context(|| format!("cannot copy --main-c {}", src.display()))?;
            }
            None => std::fs::write(&main_c, "int main(void) {\n  return 0;\n}\n")?,
        }
        (false, "main.c")
    };
    let (compiler, args) = build_compile_args(llvm, is_cxx, src_name, "main.o");
    run_cmd(Command::new(&compiler).current_dir(work).args(&args))?;
    Ok(work.join("main.o"))
}

/// Assemble an AArch64 assembly file `src_name` in `dir` to `out_name` using `clang`.
pub fn assemble_s(llvm: &LlvmToolchain, dir: &Path, src_name: &str, out_name: &str) -> Result<()> {
    run_cmd(Command::new(&llvm.clang).current_dir(dir).args([
        "-target",
        "aarch64-linux-musl",
        "-g0",
        "-c",
        src_name,
        "-o",
        out_name,
    ]))?;
    Ok(())
}

/// Stage the SHA-256-verified Rust `1.98.1` musl `self-contained/` C runtime (`crt1.o`, `crti.o`,
/// `crtbegin.o`, `libc.a`, `crtend.o`, `crtn.o`, plus `libunwind.a` when `include_unwind` is true)
/// and `compiler_builtins.a` (from `libcompiler_builtins-*.rlib`) into `work/self-contained/`.
///
/// Returns `(startup objects, archives, trailing objects, input notes)`.
#[allow(clippy::type_complexity)]
pub fn stage_self_contained_runtime(
    std_tc: &StdToolchain,
    objcopy: &Path,
    work: &Path,
    include_unwind: bool,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>, Vec<PathBuf>, InputNotes)> {
    let sc_dir = work.join("self-contained");
    std::fs::create_dir_all(&sc_dir)?;
    let mut notes = InputNotes::new();
    let mut copied: HashMap<&'static str, PathBuf> = HashMap::new();
    for &(file, pinned) in SELF_CONTAINED_CHECKSUMS {
        let src = std_tc.self_contained.join(file);
        let bytes = std::fs::read(&src)
            .with_context(|| format!("missing self-contained runtime input {}", src.display()))?;
        let got = sha256(&bytes);
        ensure!(
            got == pinned,
            "SHA-256 mismatch for self-contained {}: expected {pinned}, got {got}",
            src.display()
        );
        if file == "libunwind.a" && !include_unwind {
            continue;
        }
        let dst = sc_dir.join(file);
        std::fs::write(&dst, &bytes)?;
        notes.insert(
            dst.clone(),
            serde_json::json!({"kind": "selfContained", "pinnedSha256": pinned}),
        );
        copied.insert(file, dst);
    }
    let builtins_rlib = std_tc.compiler_builtins_rlib()?;
    let builtins_a = StdToolchain::stage_compiler_builtins_archive(
        &builtins_rlib,
        objcopy,
        &sc_dir.join("compiler_builtins.a"),
    )?;
    notes.insert(
        builtins_a.clone(),
        serde_json::json!({"kind": "compilerBuiltins"}),
    );

    let sc = |f: &str| copied[f].clone();
    let pre = vec![sc("crt1.o"), sc("crti.o"), sc("crtbegin.o")];
    let mut libs = vec![sc("libc.a"), builtins_a];
    if include_unwind {
        libs.push(sc("libunwind.a"));
    }
    let post = vec![sc("crtend.o"), sc("crtn.o")];
    Ok((pre, libs, post, notes))
}
