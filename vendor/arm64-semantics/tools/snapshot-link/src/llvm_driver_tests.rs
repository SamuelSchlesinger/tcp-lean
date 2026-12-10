// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit and end-to-end tests for standard LLVM driver mode (`clang`/`clang++` + `ld.lld` + Rust
//! `1.98.1` `self-contained` musl, zero `zig`) (`[TEST ONLY]`).

use crate::llvm_driver::{ConfigDriverHint, build_compile_args, select_driver};
use crate::std_profile::StdToolchain;
use crate::{Cli, NativeDriverArg, link, stock, verify};
use clap::Parser;
use object::{Architecture, BinaryFormat, Object, ObjectKind, ObjectSymbol};
use rust_obj2lean::untrusted_driver::{
    self, LlvmToolchain,
    config::{NATIVE_CFLAGS, NATIVE_CXX_EXTRA_FLAGS},
};
use std::path::{Path, PathBuf};
use std::process::Command;

fn tempdir(prefix: &str) -> tempfile::TempDir {
    if let Some(ctd) = std::env::var_os("CARGO_TARGET_DIR").filter(|v| !v.is_empty()) {
        let base = PathBuf::from(ctd).join("test-scratch");
        std::fs::create_dir_all(&base).unwrap();
        return tempfile::Builder::new()
            .prefix(prefix)
            .tempdir_in(base)
            .unwrap();
    }
    tempfile::Builder::new().prefix(prefix).tempdir().unwrap()
}

#[test]
fn cli_parses_native_driver_llvm_and_main_cxx() {
    let cli = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--native-driver",
        "llvm",
        "--config",
        "translation.toml",
        "--main-cxx",
        "driver.cc",
        "--out-dir",
        "out",
    ])
    .expect("should parse --native-driver llvm --main-cxx");
    assert_eq!(cli.native_driver, Some(NativeDriverArg::Llvm));
    assert!(!cli.llvm);
    assert_eq!(cli.explicit_native_driver(), Some(NativeDriverArg::Llvm));
    assert_eq!(cli.main_cxx, Some(PathBuf::from("driver.cc")));
    assert_eq!(cli.main_c, None);
    assert_eq!(cli.main_rust, None);

    let shorthand = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--llvm",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .expect("should parse --llvm shorthand");
    assert!(shorthand.llvm);
    assert_eq!(
        shorthand.explicit_native_driver(),
        Some(NativeDriverArg::Llvm)
    );

    // Conflicting driver flags and conflicting main sources are rejected by clap.
    assert!(
        Cli::try_parse_from([
            "snapshot-link",
            "--llvm",
            "--native-driver",
            "zig",
            "--config",
            "t.toml",
            "--out-dir",
            "out",
        ])
        .is_err()
    );
    assert!(
        Cli::try_parse_from([
            "snapshot-link",
            "--main-c",
            "a.c",
            "--main-cxx",
            "b.cc",
            "--config",
            "t.toml",
            "--out-dir",
            "out",
        ])
        .is_err()
    );
    assert!(
        Cli::try_parse_from([
            "snapshot-link",
            "--main-rust",
            "Cargo.toml",
            "--main-cxx",
            "b.cc",
            "--config",
            "t.toml",
            "--out-dir",
            "out",
        ])
        .is_err()
    );
}

#[test]
fn driver_selection_preserves_zig_default_and_auto_selects_llvm() {
    let default_cli = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--config",
        "t.toml",
        "--out-dir",
        "out",
    ]);
    let no_hint = ConfigDriverHint::default();
    let llvm_hint = ConfigDriverHint {
        wants_llvm: true,
        llvm_version: None,
        sysroot: None,
    };

    // Default without hints stays Zig for backwards compatibility.
    assert_eq!(
        select_driver(&default_cli, &no_hint).unwrap(),
        NativeDriverArg::Zig
    );
    // Config `[native_compiler] driver = "llvm"` auto-selects LLVM.
    assert_eq!(
        select_driver(&default_cli, &llvm_hint).unwrap(),
        NativeDriverArg::Llvm
    );
    // `--main-cxx` auto-selects LLVM even without a config hint.
    let cxx_cli = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--config",
        "t.toml",
        "--main-cxx",
        "main.cc",
        "--out-dir",
        "out",
    ]);
    assert_eq!(
        select_driver(&cxx_cli, &no_hint).unwrap(),
        NativeDriverArg::Llvm
    );
    // Explicit `--native-driver zig` rejects `--main-cxx`.
    let zig_cxx_cli = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--native-driver",
        "zig",
        "--config",
        "t.toml",
        "--main-cxx",
        "main.cc",
        "--out-dir",
        "out",
    ]);
    let err = select_driver(&zig_cxx_cli, &no_hint).unwrap_err();
    assert!(format!("{err:#}").contains("--main-cxx"), "{err:#}");

    // Explicit `--native-driver zig` overrides a config LLVM hint for plain C.
    let zig_cli = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--native-driver",
        "zig",
        "--config",
        "t.toml",
        "--out-dir",
        "out",
    ]);
    assert_eq!(
        select_driver(&zig_cli, &llvm_hint).unwrap(),
        NativeDriverArg::Zig
    );
}

#[test]
fn build_compile_args_matches_c_and_cxx_flags_with_optional_sysroot() {
    let dir = tempdir("snap_llvm_args_");
    let sysroot_with_cxx = dir.path().join("sysroot_cxx");
    let cxx_inc = sysroot_with_cxx.join("include/c++/v1");
    std::fs::create_dir_all(&cxx_inc).unwrap();

    let fake_llvm = LlvmToolchain {
        clang: PathBuf::from("/opt/llvm/bin/clang"),
        clangxx: PathBuf::from("/opt/llvm/bin/clang++"),
        lld: Some(PathBuf::from("/opt/llvm/bin/ld.lld")),
        llvm_ar: None,
        llvm_ranlib: None,
        llvm_objcopy: None,
        version: "22.1.8".into(),
        sysroot: Some(sysroot_with_cxx.clone()),
    };

    let (cc, c_args) = build_compile_args(&fake_llvm, false, "main.c", "main.o");
    assert_eq!(cc, PathBuf::from("/opt/llvm/bin/clang"));
    for flag in NATIVE_CFLAGS {
        assert!(c_args.iter().any(|a| a == flag), "missing C flag {flag}");
    }
    assert!(
        !c_args.iter().any(|a| a == "-std=c++17"),
        "C compile must not pass C++ flags"
    );
    assert!(
        c_args
            .iter()
            .any(|a| a == &format!("--sysroot={}", sysroot_with_cxx.display()))
    );
    assert!(
        !c_args.iter().any(|a| a == "-isystem"),
        "C compile must not pass C++ -isystem"
    );
    assert_eq!(
        &c_args[c_args.len() - 4..],
        &["-c", "main.c", "-o", "main.o"]
    );

    let (cxx, cxx_args) = build_compile_args(&fake_llvm, true, "main.cc", "main.o");
    assert_eq!(cxx, PathBuf::from("/opt/llvm/bin/clang++"));
    for flag in NATIVE_CFLAGS.iter().chain(NATIVE_CXX_EXTRA_FLAGS.iter()) {
        assert!(
            cxx_args.iter().any(|a| a == flag),
            "missing C++ flag {flag}"
        );
    }
    assert!(
        cxx_args
            .iter()
            .any(|a| a == &format!("--sysroot={}", sysroot_with_cxx.display()))
    );
    let isys_pos = cxx_args
        .iter()
        .position(|a| a == "-isystem")
        .expect("C++ compile with include/c++/v1 must pass -isystem");
    assert_eq!(cxx_args[isys_pos + 1], cxx_inc.display().to_string());
    assert_eq!(
        &cxx_args[cxx_args.len() - 4..],
        &["-c", "main.cc", "-o", "main.o"]
    );

    // Without `include/c++/v1` in the sysroot, `-isystem` is omitted.
    let sysroot_c_only = dir.path().join("sysroot_c");
    std::fs::create_dir_all(&sysroot_c_only).unwrap();
    let mut llvm_c_only = fake_llvm;
    llvm_c_only.sysroot = Some(sysroot_c_only);
    let (_, cxx_args_no_inc) = build_compile_args(&llvm_c_only, true, "main.cc", "main.o");
    assert!(!cxx_args_no_inc.iter().any(|a| a == "-isystem"));
}

fn llvm_and_self_contained_available(test_name: &str) -> bool {
    let ok = untrusted_driver::resolve_llvm(None, None, test_name).is_ok()
        && StdToolchain::resolve_self_contained(None).is_ok();
    if !ok {
        let required = std::env::var("REQUIRE_SNAPSHOT_LINK_TOOLS")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
        assert!(
            !required,
            "REQUIRE_SNAPSHOT_LINK_TOOLS=1 but clang/clang++ or Rust 1.98.1 self-contained musl is missing"
        );
        eprintln!("skipping {test_name}: clang/clang++ or Rust 1.98.1 self-contained musl unavailable");
    }
    ok
}

fn write_llvm_widget_repo(root: &Path) {
    std::fs::write(
        root.join("widget.c"),
        "int widget_scale(int x) { return (x * 3) + 5; }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("translation.toml"),
        "obj_name = \"widgetLib\"\n\
         title = \"Widget lib\"\n\
         [native_compiler]\n\
         driver = \"llvm\"\n\
         [[native_objects]]\n\
         name = \"widget\"\n\
         source = \"widget.c\"\n\
         c_flags = [\"-fno-builtin\"]\n\
         [[targets]]\n\
         name = \"widget\"\n\
         lean_file = \"Out.lean\"\n\
         sub_namespace = \"Widget\"\n\
         prog_name = \"widgetBin\"\n\
         title = \"Widget\"\n\
         lemma_allowlist = [\"widget_scale\"]\n",
    )
    .unwrap();
    std::fs::write(
        root.join("main.c"),
        "extern int widget_scale(int x);\nint main(void) { return widget_scale(4) - 17; }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("main.cc"),
        "extern \"C\" int widget_scale(int x);\n\
         namespace {\n\
         template <typename T>\n\
         struct Box {\n\
             T val;\n\
             T apply() const { return widget_scale(val); }\n\
         };\n\
         }\n\
         int main() {\n\
             Box<int> b{4};\n\
             return b.apply() - 17;\n\
         }\n",
    )
    .unwrap();
}

#[test]
fn stock_llvm_c_and_cxx_link_produces_static_aarch64_elf_without_zig() {
    if !llvm_and_self_contained_available(
        "stock_llvm_c_and_cxx_link_produces_static_aarch64_elf_without_zig",
    ) {
        return;
    }
    let dir = tempdir("snap_stock_llvm_");
    let root = dir.path().join("repo");
    std::fs::create_dir_all(&root).unwrap();
    write_llvm_widget_repo(&root);

    // 1. Auto-selected LLVM driver (from `[native_compiler] driver = "llvm"`) with `--main-c`.
    let out_c = dir.path().join("out_c");
    let cli_c = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation.toml",
        "--main-c",
        "main.c",
        "--out-dir",
        out_c.to_str().unwrap(),
        "--name",
        "widget_c.elf",
    ]);
    stock::run(&cli_c).expect("LLVM --stock --main-c link must succeed");
    let elf_c = std::fs::read(out_c.join("widget_c.elf")).unwrap();
    verify::check_std_elf(&elf_c).expect("LLVM C ELF must satisfy trusted static-ELF checks");
    let parsed_c = object::File::parse(elf_c.as_slice()).unwrap();
    assert_eq!(parsed_c.format(), BinaryFormat::Elf);
    assert_eq!(parsed_c.architecture(), Architecture::Aarch64);
    assert_eq!(parsed_c.kind(), ObjectKind::Executable);
    assert!(
        parsed_c.symbols().any(|s| s.name() == Ok("widget_scale")),
        "linked ELF must contain widget_scale"
    );
    let manifest_c: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out_c.join("stock-link.json")).unwrap())
            .unwrap();
    assert_eq!(manifest_c["driver"], "llvm");
    assert!(
        manifest_c["clangVersion"]
            .as_str()
            .is_some_and(|v| !v.is_empty()),
        "stock-link.json must record clangVersion: {manifest_c}"
    );
    assert!(
        manifest_c.get("zig").is_none(),
        "LLVM stock-link.json must not record zig: {manifest_c}"
    );
    assert_eq!(manifest_c["parserCheck"], "ok");
    let inputs = manifest_c["inputs"].as_array().unwrap();
    assert!(
        inputs
            .iter()
            .any(|i| i["kind"] == "selfContained" && i["path"].as_str().unwrap().ends_with("libc.a")),
        "inputs must record self-contained libc.a: {inputs:?}"
    );
    assert!(
        inputs
            .iter()
            .any(|i| i["kind"] == "compilerBuiltins"
                && i["path"].as_str().unwrap().ends_with("compiler_builtins.a")),
        "inputs must record compiler_builtins.a: {inputs:?}"
    );

    // 2. Explicit `--native-driver llvm --main-cxx` + reproducibility across two out dirs.
    let out_cxx_a = dir.path().join("out_cxx_a");
    let out_cxx_b = dir.path().join("out_cxx_b");
    for out in [&out_cxx_a, &out_cxx_b] {
        let cli_cxx = Cli::parse_from([
            "snapshot-link",
            "--stock",
            "--native-driver",
            "llvm",
            "--repo-root",
            root.to_str().unwrap(),
            "--config",
            "translation.toml",
            "--main-cxx",
            "main.cc",
            "--out-dir",
            out.to_str().unwrap(),
            "--name",
            "widget_cxx.elf",
        ]);
        stock::run(&cli_cxx).expect("LLVM --stock --main-cxx link must succeed");
    }
    let elf_a = std::fs::read(out_cxx_a.join("widget_cxx.elf")).unwrap();
    let elf_b = std::fs::read(out_cxx_b.join("widget_cxx.elf")).unwrap();
    assert_eq!(
        elf_a, elf_b,
        "LLVM --stock --main-cxx ELF must be reproducible across output directories"
    );
    verify::check_std_elf(&elf_a).expect("LLVM C++ ELF must satisfy trusted static-ELF checks");
    let json_a = std::fs::read_to_string(out_cxx_a.join("stock-link.json")).unwrap();
    let json_b = std::fs::read_to_string(out_cxx_b.join("stock-link.json")).unwrap();
    assert_eq!(
        json_a, json_b,
        "LLVM stock-link.json must be byte-for-byte reproducible"
    );
    let manifest_cxx: serde_json::Value = serde_json::from_str(&json_a).unwrap();
    assert_eq!(manifest_cxx["driver"], "llvm");
    assert_eq!(manifest_cxx["main"], "main.cc");
    assert!(manifest_cxx.get("zig").is_none());

    // 3. Subprocess check with `ZIG=/nonexistent/zig` to prove zero `zig` invocation (isolated
    //    in a child process so sibling tests that exercise Zig mode are unaffected).
    let out_nozig = dir.path().join("out_nozig");
    let test_bin = std::env::current_exe().expect("cannot locate test executable");
    let output = Command::new(test_bin)
        .env("ZIG", "/nonexistent/zig-must-not-be-invoked")
        .env("SNAPSHOT_LINK_NOZIG_ROOT", &root)
        .env("SNAPSHOT_LINK_NOZIG_OUT", &out_nozig)
        .args([
            "--exact",
            "llvm_driver_tests::stock_llvm_zero_zig_subprocess_helper",
            "--ignored",
            "--nocapture",
        ])
        .output()
        .expect("failed to execute zero-zig subprocess test");
    assert!(
        output.status.success(),
        "LLVM mode must not invoke zig:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        std::fs::read(out_nozig.join("nozig.elf")).unwrap(),
        elf_a,
        "subprocess ELF with broken ZIG must match in-process ELF"
    );
}

#[test]
#[ignore]
fn stock_llvm_zero_zig_subprocess_helper() {
    let root = std::env::var_os("SNAPSHOT_LINK_NOZIG_ROOT")
        .expect("invoked by stock_llvm_c_and_cxx_link_produces_static_aarch64_elf_without_zig");
    let out = std::env::var_os("SNAPSHOT_LINK_NOZIG_OUT")
        .expect("invoked by stock_llvm_c_and_cxx_link_produces_static_aarch64_elf_without_zig");
    assert!(
        untrusted_driver::find_zig_binary("sanity-check").is_err(),
        "$ZIG must be broken in this subprocess"
    );
    let cli = Cli::parse_from([
        "snapshot-link",
        "--stock",
        "--llvm",
        "--repo-root",
        Path::new(&root).to_str().unwrap(),
        "--config",
        "translation.toml",
        "--main-cxx",
        "main.cc",
        "--out-dir",
        Path::new(&out).to_str().unwrap(),
        "--name",
        "nozig.elf",
    ]);
    stock::run(&cli).expect("LLVM --stock --main-cxx must succeed with broken $ZIG");
}

#[test]
fn pinned_link_llvm_cxx_assembles_stubs_and_links_without_zig() {
    if !llvm_and_self_contained_available(
        "pinned_link_llvm_cxx_assembles_stubs_and_links_without_zig",
    ) {
        return;
    }
    let dir = tempdir("snap_pinned_llvm_");
    let root = dir.path().join("repo");
    std::fs::create_dir_all(&root).unwrap();
    // Library calls an extern `ext_bonus` defined in C++ `main.cc`, so `stubs.s` holds a real
    // branch stub assembled with `clang` and verified by `verify::check_images`.
    std::fs::write(
        root.join("widget.c"),
        "extern int ext_bonus(int x);\nint widget_scale(int x) { return ext_bonus(x) + 5; }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("translation.toml"),
        "obj_name = \"widgetLib\"\n\
         title = \"Widget lib\"\n\
         [native_compiler]\n\
         driver = \"llvm\"\n\
         [[native_objects]]\n\
         name = \"widget\"\n\
         source = \"widget.c\"\n\
         c_flags = [\"-fno-builtin\"]\n\
         [[externs]]\n\
         name = \"ext_bonus\"\n\
         kind = \"func\"\n\
         [[targets]]\n\
         name = \"widget\"\n\
         lean_file = \"Out.lean\"\n\
         sub_namespace = \"Widget\"\n\
         prog_name = \"widgetBin\"\n\
         title = \"Widget\"\n\
         lemma_allowlist = [\"widget_scale\"]\n",
    )
    .unwrap();
    std::fs::write(
        root.join("main.cc"),
        "extern \"C\" int widget_scale(int x);\n\
         extern \"C\" int ext_bonus(int x) { return x * 3; }\n\
         int main() { return widget_scale(4) - 17; }\n",
    )
    .unwrap();

    let out = dir.path().join("out");
    let cli = Cli::parse_from([
        "snapshot-link",
        "--llvm",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation.toml",
        "--base",
        "0x400000",
        "--stubs",
        "branch",
        "--main-cxx",
        "main.cc",
        "--out-dir",
        out.to_str().unwrap(),
        "--name",
        "pinned_cxx.elf",
    ]);
    link::run(cli).expect("pinned link with --llvm --main-cxx must succeed");

    let elf = std::fs::read(out.join("pinned_cxx.elf")).unwrap();
    let parsed = object::File::parse(elf.as_slice()).unwrap();
    assert_eq!(parsed.format(), BinaryFormat::Elf);
    assert_eq!(parsed.architecture(), Architecture::Aarch64);
    assert_eq!(parsed.kind(), ObjectKind::Executable);

    let manifest: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out.join("link.json")).unwrap()).unwrap();
    assert_eq!(manifest["driver"], "llvm");
    assert_eq!(manifest["check"]["stubWords"], 1);
    assert!(
        manifest["clangVersion"]
            .as_str()
            .is_some_and(|v| !v.is_empty()),
        "link.json must record clangVersion: {manifest}"
    );
    assert!(
        manifest["tools"].get("zig").is_none(),
        "LLVM link.json must not record zig: {manifest}"
    );
    assert!(
        manifest["tools"]["clang"]
            .as_str()
            .is_some_and(|v| !v.is_empty()),
        "LLVM link.json tools must record clang version: {manifest}"
    );
}
