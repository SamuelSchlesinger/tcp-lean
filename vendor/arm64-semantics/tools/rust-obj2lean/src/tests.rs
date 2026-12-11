// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Crate-level boundary and configuration integration tests for `rust-obj2lean`.

use std::fs;
use std::path::{Path, PathBuf};

use crate::untrusted_driver::config::{
    NATIVE_CFLAGS, NATIVE_CXX_EXTRA_FLAGS, load_config, native_cxxflags, native_cxxflags_string,
    normalize_path,
};

fn test_repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}
use crate::untrusted_driver::pipeline::{GeneratedFile, write_or_check};

#[test]
fn tcb_modules_never_reference_untrusted_submodules() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in [
        "src/trusted_common/mod.rs",
        "src/trusted_extractor/mod.rs",
        "src/trusted_extractor/extracted_obj.rs",
    ] {
        let src = fs::read_to_string(manifest.join(rel)).unwrap();
        let non_comment: String = src
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        for forbidden in [
            "untrusted_atoms",
            "untrusted_driver",
            "untrusted_dwarf",
            "untrusted_index",
        ] {
            assert!(
                !non_comment.contains(forbidden),
                "`{rel}` must not reference `{forbidden}`"
            );
        }
    }
}

#[test]
fn native_cflags_include_function_and_data_sections() {
    assert!(NATIVE_CFLAGS.contains(&"-ffunction-sections"));
    assert!(NATIVE_CFLAGS.contains(&"-fdata-sections"));
    assert!(NATIVE_CFLAGS.contains(&"-fno-common"));
}

#[test]
fn native_cxxflags_include_no_exceptions_no_rtti_and_sections() {
    assert!(NATIVE_CXX_EXTRA_FLAGS.contains(&"-fno-exceptions"));
    assert!(NATIVE_CXX_EXTRA_FLAGS.contains(&"-fno-rtti"));
    let flags = native_cxxflags();
    assert!(flags.contains(&"-fno-exceptions"));
    assert!(flags.contains(&"-fno-rtti"));
    assert!(flags.contains(&"-O2"));
    assert!(flags.contains(&"-ffunction-sections"));
    assert!(flags.contains(&"-fdata-sections"));
    let rendered = native_cxxflags_string(&["-DTEST_CXX=1".to_string()]);
    assert!(rendered.contains("-fno-exceptions"));
    assert!(rendered.contains("-fno-rtti"));
    assert!(rendered.contains("-O2"));
    assert!(rendered.contains("-DTEST_CXX=1"));
}

#[test]
fn loads_committed_case_study_translation_configs() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    for rel in [
        "CaseStudies/Zlib/Implementation/translation.toml",
        "CaseStudies/Hashbrown/Implementation/translation.toml",
    ] {
        let p = repo_root.join(rel);
        if p.is_file() {
            let cfg = load_config(&p, repo_root, None)
                .unwrap_or_else(|e| panic!("failed to load `{rel}`: {e:#}"));
            assert!(!cfg.obj_name.is_empty());
            assert!(
                cfg.atoms
                    .atoms_file
                    .to_string_lossy()
                    .ends_with("Atoms.lean")
            );
        }
    }
}

#[test]
fn write_or_check_roundtrip_and_diff_detection() {
    let tmp = tempfile::tempdir().unwrap();
    let out_path = tmp.path().join("Generated/WidgetAtoms.lean");
    let gf = GeneratedFile {
        path: out_path.clone(),
        contents: b"-- WidgetAtoms\n".to_vec(),
        text: true,
    };
    assert!(write_or_check(&gf, tmp.path(), false).unwrap());
    assert!(write_or_check(&gf, tmp.path(), true).unwrap());

    let modified = GeneratedFile {
        path: out_path,
        contents: b"-- WidgetAtoms changed\n".to_vec(),
        text: true,
    };
    assert!(!write_or_check(&modified, tmp.path(), true).unwrap());
}


#[cfg(unix)]
#[test]
fn fetch_upstream_sources_musl_rejects_corrupt_sha256() {
    use std::process::Command;

    let repo_root = test_repo_root();
    let script_src = fs::read_to_string(repo_root.join("scripts/fetch-upstream-sources.sh"))
        .expect("scripts/fetch-upstream-sources.sh must exist");
    let musl_sha = script_src
        .lines()
        .find_map(|l| {
            l.strip_prefix("MUSL_SHA256=\"")
                .and_then(|r| r.strip_suffix('"'))
        })
        .expect("MUSL_SHA256 must be pinned in scripts/fetch-upstream-sources.sh");
    assert_eq!(musl_sha.len(), 64);

    let tmp = tempfile::tempdir().unwrap();
    let fake_root = tmp.path().join("repo");
    fs::create_dir_all(fake_root.join("scripts")).unwrap();
    let fake_script = fake_root.join("scripts/fetch-upstream-sources.sh");
    fs::write(&fake_script, &script_src).unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&fake_script, fs::Permissions::from_mode(0o755)).unwrap();
    }

    // 1. Corrupt pre-cached archive is detected by SHA-256 verification and evicted.
    let cache_dir = tmp.path().join("cache");
    let archives_dir = cache_dir.join("archives");
    fs::create_dir_all(&archives_dir).unwrap();
    let cached_tar = archives_dir.join(format!("{musl_sha}-musl-1.2.5.tar.gz"));
    fs::write(&cached_tar, b"tampered-musl-1.2.5-archive").unwrap();

    let out = Command::new("bash")
        .arg(&fake_script)
        .args(["--print-env", "musl"])
        .current_dir(&fake_root)
        .env("ARM64_UPSTREAM_CACHE", &cache_dir)
        .output()
        .expect("bash must run fetch-upstream-sources.sh");
    assert!(
        !out.status.success(),
        "corrupt cached musl-1.2.5 tarball must fail verification"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("checksum mismatch"),
        "expected checksum mismatch diagnostic, got: {stderr}"
    );
    assert!(
        !cached_tar.exists(),
        "corrupt cached archive must be evicted on SHA-256 mismatch"
    );
    assert!(
        !fake_root.join("third_party/musl-1.2.5/upstream").exists(),
        "unverified archive must never be unpacked"
    );

    // 2. Corrupt downloaded archive from primary + mirror URLs is discarded without unpacking.
    if which::which("curl").is_ok() {
        let bad_src = tmp.path().join("bad-musl-1.2.5.tar.gz");
        fs::write(&bad_src, b"corrupt-download-bytes").unwrap();
        let bad_url = format!("file://{}", bad_src.display());
        let out_dl = Command::new("bash")
            .arg(&fake_script)
            .args(["--print-env", "musl"])
            .current_dir(&fake_root)
            .env("ARM64_UPSTREAM_CACHE", &cache_dir)
            .env("MUSL_URL", &bad_url)
            .env("MUSL_MIRROR_URL", &bad_url)
            .output()
            .expect("bash must run fetch-upstream-sources.sh");
        assert!(
            !out_dl.status.success(),
            "corrupt downloaded musl-1.2.5 tarball must fail verification"
        );
        let stderr_dl = String::from_utf8_lossy(&out_dl.stderr);
        assert!(
            stderr_dl.contains("checksum mismatch") || stderr_dl.contains("could not download"),
            "expected checksum/download failure diagnostic, got: {stderr_dl}"
        );
        assert!(!cached_tar.exists());
        assert!(!fake_root.join("third_party/musl-1.2.5/upstream").exists());
    }
}

#[cfg(unix)]
#[test]
fn ensure_rust_exports_cold_fetches_and_warm_forbids_subprocesses_and_writes() {
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    use std::process::Command;

    struct ReadOnlyGuard(Vec<PathBuf>);
    impl ReadOnlyGuard {
        fn set_mode_recursive(path: &Path, writable: bool) {
            let Ok(meta) = fs::symlink_metadata(path) else {
                return;
            };
            if meta.file_type().is_symlink() {
                return;
            }
            if writable && meta.is_dir() {
                let mut mode = meta.permissions().mode();
                mode |= 0o700;
                let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
            }
            if meta.is_dir()
                && let Ok(entries) = fs::read_dir(path)
            {
                for entry in entries.flatten() {
                    Self::set_mode_recursive(&entry.path(), writable);
                }
            }
            let mut mode = meta.permissions().mode();
            if writable {
                mode |= if meta.is_dir() { 0o700 } else { 0o600 };
            } else {
                mode &= !0o222;
            }
            let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
        }

        fn lock(paths: Vec<PathBuf>, verify_unwritable_dir: &Path) -> Self {
            assert!(
                verify_unwritable_dir.is_dir(),
                "ReadOnlyGuard target `{}` must be an existing directory before write probe",
                verify_unwritable_dir.display()
            );
            for p in &paths {
                Self::set_mode_recursive(p, false);
            }
            let guard = Self(paths);
            assert!(
                fs::write(verify_unwritable_dir.join(".ro_probe"), b"x").is_err(),
                "ReadOnlyGuard must deny writes into `{}` (chmod is vacuous when running as root)",
                verify_unwritable_dir.display()
            );
            guard
        }
    }
    impl Drop for ReadOnlyGuard {
        fn drop(&mut self) {
            for p in &self.0 {
                Self::set_mode_recursive(p, true);
            }
        }
    }

    fn write_exec(path: &Path, body: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, body).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn read_count(path: &Path) -> usize {
        fs::read_to_string(path)
            .ok()
            .map(|s| s.lines().filter(|l| !l.trim().is_empty()).count())
            .unwrap_or(0)
    }

    let in_ci = std::env::var("CI")
        .map(|v| !v.is_empty() && v != "0" && v != "false")
        .unwrap_or(false);
    let repo_root = test_repo_root();
    let lean_prefix_out = Command::new("lean")
        .arg("--print-prefix")
        .current_dir(&repo_root)
        .output();
    let Ok(lean_prefix_out) = lean_prefix_out else {
        assert!(
            !in_ci,
            "CI is set, so `lean` must be on PATH for LakeExports warm sandbox test"
        );
        eprintln!("skipping LakeExports warm sandbox test: `lean` not on PATH");
        return;
    };
    if !lean_prefix_out.status.success() {
        assert!(
            !in_ci,
            "CI is set, so `lean --print-prefix` must succeed for LakeExports warm sandbox test"
        );
        eprintln!("skipping LakeExports warm sandbox test: `lean --print-prefix` failed");
        return;
    }
    let lean_prefix = PathBuf::from(String::from_utf8_lossy(&lean_prefix_out.stdout).trim());
    let lean_bin_dir = lean_prefix.join("bin");
    let lake_bin = lean_bin_dir.join("lake");
    if !lake_bin.is_file() {
        assert!(
            !in_ci,
            "CI is set, so `{}` must exist for LakeExports warm sandbox test",
            lake_bin.display()
        );
        eprintln!(
            "skipping LakeExports warm sandbox test: `{}` not found",
            lake_bin.display()
        );
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let ws = normalize_path(&tmp.path().join("ws"));
    let state_dir = normalize_path(&tmp.path().join("state"));
    let shims_dir = normalize_path(&tmp.path().join("shims"));
    let poison_dir = normalize_path(&tmp.path().join("poison"));
    fs::create_dir_all(&ws).unwrap();
    fs::create_dir_all(&state_dir).unwrap();
    fs::create_dir_all(&shims_dir).unwrap();
    fs::create_dir_all(&poison_dir).unwrap();

    // Copy `lean-toolchain` and the real `scripts/LakeExports.lean`, plus stubs for every file
    // referenced by `exportToolInputs`.
    let toolchain = fs::read_to_string(repo_root.join("lean-toolchain")).unwrap();
    fs::write(ws.join("lean-toolchain"), &toolchain).unwrap();
    let lake_exports_src = fs::read_to_string(repo_root.join("scripts/LakeExports.lean")).unwrap();
    fs::create_dir_all(ws.join("scripts")).unwrap();
    fs::write(ws.join("scripts/LakeExports.lean"), &lake_exports_src).unwrap();

    let (_, after_tool_inputs) = lake_exports_src
        .split_once("def exportToolInputs")
        .expect("scripts/LakeExports.lean must define exportToolInputs");
    let (tool_inputs_block, _) = after_tool_inputs
        .split_once(']')
        .expect("exportToolInputs array must close with `]`");
    for piece in tool_inputs_block.split('"').skip(1).step_by(2) {
        let p = ws.join(piece);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        if !p.exists() {
            fs::write(&p, "// stub\n").unwrap();
        }
    }

    let fetch_log = state_dir.join("fetch.log");
    let cargo_log = state_dir.join("cargo.log");
    let cargo_env_log = state_dir.join("cargo.env");
    let rustc_log = state_dir.join("rustc.log");
    let poison_log = state_dir.join("poison.log");
    let upstream_payload = state_dir.join("upstream_alpha.c");
    let expected_sha_file = state_dir.join("expected.sha256");

    // `scripts/fetch-upstream-sources.sh` verifies SHA-256 of `upstream_alpha.c`, takes a lock
    // under `.lake/`, unpacks `third_party/alpha-1.0/alpha.c`, and prints `ALPHA_UPSTREAM_SRC=...`.
    let fetch_script = format!(
        "#!/usr/bin/env bash\n\
         set -euo pipefail\n\
         echo \"fetch:$*\" >> \"{fetch_log}\"\n\
         ROOT=\"$(cd \"$(dirname \"${{BASH_SOURCE[0]}}\")/..\" && pwd)\"\n\
         mkdir -p \"$ROOT/.lake\"\n\
         echo lock > \"$ROOT/.lake/fetch-upstream-sources.lock\"\n\
         EXPECTED=\"$(cat \"{expected_sha}\")\"\n\
         GOT=\"$(sha256sum \"{payload}\" | awk '{{print $1}}')\"\n\
         if [ \"$GOT\" != \"$EXPECTED\" ]; then\n\
           echo \"checksum mismatch: expected $EXPECTED, got $GOT\" >&2\n\
           exit 1\n\
         fi\n\
         mkdir -p \"$ROOT/third_party/alpha-1.0\"\n\
         cp -f \"{payload}\" \"$ROOT/third_party/alpha-1.0/alpha.c\"\n\
         for arg in \"$@\"; do\n\
           if [ \"$arg\" = \"--print-env\" ]; then\n\
             echo \"ALPHA_UPSTREAM_SRC=$ROOT/third_party/alpha-1.0\"\n\
           fi\n\
         done\n",
        fetch_log = fetch_log.display(),
        expected_sha = expected_sha_file.display(),
        payload = upstream_payload.display(),
    );
    write_exec(&ws.join("scripts/fetch-upstream-sources.sh"), &fetch_script);

    // Mock `rustc` and `cargo` shims for cold/dirty export builds.
    write_exec(
        &shims_dir.join("rustc"),
        &format!(
            "#!/bin/sh\necho rustc >> \"{}\"\necho 'rustc 1.98.1 (mock)'\n",
            rustc_log.display()
        ),
    );
    write_exec(
        &shims_dir.join("cargo"),
        &format!(
            "#!/usr/bin/env bash\n\
             set -euo pipefail\n\
             echo \"cargo:$*\" >> \"{cargo_log}\"\n\
             {{\n\
               echo \"ZLIB_NO_CLONE=${{ZLIB_NO_CLONE:-}}\"\n\
               echo \"HASHBROWN_NO_CLONE=${{HASHBROWN_NO_CLONE:-}}\"\n\
               echo \"ALPHA_UPSTREAM_SRC=${{ALPHA_UPSTREAM_SRC:-}}\"\n\
             }} > \"{cargo_env}\"\n\
             OUT_DIR=\"\"\n\
             while [ $# -gt 0 ]; do\n\
               if [ \"$1\" = \"--out-dir\" ]; then OUT_DIR=\"$2\"; shift 2; else shift; fi\n\
             done\n\
             [ -n \"$OUT_DIR\" ]\n\
             [ -f \"${{ALPHA_UPSTREAM_SRC}}/alpha.c\" ]\n\
             MARKER=\"$(wc -c < \"${{ALPHA_UPSTREAM_SRC}}/alpha.c\" | tr -d ' ')\"\n\
             mkdir -p \"$OUT_DIR/Alpha/Generated\"\n\
             printf 'module\\npublic section\\ndef alphaMarker : Nat := %s\\n' \"$MARKER\" > \"$OUT_DIR/Alpha/Generated/AlphaPlacedObj.lean\"\n\
             printf 'BIN%s' \"$MARKER\" > \"$OUT_DIR/Alpha/Generated/AlphaPlacedObj.bin\"\n",
            cargo_log = cargo_log.display(),
            cargo_env = cargo_env_log.display(),
        ),
    );

    // Poison `bash` and `cargo` shims (+ working `rustc`) for verifying developer warm builds.
    for cmd in ["bash", "cargo"] {
        write_exec(
            &poison_dir.join(cmd),
            &format!(
                "#!/bin/sh\necho \"poison:{cmd}:$*\" >> \"{}\"\nexit 99\n",
                poison_log.display()
            ),
        );
    }
    write_exec(
        &poison_dir.join("rustc"),
        &format!(
            "#!/bin/sh\necho rustc >> \"{}\"\necho 'rustc 1.98.1 (mock)'\n",
            rustc_log.display()
        ),
    );

    // Subpackage `subpkg` (models `VerifiedLibraries` / `CaseStudies/<Lib>`) + root consumer.
    let subpkg = ws.join("subpkg");
    fs::create_dir_all(subpkg.join("Implementation")).unwrap();
    fs::write(subpkg.join("lean-toolchain"), &toolchain).unwrap();
    fs::write(
        subpkg.join("Implementation/translation.toml"),
        "obj_name = \"alpha\"\n",
    )
    .unwrap();
    fs::write(
        subpkg.join("Implementation/shim.c"),
        "int shim(void) { return 1; }\n",
    )
    .unwrap();
    fs::write(
        subpkg.join("lakefile.lean"),
        r#"import Lake
open Lake DSL
open System (FilePath)

open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

include_lake_file "../scripts/LakeExports.lean"

def alphaExportSpecs : Array ExportTargetSpec := #[
  { name := "alpha"
    config := "Implementation/translation.toml"
    inputs := #[
      "Implementation/translation.toml",
      "Implementation/shim.c",
      "../third_party/alpha-1.0/alpha.c"
    ]
    outputs := #[
      "Alpha/Generated/AlphaPlacedObj.lean",
      "Alpha/Generated/AlphaPlacedObj.bin"
    ] }
]

def alphaExportOutputs : Array String :=
  alphaExportSpecs.foldl (fun acc s => acc ++ s.outputs) #[]

package «alpha-subpkg» where
  version := v!"0.1.0"
  leanOptions := standardLeanOptions

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".."
  let (depTrace, outFiles) ←
    ensureRustExports pkg.dir alphaExportSpecs "rustExportsAlpha" #["alpha-1.0"]
      repoRoot "Alpha/Generated" "Alpha.Generated"
  addTrace depTrace
  cleanupStaleGeneratedFiles (pkg.dir / "Alpha" / "Generated")
    "Alpha/Generated" alphaExportOutputs
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" alphaExportOutputs
  addTrace outTrace
  return outFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `Alpha.Generated

lean_lib Alpha where
  roots := #[`Alpha.Generated.AlphaPlacedObj]
  globs := #[.one `Alpha.Generated.AlphaPlacedObj]
"#,
    )
    .unwrap();

    fs::write(
        ws.join("lakefile.lean"),
        r#"import Lake
open Lake DSL

package «alpha-root» where
  version := v!"0.1.0"

require «alpha-subpkg» from "subpkg"

@[default_target]
lean_lib Consumer where
  roots := #[`Consumer]
"#,
    )
    .unwrap();
    fs::write(
        ws.join("Consumer.lean"),
        "module\npublic import Alpha.Generated.AlphaPlacedObj\npublic section\ndef consumerVal : Nat := alphaMarker\n",
    )
    .unwrap();

    let host_path = std::env::var("PATH").unwrap_or_default();
    let cold_path = format!(
        "{}:{}:{host_path}",
        shims_dir.display(),
        lean_bin_dir.display()
    );
    let home_dir = std::env::var("HOME").unwrap_or_else(|_| tmp.path().display().to_string());

    // Stage A: Cold checkout with corrupt SHA-256 fails closed before invoking `cargo`.
    let v1_bytes = b"int alpha_val(void) { return 7; }\n";
    fs::write(&upstream_payload, v1_bytes).unwrap();
    fs::write(&expected_sha_file, "0".repeat(64)).unwrap();
    assert!(!ws.join("third_party/alpha-1.0/alpha.c").exists());

    let bad_cold = Command::new(&lake_bin)
        .args(["build", "--no-ansi", "Consumer"])
        .current_dir(&ws)
        .env_clear()
        .env("PATH", &cold_path)
        .env("HOME", &home_dir)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .unwrap();
    assert!(
        !bad_cold.status.success(),
        "cold build with mismatched upstream SHA-256 must fail"
    );
    assert_eq!(read_count(&fetch_log), 1);
    assert_eq!(read_count(&cargo_log), 0);
    assert!(!subpkg.join("Alpha/Generated/AlphaPlacedObj.lean").exists());

    // Stage B: Cold checkout with valid SHA-256 fetches upstream before hashing and builds cleanly.
    let v1_sha = hex::encode(Sha256::digest(v1_bytes));
    fs::write(&expected_sha_file, &v1_sha).unwrap();
    let _ = fs::remove_dir_all(ws.join("third_party"));

    let ok_cold = Command::new(&lake_bin)
        .args(["build", "--no-ansi", "Consumer"])
        .current_dir(&ws)
        .env_clear()
        .env("PATH", &cold_path)
        .env("HOME", &home_dir)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .unwrap();
    assert!(
        ok_cold.status.success(),
        "cold build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_cold.stdout),
        String::from_utf8_lossy(&ok_cold.stderr)
    );
    assert_eq!(read_count(&fetch_log), 2);
    assert_eq!(read_count(&cargo_log), 1);
    let cargo_env_text = fs::read_to_string(&cargo_env_log).unwrap();
    assert!(
        cargo_env_text.contains("ZLIB_NO_CLONE=1"),
        "{cargo_env_text}"
    );
    assert!(
        cargo_env_text.contains("HASHBROWN_NO_CLONE=1"),
        "{cargo_env_text}"
    );
    assert!(
        cargo_env_text.contains(&format!(
            "ALPHA_UPSTREAM_SRC={}",
            ws.join("third_party/alpha-1.0").display()
        )),
        "{cargo_env_text}"
    );
    assert!(
        subpkg
            .join("Alpha/Generated/.rustExportsAlpha.inputs.stamp")
            .is_file()
    );

    let subpkg_build_dir = subpkg.join(".lake/build");
    let dev_warm_path = format!("{}:{}", poison_dir.display(), lean_bin_dir.display());
    let expected_build_stamp =
        fs::read_to_string(subpkg_build_dir.join("rustExportsAlpha.stamp")).unwrap();
    let expected_gen_stamp =
        fs::read_to_string(subpkg.join("Alpha/Generated/.rustExportsAlpha.stamp")).unwrap();
    let expected_gen_inputs_stamp =
        fs::read_to_string(subpkg.join("Alpha/Generated/.rustExportsAlpha.inputs.stamp")).unwrap();
    assert!(!expected_build_stamp.trim().is_empty());
    assert_eq!(expected_build_stamp, expected_gen_stamp);
    assert!(!expected_gen_inputs_stamp.trim().is_empty());

    // Stage C1: Warm sandboxed build with subpackage & upstream trees read-only, missing
    // subpackage `.lake/build/rustExportsAlpha.trace`, and `PATH` restricted solely to
    // `<lean_prefix>/bin` (no `bash`, `sh`, `cargo`, or `rustc`; no `LAKE_TRUST_CACHED_RUST_EXPORTS`).
    let _ = fs::remove_file(subpkg_build_dir.join("rustExportsAlpha.trace"));
    let _ = fs::remove_file(ws.join(".lake/fetch-upstream-sources.lock"));
    {
        let _ro = ReadOnlyGuard::lock(
            vec![
                subpkg.clone(),
                ws.join("scripts"),
                ws.join("tools"),
                ws.join("third_party"),
            ],
            &subpkg_build_dir,
        );

        let warm_sandbox = Command::new(&lake_bin)
            .args(["build", "--no-ansi", "Consumer"])
            .current_dir(&ws)
            .env_clear()
            .env("PATH", &lean_bin_dir)
            .env("HOME", &home_dir)
            .env("LEAN_NUM_THREADS", "2")
            .output()
            .unwrap();
        assert!(
            warm_sandbox.status.success(),
            "warm sandboxed build failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&warm_sandbox.stdout),
            String::from_utf8_lossy(&warm_sandbox.stderr)
        );
        assert_eq!(
            read_count(&fetch_log),
            2,
            "warm build must not run fetch script"
        );
        assert_eq!(read_count(&cargo_log), 1, "warm build must not run cargo");
        assert!(
            !ws.join(".lake/fetch-upstream-sources.lock").exists(),
            "warm build must not create fetch lock file"
        );

        // Stage C2: Warm developer build (`rustc` on PATH, poison `bash` and `cargo` on PATH,
        // `LAKE_TRUST_CACHED_RUST_EXPORTS` unset, subpackage still read-only).
        let rustc_before = read_count(&rustc_log);
        let warm_dev = Command::new(&lake_bin)
            .args(["build", "--no-ansi", "Consumer"])
            .current_dir(&ws)
            .env_clear()
            .env("PATH", &dev_warm_path)
            .env("HOME", &home_dir)
            .env("LEAN_NUM_THREADS", "2")
            .output()
            .unwrap();
        assert!(
            warm_dev.status.success(),
            "warm dev build failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&warm_dev.stdout),
            String::from_utf8_lossy(&warm_dev.stderr)
        );
        assert!(
            read_count(&rustc_log) > rustc_before,
            "ensureRustExports must actually execute during warm Consumer build"
        );
        assert_eq!(
            read_count(&poison_log),
            0,
            "warm dev build must never spawn bash or cargo"
        );

        // Stage C3: If `landrun` is installed and supported by the host kernel, also run the
        // exact comparator `landrun` sandbox shape (`--ro <ws> --rwx <ws>/.lake --rox <lean_prefix>`).
        let landrun_bin = std::env::var_os("COMPARATOR_LANDRUN")
            .map(PathBuf::from)
            .filter(|p| p.is_file())
            .or_else(|| which::which("landrun").ok());
        if let Some(landrun) = landrun_bin {
            let probe = Command::new(&landrun)
                .args([
                    "--best-effort",
                    "--ro",
                    "/",
                    "--rw",
                    "/dev",
                    "-ldd",
                    "-add-exec",
                    "--rox",
                    &lean_prefix.to_string_lossy(),
                    "--",
                    &lean_bin_dir.join("lean").to_string_lossy(),
                    "--version",
                ])
                .output();
            if let Ok(p) = probe
                && p.status.success()
            {
                let warm_landrun = Command::new(&landrun)
                    .args([
                        "--best-effort",
                        "--ro",
                        "/",
                        "--rw",
                        "/dev",
                        "-ldd",
                        "-add-exec",
                        "--env",
                        "PATH",
                        "--env",
                        "HOME",
                        "--env",
                        "LEAN_NUM_THREADS",
                        "--ro",
                        &ws.to_string_lossy(),
                        "--rwx",
                        &ws.join(".lake").to_string_lossy(),
                        "--rox",
                        &lean_prefix.to_string_lossy(),
                        "--",
                        &lake_bin.to_string_lossy(),
                        "build",
                        "--no-ansi",
                        "Consumer",
                    ])
                    .current_dir(&ws)
                    .env_clear()
                    .env("PATH", &cold_path)
                    .env("HOME", &home_dir)
                    .env("LEAN_NUM_THREADS", "2")
                    .output()
                    .unwrap();
                assert!(
                    warm_landrun.status.success(),
                    "warm landrun build failed:\nstdout:\n{}\nstderr:\n{}",
                    String::from_utf8_lossy(&warm_landrun.stdout),
                    String::from_utf8_lossy(&warm_landrun.stderr)
                );
                assert_eq!(read_count(&fetch_log), 2);
                assert_eq!(read_count(&cargo_log), 1);
            }
        }
    }

    // Stage C4: Per-target trace backfill & empty-`dirtySpecs` path under a read-only subpackage
    // `.lake/build` (top-level trace/stamps stale or missing, per-target `.trace` missing,
    // per-target stamp still matching, `rustc` + poison `bash`/`cargo` on PATH). Verifies that
    // filesystem errors are caught in `IO` before `MonadLift IO JobM` can fail the Lake job.
    let _ = fs::remove_file(subpkg_build_dir.join("rustExportsAlpha.alpha.trace"));
    let _ = fs::remove_file(subpkg_build_dir.join("rustExportsAlpha.trace"));
    fs::write(subpkg_build_dir.join("rustExportsAlpha.stamp"), "stale\n").unwrap();
    fs::write(
        subpkg.join("Alpha/Generated/.rustExportsAlpha.stamp"),
        "stale\n",
    )
    .unwrap();
    fs::write(
        subpkg.join("Alpha/Generated/.rustExportsAlpha.inputs.stamp"),
        "stale\n",
    )
    .unwrap();
    {
        let _ro = ReadOnlyGuard::lock(
            vec![
                subpkg.clone(),
                ws.join("scripts"),
                ws.join("tools"),
                ws.join("third_party"),
            ],
            &subpkg_build_dir,
        );
        let probe = Command::new(&lake_bin)
            .args(["build", "--no-ansi", "Consumer"])
            .current_dir(&ws)
            .env_clear()
            .env("PATH", &dev_warm_path)
            .env("HOME", &home_dir)
            .env("LEAN_NUM_THREADS", "2")
            .output()
            .unwrap();
        assert!(
            probe.status.success(),
            "per-target backfill under read-only subpackage failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&probe.stdout),
            String::from_utf8_lossy(&probe.stderr)
        );
        assert_eq!(read_count(&fetch_log), 2);
        assert_eq!(read_count(&cargo_log), 1);
        assert_eq!(read_count(&poison_log), 0);
    }

    // Stage C5: When the subpackage is writable again, the same stale top-level stamps and missing
    // traces self-heal on a warm build without invoking `fetch` or `cargo`.
    let heal = Command::new(&lake_bin)
        .args(["build", "--no-ansi", "Consumer"])
        .current_dir(&ws)
        .env_clear()
        .env("PATH", &dev_warm_path)
        .env("HOME", &home_dir)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .unwrap();
    assert!(
        heal.status.success(),
        "writable self-heal warm build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&heal.stdout),
        String::from_utf8_lossy(&heal.stderr)
    );
    assert_eq!(read_count(&fetch_log), 2);
    assert_eq!(read_count(&cargo_log), 1);
    assert_eq!(read_count(&poison_log), 0);
    assert!(
        subpkg_build_dir
            .join("rustExportsAlpha.alpha.trace")
            .is_file()
    );
    assert!(subpkg_build_dir.join("rustExportsAlpha.trace").is_file());
    assert_eq!(
        fs::read_to_string(subpkg_build_dir.join("rustExportsAlpha.stamp")).unwrap(),
        expected_build_stamp
    );
    assert_eq!(
        fs::read_to_string(subpkg.join("Alpha/Generated/.rustExportsAlpha.stamp")).unwrap(),
        expected_gen_stamp
    );
    assert_eq!(
        fs::read_to_string(subpkg.join("Alpha/Generated/.rustExportsAlpha.inputs.stamp")).unwrap(),
        expected_gen_inputs_stamp
    );

    // Stage D: Dirty rebuild when upstream source + fetch script update (all prior outputs and
    // inputs already exist on disk, exercising lazy `fetchUpstreamSources` + post-fetch trace
    // recomputation), followed by another warm sandboxed build that must stay a no-op.
    let v2_bytes = b"int alpha_val(void) { return 123456; }\n";
    let v2_sha = hex::encode(Sha256::digest(v2_bytes));
    fs::write(&upstream_payload, v2_bytes).unwrap();
    fs::write(&expected_sha_file, &v2_sha).unwrap();
    let updated_fetch = format!("{fetch_script}# upstream bump\n");
    write_exec(
        &ws.join("scripts/fetch-upstream-sources.sh"),
        &updated_fetch,
    );

    let dirty_rebuild = Command::new(&lake_bin)
        .args(["build", "--no-ansi", "Consumer"])
        .current_dir(&ws)
        .env_clear()
        .env("PATH", &cold_path)
        .env("HOME", &home_dir)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .unwrap();
    assert!(
        dirty_rebuild.status.success(),
        "dirty rebuild failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&dirty_rebuild.stdout),
        String::from_utf8_lossy(&dirty_rebuild.stderr)
    );
    assert_eq!(read_count(&fetch_log), 3);
    assert_eq!(read_count(&cargo_log), 2);
    let generated_lean =
        fs::read_to_string(subpkg.join("Alpha/Generated/AlphaPlacedObj.lean")).unwrap();
    assert!(
        generated_lean.contains(&format!("alphaMarker : Nat := {}", v2_bytes.len())),
        "{generated_lean}"
    );

    {
        let _ro = ReadOnlyGuard::lock(
            vec![
                subpkg.clone(),
                ws.join("scripts"),
                ws.join("tools"),
                ws.join("third_party"),
            ],
            &subpkg_build_dir,
        );
        let warm_after_dirty = Command::new(&lake_bin)
            .args(["build", "--no-ansi", "Consumer"])
            .current_dir(&ws)
            .env_clear()
            .env("PATH", &lean_bin_dir)
            .env("HOME", &home_dir)
            .env("LEAN_NUM_THREADS", "2")
            .output()
            .unwrap();
        assert!(
            warm_after_dirty.status.success(),
            "post-dirty warm sandboxed build failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&warm_after_dirty.stdout),
            String::from_utf8_lossy(&warm_after_dirty.stderr)
        );
        assert_eq!(read_count(&fetch_log), 3);
        assert_eq!(read_count(&cargo_log), 2);
    }
}

#[test]
fn atoms_emit_oracle_config_and_native_oracle_args() {
    use crate::untrusted_driver::config::{
        ExportTarget, NativeObjectConfig, apply_overrides, load_configs,
    };
    use crate::untrusted_driver::{LlvmToolchain, ResolvedNativeCompiler, native_oracle_args};

    let tmp = tempfile::tempdir().unwrap();
    let ws = tmp.path();
    fs::create_dir_all(ws.join("Alpha/Generated")).unwrap();
    let cfg_path = ws.join("Alpha/translation.toml");
    fs::write(
        &cfg_path,
        r#"
title = "Alpha"
obj_name = "Alpha"
crate_dir = "Alpha"
c_sources = ["alpha.c"]

[atoms]
emit_oracle = true
"#,
    )
    .unwrap();
    let mut cfgs = load_configs(std::slice::from_ref(&cfg_path), ws, None).unwrap();
    assert_eq!(cfgs.len(), 1);
    assert!(cfgs[0].atoms.emit_oracle);
    assert_eq!(
        cfgs[0].atoms.resolved_oracle_dir(),
        cfgs[0].atoms.atoms_file.parent().unwrap().join(".oracle")
    );
    let override_out = ws.join("OverrideOut/Alpha.lean");
    cfgs[0].targets.push(ExportTarget {
        name: "alpha".into(),
        lean_file: ws.join("Alpha/Alpha.lean"),
        lean_module: "Alpha".into(),
        sub_namespace: None,
        prog_name: "alphaProg".into(),
        title: "Alpha".into(),
        hashed_inputs: vec![],
        lemma_allowlist: vec![],
        lemma_shards: 1,
        explicit_lemma_shards: None,
    });
    apply_overrides(&mut cfgs, Some(&override_out), None, None).unwrap();
    assert_eq!(
        cfgs[0].atoms.resolved_oracle_dir(),
        ws.join("OverrideOut/.oracle")
    );
    // An explicit `oracle_dir` stays pinned even when `--output` redirects `atoms_file`.
    let explicit_oracle = ws.join("CustomOracle");
    cfgs[0].atoms.oracle_dir = Some(explicit_oracle.clone());
    apply_overrides(&mut cfgs, Some(&ws.join("OtherOut/Alpha.lean")), None, None).unwrap();
    assert_eq!(cfgs[0].atoms.resolved_oracle_dir(), explicit_oracle);

    let compiler = ResolvedNativeCompiler::Llvm(LlvmToolchain {
        clang: PathBuf::from("/opt/llvm/bin/clang"),
        clangxx: PathBuf::from("/opt/llvm/bin/clang++"),
        llvm_ar: None,
        llvm_ranlib: None,
        lld: None,
        llvm_objcopy: None,
        sysroot: None,
        version: "22.1.8".into(),
    });
    let cxx_obj = NativeObjectConfig {
        name: "widget".into(),
        source: PathBuf::from("widget.cpp"),
        include_dirs: vec![],
        defines: vec![],
        c_flags: vec![],
        cxx_flags: vec![],
        is_cxx: Some(true),
    };
    let (prog, args) = native_oracle_args(
        &compiler,
        &cxx_obj,
        &[],
        &[],
        "/out/widget.ll",
        "/out/widget.opt.yaml",
    );
    assert_eq!(prog, "/opt/llvm/bin/clang++");
    assert!(!args.iter().any(|a| a == "-c"));
    assert!(args.iter().any(|a| a == "-emit-llvm"));
    assert!(args.iter().any(|a| a == "-fsave-optimization-record=yaml"));
    assert!(args.iter().any(|a| a == "-foptimization-record-file=/out/widget.opt.yaml"));
    assert!(args.iter().any(|a| a == "-fdump-record-layouts"));
    assert!(args.iter().any(|a| a == "-fdump-vtable-layouts"));
    assert_eq!(args[args.len() - 3..], ["widget.cpp", "-o", "/out/widget.ll"]);
}
