// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Differential test comparing Lean's pure RFC 2603 Rust v0 demangler
//! (`Specs.Dsl.demangleRustV0`, invoked via `diff_eval --demangle-rust-v0`) against the
//! reference `rustc-demangle` crate (`{:#}` alternate mode) on:
//! 1. Curated RFC 2603 edge-case vectors (Punycode, closures, shims, `dyn` trait projections,
//!    const generics, pattern types, splat, ThinLTO `.llvm.` suffixes, trailing `.0.0` suffixes,
//!    backreferences, and invalid / non-`_R` symbols); and
//! 2. Every `.symtab` symbol across all committed ELF binaries in the repository.

use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use object::{Object, ObjectSymbol};
use run_trusted_tests::{default_repo_root, ensure_diff_eval_bin};
use walkdir::WalkDir;

/// Reference oracle matching `Specs.Dsl.demangleRustV0`: accepts only `_R`-prefixed RFC 2603 v0
/// symbols and formats them using `rustc-demangle`'s `{:#}` alternate formatter.
fn oracle_demangle_rust_v0(raw: &str) -> Option<String> {
    if !raw.starts_with("_R") {
        return None;
    }
    let dem = rustc_demangle::try_demangle(raw).ok()?;
    let formatted = format!("{dem:#}");
    if formatted.contains("{invalid syntax}") || formatted.contains("{recursion limit reached}") {
        return None;
    }
    Some(formatted)
}

fn run_lean_demangler(diff_eval_bin: &Path, symbols: &[String]) -> Vec<Option<String>> {
    let mut child = Command::new(diff_eval_bin)
        .arg("--demangle-rust-v0")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn diff_eval --demangle-rust-v0");

    {
        let stdin = child.stdin.as_mut().expect("diff_eval stdin");
        for sym in symbols {
            writeln!(stdin, "{sym}").expect("write symbol to diff_eval stdin");
        }
    }

    let output = child.wait_with_output().expect("wait for diff_eval");
    assert!(
        output.status.success(),
        "diff_eval --demangle-rust-v0 failed ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).expect("diff_eval stdout utf-8");
    let parsed: Vec<Option<String>> = stdout
        .lines()
        .map(|line| serde_json::from_str::<Option<String>>(line).expect("parse JSON line"))
        .collect();

    assert_eq!(
        parsed.len(),
        symbols.len(),
        "diff_eval output line count mismatch"
    );
    parsed
}

fn collect_repo_elf_symbols(repo_root: &Path) -> BTreeSet<String> {
    let mut syms = BTreeSet::new();
    for subdir in ["CaseStudies", "Arm64/Testing"] {
        let dir = repo_root.join(subdir);
        if !dir.is_dir() {
            continue;
        }
        for entry in WalkDir::new(&dir)
            .into_iter()
            .filter_entry(|e| e.file_name() != ".lake" && e.file_name() != "target")
            .filter_map(|e| e.ok())
        {
            if !entry.file_type().is_file() {
                continue;
            }
            if entry.path().extension().and_then(|s| s.to_str()) != Some("elf") {
                continue;
            }
            let Ok(bytes) = fs::read(entry.path()) else {
                continue;
            };
            let Ok(file) = object::File::parse(&*bytes) else {
                continue;
            };
            for sym in file.symbols() {
                if let Ok(name) = sym.name()
                    && !name.is_empty()
                    && !name.contains('\n')
                    && !name.contains('\r')
                {
                    syms.insert(name.to_owned());
                }
            }
        }
    }
    syms
}

#[test]
fn rust_v0_demangler_matches_rustc_demangle_on_vectors_and_repo_elfs() {
    let repo_root = default_repo_root();
    let diff_eval_bin = ensure_diff_eval_bin(&repo_root, None).expect("ensure diff_eval binary");

    let curated: &[&str] = &[
        // Generic inherent impls with backrefs and instantiating crate
        "_RNvMs0_NtCsjRxIGG87aor_6aes_kw3kwpINtB5_6AesKwpNtCs3oRaCpcLd3a_3aes6Aes128E8wrap_keyCsehjzaT2p3BK_13aes_kw_rs_cli",
        "_RNvXs8_Cs3oRaCpcLd3a_3aesNtB5_6Aes128NtCslYeCr5GAo2Q_13crypto_common7KeyInit3new",
        "_RNvXs14_Cs3oRaCpcLd3a_3aesNtB6_6Aes256NtCslYeCr5GAo2Q_13crypto_common7KeyInit3new",
        // Leading digit, zero disambiguator, UTF-8 punycode
        "_RNvC6_123foo3bar",
        "_RC4f128",
        "_RNqCs4fqI2P2rA04_11utf8_identsu30____7hkackfecea1cbdathfdh9hlq6y",
        // Closures & shims
        "_RNCNCNgCs6DXkGYLi8lr_2cc5spawn00B5_",
        "_RNCINkXs25_NgCsbmNqQUJIY6D_4core5sliceINyB9_4IterhENuNgNoBb_4iter8iterator8Iterator9rpositionNCNgNpB9_6memchr7memrchrs_0E0Bb_",
        // Trait objects with associated types and consts
        "_RINbNbCskIICzLVDPPb_5alloc5alloc8box_freeDINbNiB4_5boxed5FnBoxuEp6OutputuEL_ECs1iopQbuBiw2_3std",
        "_RMC0DNtC5krate5Traitp1NKj0_EL_",
        // Pattern types & splat
        "_RMC0WmRm1_m9_",
        "_RMC0WmORm1_m2_Rm5_m6_E",
        "_RNvMNtCs5CcWRJzwAYz_4core6optionINtB2_6OptionFwTlEEuE6unwrapCsiksvdpJ6Jnj_14splat_mangling",
        // Const generics (ints, bool, char, str, &str, ref, array, tuple, ADT)
        "_RMC0INtC8arrayvec8ArrayVechKj7b_E",
        "_RIC0KpE",
        "_RIC0Khb_E",
        "_RIC0Koff00ff00ff00ff00ff_E",
        "_RIC0Kanb_E",
        "_RIC0Kb0_E",
        "_RIC0Kb1_E",
        "_RIC0Kc76_E",
        "_RIC0Kc22_E",
        "_RIC0Kca_E",
        "_RIC0Kc2202_E",
        "_RIC0Ke616263_E",
        "_RIC0Ke27_E",
        "_RIC0Ke090a_E",
        "_RIC0Kee28882c3bc_E",
        "_RIC0KRe616263_E",
        "_RIC0KRe27_E",
        "_RIC0KRe090a_E",
        "_RIC0KRee28882c3bc_E",
        "_RIC0KRh7b_E",
        "_RIC0KQAE E",
        "_RIC0KQAE",
        "_RIC0KQAEE",
        "_RIC0KAh1_h2_h3_EE",
        "_RIC0KTj0_EE",
        "_RIC0KTh1_b0_EE",
        "_RIC0KVNvINtNtC4core6option6OptionjE4SomeTj0_EE",
        "_RIC0KVNtC3foo3BarS1sRe616263_2chc78_5sliceRAh1_h2_h3_EEE",
        // Exponential backref expansion
        "_RMC0TTTTTTpB8_EB7_EB6_EB5_EB4_EB3_E",
        // ThinLTO .llvm. suffixes & extra .suffix words
        "_RC3foo.llvm.9D1C9369",
        "_RC3foo.llvm.9D1C9369@@16",
        "_RNvC9backtrace3foo.llvm.A5310EB9",
        "_RNvNtNtNtNtCs92dm3009vxr_4rand4rngs7adapter9reseeding4fork23FORK_HANDLER_REGISTERED.0.0",
        // Non-v0 and malformed inputs (must return None)
        "main",
        "memcpy",
        "RC4_set_key",
        "_ZN4core3fmt5write17h0123456789abcdefE",
        "_R",
        "_Ra",
        "_RC999foo",
        "_RMC0WmORm1_m2_Rm5_m6_",
        "_RC3foo!bad",
        "_R_invalid",
    ];

    let mut all_syms = collect_repo_elf_symbols(&repo_root);
    for &s in curated {
        all_syms.insert(s.to_owned());
    }

    let symbols: Vec<String> = all_syms.into_iter().collect();
    let v0_count = symbols.iter().filter(|s| s.starts_with("_R")).count();
    assert!(
        v0_count >= 500,
        "expected >= 500 Rust v0 symbols across repo ELFs + curated vectors, found {v0_count}"
    );

    let lean_out = run_lean_demangler(&diff_eval_bin, &symbols);

    let mut mismatches = Vec::new();
    for (sym, lean_res) in symbols.iter().zip(lean_out.iter()) {
        let oracle_res = oracle_demangle_rust_v0(sym);
        if *lean_res != oracle_res {
            mismatches.push(format!(
                "symbol: {sym}\n  lean  : {lean_res:?}\n  oracle: {oracle_res:?}"
            ));
        }
    }

    assert!(
        mismatches.is_empty(),
        "found {} mismatch(es) across {} symbols ({} _R v0 symbols); first 10:\n{}",
        mismatches.len(),
        symbols.len(),
        v0_count,
        mismatches.iter().take(10).cloned().collect::<Vec<_>>().join("\n\n")
    );
}
