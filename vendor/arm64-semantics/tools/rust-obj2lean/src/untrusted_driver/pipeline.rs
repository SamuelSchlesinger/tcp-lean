// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Export pipeline and CLI dispatch for `rust-obj2lean` (`[OUTSIDE TCB]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]`. Sequences object extraction, fine-grained `AtomSep.ObjLink`
//!   atom emission ([`crate::untrusted_atoms`]), optional ELF64 placement witness generation,
//!   and optional pre-link `Obj.ExtractedObj` emission ([`crate::trusted_extractor`]).
//! - **Purpose:**
//!   1. [`generate_config`]: run `untrusted_driver::extract` -> `untrusted_atoms::extract_atoms`
//!      -> `emit_atoms_module` (plus `emit_elf_placement_module` when an `elf` is configured, and
//!      `emit_extracted_obj_lean_module` when `emit_extracted_obj` is enabled).
//!   2. [`write_or_check`]: write generated files atomically or (`--check`) diff them against disk.
//!   3. [`cli_main`]: `clap` dispatch for `export`, `print-cflags`, `print-cxxflags`, and `layout`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use clap::Parser;
use similar::TextDiff;

use crate::trusted_common::sha256_hex;
use crate::untrusted_atoms::{
    ElfPlacementOptions, EmitAtomsOptions, ExtractOptions, emit_atoms_module,
    emit_elf_placement_module, extract_atoms_from_objects, match_elf_placement,
    match_elf_placement_with_opts,
};
use crate::untrusted_driver::{
    self, Cli, CommandName, ExportConfig, Toolchain, apply_module_prefix_override,
    apply_overrides, apply_perturb_layout_override, default_config_paths, load_configs,
    native_cflags_string, native_cxxflags_string, relative_display,
    resolve_cli_existing_or_repo_path, resolve_cli_output_path, select_configs,
};
use crate::{trusted_extractor, untrusted_dwarf};

/// One generated file: its path and contents.
pub struct GeneratedFile {
    pub path: PathBuf,
    pub contents: Vec<u8>,
    /// Whether `contents` is text (diffable in `--check` mode).
    pub text: bool,
}

/// Build all files generated for `cfg`: standalone per-atom `<ObjName>Atoms.lean` (+ optional
/// `.bin` sidecar), optional `<ObjName>Placement.lean` ELF64 witness, and optional
/// `<ObjName>ExtractedObj.lean` (+ `.bin` sidecar).
pub fn generate_config(cfg: &ExportConfig, tc: &mut Toolchain) -> Result<Vec<GeneratedFile>> {
    let (ex, oracle_artifacts) = untrusted_driver::extract_with_oracle(cfg, tc)?;
    let mut files = Vec::new();

    if cfg.atoms.emit_extracted_obj {
        let ((lean_path, lean_src), (bin_path, bin_bytes)) =
            trusted_extractor::emit_extracted_obj_lean_module(&cfg.obj_meta(), &ex);
        files.push(GeneratedFile {
            path: lean_path,
            contents: lean_src.into_bytes(),
            text: true,
        });
        files.push(GeneratedFile {
            path: bin_path,
            contents: bin_bytes,
            text: false,
        });
    }

    let extract_opts = ExtractOptions {
        bind_strong_exports: cfg.atoms.bind_strong_exports,
        extern_boundary: cfg.atoms.extern_boundary.iter().cloned().collect(),
    };
    let mut bundle = extract_atoms_from_objects(&ex.objects, &extract_opts)?;
    if cfg.atoms.cone_only && !cfg.atoms.exports.is_empty() {
        let roots: Vec<&str> = cfg.atoms.exports.iter().map(String::as_str).collect();
        bundle = bundle.cone(&roots);
    }

    let atoms_stem = cfg
        .atoms
        .atoms_file
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy();
    let bin_file_name = format!("{atoms_stem}.bin");
    let bin_path = cfg.atoms.atoms_file.with_file_name(&bin_file_name);
    let ns = (!cfg.namespace_prefix.is_empty()).then(|| cfg.namespace_prefix.clone());

    let emission = emit_atoms_module(
        &EmitAtomsOptions {
            license_header: cfg.license_header.clone(),
            title: format!("{} — AtomSep.ObjLink Atoms", cfg.title),
            provenance: ex.provenance.clone(),
            namespace: ns.clone(),
            bin_file_name: Some(bin_file_name),
            inline_bytes_threshold: cfg.atoms.inline_bytes_threshold,
        },
        &bundle,
    );
    files.push(GeneratedFile {
        path: cfg.atoms.atoms_file.clone(),
        contents: emission.lean_src.into_bytes(),
        text: true,
    });
    if let Some(bin_bytes) = emission.bin_bytes {
        files.push(GeneratedFile {
            path: bin_path,
            contents: bin_bytes,
            text: false,
        });
    }
    if cfg.atoms.emit_oracle {
        let oracle_dir = cfg.atoms.resolved_oracle_dir();
        for art in oracle_artifacts {
            files.push(GeneratedFile {
                path: oracle_dir.join(&art.filename),
                contents: art.contents,
                text: true,
            });
        }
    }

    if let Some(elf_path) = &cfg.atoms.elf {
        let elf_bytes = fs::read(elf_path)
            .with_context(|| format!("failed to read ELF `{}`", elf_path.display()))?;
        let actual_sha = sha256_hex(&elf_bytes);
        if let Some(expected_sha) = &cfg.atoms.elf_sha256
            && actual_sha != expected_sha.trim().to_ascii_lowercase()
        {
            bail!(
                "ELF `{}` SHA-256 mismatch: expected `{expected_sha}`, got `{actual_sha}`",
                elf_path.display()
            );
        }
        let unit_pairs: Vec<(String, &crate::trusted_common::ObjObject)> =
            ex.objects.iter().map(|o| (o.name.clone(), o)).collect();
        let witness =
            match_elf_placement(&bundle, &unit_pairs, &elf_bytes, &cfg.atoms.exports)?;
        let placement_dir = cfg
            .atoms
            .placement_file
            .parent()
            .unwrap_or_else(|| Path::new("."));
        let elf_rel = relative_display(elf_path, placement_dir);
        let mut prov = ex.provenance.clone();
        prov.push((
            "ELF binary".into(),
            format!("`{elf_rel}` sha256 {actual_sha}"),
        ));
        let wit_src = emit_elf_placement_module(
            &ElfPlacementOptions {
                license_header: cfg.license_header.clone(),
                title: format!("{} — ELF64 Placement Witness", cfg.title),
                provenance: prov,
                atoms_imports: vec![cfg.atoms.atoms_module.clone()],
                atom_qualifiers: std::collections::BTreeMap::new(),
                namespace: ns,
                prefix: cfg.atoms.prefix.clone(),
                elf_rel_path: Some(elf_rel),
            },
            &bundle,
            &witness,
        );
        files.push(GeneratedFile {
            path: cfg.atoms.placement_file.clone(),
            contents: wit_src.into_bytes(),
            text: true,
        });
    }

    Ok(files)
}

static NEXT_TMP_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Write `contents` to a temporary file in `path`'s parent directory, then rename it over `path`.
pub(crate) fn write_atomic(path: &Path, contents: &[u8]) -> Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)
        .with_context(|| format!("failed to create {}", parent.display()))?;
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("generated");
    let pid = std::process::id();
    let seq = NEXT_TMP_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));
    let _ = fs::remove_file(&tmp_path);
    let write_res = (|| -> std::io::Result<()> {
        use std::io::Write;
        let mut f = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)?;
        f.write_all(contents)
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e).with_context(|| format!("failed to write {}", tmp_path.display()));
    }
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e).with_context(|| {
            format!(
                "failed to rename {} to {}",
                tmp_path.display(),
                path.display()
            )
        });
    }
    Ok(())
}

/// Write (or, with `check`, compare) `file`. Returns whether it was up to date.
pub(crate) fn write_or_check(
    file: &GeneratedFile,
    display_base: &Path,
    check: bool,
) -> Result<bool> {
    let rel = file
        .path
        .strip_prefix(display_base)
        .unwrap_or(&file.path)
        .display()
        .to_string();
    let existing = fs::read(&file.path).ok();
    let up_to_date = existing.as_deref() == Some(file.contents.as_slice());
    if check {
        if up_to_date {
            println!("[OK] {rel}");
        } else if file.text {
            let old = existing
                .as_deref()
                .map(String::from_utf8_lossy)
                .unwrap_or_default();
            let new = String::from_utf8_lossy(&file.contents);
            let diff = TextDiff::from_lines(old.as_ref(), new.as_ref());
            eprint!(
                "{}",
                diff.unified_diff()
                    .header(&rel, &format!("{rel} (expected)"))
            );
        } else {
            eprintln!("error: {rel} differs from the freshly built object");
        }
        return Ok(up_to_date);
    }
    if up_to_date {
        println!("Up to date {rel}");
    } else {
        write_atomic(&file.path, &file.contents)
            .with_context(|| format!("failed to write {}", file.path.display()))?;
        println!("Exported {rel}");
    }
    Ok(true)
}

fn run(cli: &Cli, check: bool, only: &[String]) -> Result<bool> {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("CARGO_MANIFEST_DIR must be at <repo>/tools/rust-obj2lean")
        .to_path_buf();

    let config_paths: Vec<PathBuf> = if cli.config.is_empty() {
        default_config_paths(&repo_root)
    } else {
        cli.config
            .iter()
            .map(|p| resolve_cli_existing_or_repo_path(&repo_root, p))
            .collect()
    };
    let out_dir = cli
        .out_dir
        .as_deref()
        .map(|d| resolve_cli_output_path(&repo_root, d));
    let output_file = cli
        .output
        .as_deref()
        .map(|f| resolve_cli_output_path(&repo_root, f));

    let configs = load_configs(&config_paths, &repo_root, out_dir.as_deref())?;
    let mut configs = select_configs(configs, only)?;
    apply_overrides(
        &mut configs,
        output_file.as_deref(),
        cli.namespace_prefix.as_deref(),
        cli.sub_namespace.as_deref(),
    )?;
    apply_module_prefix_override(&mut configs, cli.module_prefix.as_deref());
    apply_perturb_layout_override(&mut configs, cli.perturb_layout)?;
    if cli.extracted_obj {
        for cfg in &mut configs {
            cfg.atoms.emit_extracted_obj = true;
        }
    }
    if cli.emit_oracle {
        for cfg in &mut configs {
            cfg.atoms.emit_oracle = true;
        }
    }
    if let Some(elf_override) = &cli.elf {
        let resolved_elf = resolve_cli_existing_or_repo_path(&repo_root, elf_override);
        for cfg in &mut configs {
            cfg.atoms.elf = Some(resolved_elf.clone());
            cfg.atoms.elf_sha256 = None;
        }
    }

    let mut tc = Toolchain::new(repo_root.clone())?;
    let display_base = out_dir.unwrap_or(repo_root);
    let mut all_ok = true;
    for cfg in &configs {
        let files = generate_config(cfg, &mut tc)
            .with_context(|| format!("cannot export `{}`", cfg.config_rel))?;
        for file in &files {
            all_ok &= write_or_check(file, &display_base, check)?;
        }
    }
    Ok(all_ok)
}

#[allow(clippy::too_many_arguments)]
fn run_place_elf(
    elf_file: &Path,
    elf_sha256: Option<&str>,
    placement_out: &Path,
    prefix: &str,
    placement_namespace: Option<&str>,
    units: &[String],
    require_exports: &[String],
    carve_unwind_tables: bool,
    check: bool,
) -> Result<bool> {
    use std::collections::{BTreeMap, BTreeSet};
    use crate::untrusted_atoms::{AtomBundle, AtomIdIr};

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("CARGO_MANIFEST_DIR must be at <repo>/tools/rust-obj2lean")
        .to_path_buf();
    let elf_path = resolve_cli_existing_or_repo_path(&repo_root, elf_file);
    let out_path = resolve_cli_output_path(&repo_root, placement_out);

    let elf_bytes =
        fs::read(&elf_path).with_context(|| format!("failed to read ELF `{}`", elf_path.display()))?;
    let actual_sha = sha256_hex(&elf_bytes);
    if let Some(expected_sha) = elf_sha256
        && actual_sha != expected_sha.trim().to_ascii_lowercase()
    {
        bail!(
            "ELF `{}` SHA-256 mismatch: expected `{expected_sha}`, got `{actual_sha}`",
            elf_path.display()
        );
    }

    let mut tc = Toolchain::new(repo_root.clone())?;
    let mut combined = AtomBundle::default();
    let mut all_objects: Vec<(String, crate::trusted_common::ObjObject)> = Vec::new();
    let mut atoms_imports: Vec<String> = Vec::new();
    let mut atom_qualifiers: BTreeMap<AtomIdIr, String> = BTreeMap::new();
    let mut seen_ids: BTreeSet<AtomIdIr> = BTreeSet::new();
    let mut prov: Vec<(String, String)> = Vec::new();
    let mut req_exports: Vec<String> = require_exports.to_vec();

    for spec in units {
        let (cfg_str, rest) = spec.split_once('=').with_context(|| {
            format!("invalid `--unit {spec}`: expected `<config.toml>=<AtomsModule>[:<AtomsNamespace>]`")
        })?;
        let (atoms_mod, atoms_ns) = match rest.split_once(':') {
            Some((m, ns)) => (m.trim(), ns.trim()),
            None => (rest.trim(), ""),
        };
        let cfg_path = resolve_cli_existing_or_repo_path(&repo_root, Path::new(cfg_str.trim()));
        let cfg = crate::untrusted_driver::load_config(&cfg_path, &repo_root, None)?;
        let ex = untrusted_driver::extract(&cfg, &mut tc)
            .with_context(|| format!("cannot extract `{}`", cfg.config_rel))?;
        let extract_opts = ExtractOptions {
            bind_strong_exports: cfg.atoms.bind_strong_exports,
            extern_boundary: cfg.atoms.extern_boundary.iter().cloned().collect(),
        };
        let mut bundle = extract_atoms_from_objects(&ex.objects, &extract_opts)?;
        if cfg.atoms.cone_only && !cfg.atoms.exports.is_empty() {
            let roots: Vec<&str> = cfg.atoms.exports.iter().map(String::as_str).collect();
            bundle = bundle.cone(&roots);
        }
        let eff_ns = if !atoms_ns.is_empty() {
            atoms_ns.to_string()
        } else {
            cfg.namespace_prefix.clone()
        };
        for c in &bundle.code {
            if !seen_ids.insert(c.id.clone()) {
                bail!("duplicate AtomId `{}` #{} across `--unit` inputs", c.id.unit, c.id.idx);
            }
            if !eff_ns.is_empty() {
                atom_qualifiers.insert(c.id.clone(), eff_ns.clone());
            }
        }
        for d in &bundle.data {
            if !seen_ids.insert(d.id.clone()) {
                bail!("duplicate AtomId `{}` #{} across `--unit` inputs", d.id.unit, d.id.idx);
            }
            if !eff_ns.is_empty() {
                atom_qualifiers.insert(d.id.clone(), eff_ns.clone());
            }
        }
        if !atoms_imports.iter().any(|m| m == atoms_mod) {
            atoms_imports.push(atoms_mod.to_string());
        }
        prov.push(("Bundle".into(), format!("`{}` -> `{atoms_mod}`", cfg.config_rel)));
        combined.code.extend(bundle.code);
        combined.data.extend(bundle.data);
        combined.exports.extend(bundle.exports);
        combined.skipped_tls.extend(bundle.skipped_tls);
        for obj in ex.objects {
            all_objects.push((obj.name.clone(), obj));
        }
        if require_exports.is_empty() {
            for req in &cfg.atoms.exports {
                if !req_exports.contains(req) {
                    req_exports.push(req.clone());
                }
            }
        }
    }

    let unit_refs: Vec<(String, &crate::trusted_common::ObjObject)> =
        all_objects.iter().map(|(n, o)| (n.clone(), o)).collect();
    let witness = match_elf_placement_with_opts(
        &combined,
        &unit_refs,
        &elf_bytes,
        &req_exports,
        carve_unwind_tables,
    )?;
    let placement_dir = out_path.parent().unwrap_or_else(|| Path::new("."));
    let elf_rel = relative_display(&elf_path, placement_dir);
    prov.push(("ELF binary".into(), format!("`{elf_rel}` sha256 {actual_sha}")));

    let wit_src = emit_elf_placement_module(
        &ElfPlacementOptions {
            license_header: crate::untrusted_atoms::emit::default_apache_header_lines(),
            title: format!("`{}` — Unified ELF64 Placement Witness", elf_rel),
            provenance: prov,
            atoms_imports,
            atom_qualifiers,
            namespace: placement_namespace.map(str::to_string).filter(|s| !s.is_empty()),
            prefix: prefix.to_string(),
            elf_rel_path: Some(elf_rel),
        },
        &combined,
        &witness,
    );
    let file = GeneratedFile {
        path: out_path,
        contents: wit_src.into_bytes(),
        text: true,
    };
    write_or_check(&file, &repo_root, check)
}

/// Top-level CLI entry point (`export`, `place-elf`, `print-cflags`, `print-cxxflags`, `layout`).
pub fn cli_main() -> ExitCode {
    let mut raw_args = std::env::args().skip(1);
    if let Some(sub) = raw_args.next()
        && sub == "layout"
    {
        let rest: Vec<String> = raw_args.collect();
        return untrusted_dwarf::cli::run_layout_cli(&rest);
    }

    let cli = Cli::parse();

    if cli.print_cflags || matches!(cli.command, Some(CommandName::PrintCflags)) {
        println!("{}", native_cflags_string(&[]));
        return ExitCode::SUCCESS;
    }

    if cli.print_cxxflags || matches!(cli.command, Some(CommandName::PrintCxxflags)) {
        println!("{}", native_cxxflags_string(&[]));
        return ExitCode::SUCCESS;
    }

    if let Some(CommandName::PlaceElf {
        elf_file,
        elf_sha256,
        placement_out,
        prefix,
        placement_namespace,
        units,
        require_exports,
        carve_unwind_tables,
        check,
    }) = &cli.command
    {
        return match run_place_elf(
            elf_file,
            elf_sha256.as_deref(),
            placement_out,
            prefix,
            placement_namespace.as_deref(),
            units,
            require_exports,
            *carve_unwind_tables,
            cli.check || *check,
        ) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(e) => {
                eprintln!("error: {e:#}");
                ExitCode::FAILURE
            }
        };
    }

    let (check, only) = match &cli.command {
        Some(
            CommandName::PrintCflags | CommandName::PrintCxxflags | CommandName::PlaceElf { .. },
        ) => unreachable!(),
        Some(CommandName::Export { check, only }) => {
            let mut combined = cli.only.clone();
            combined.extend(only.iter().cloned());
            (cli.check || *check, combined)
        }
        None => (cli.check, cli.only.clone()),
    };

    match run(&cli, check, &only) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}
