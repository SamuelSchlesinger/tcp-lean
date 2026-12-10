// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Untrusted DWARF and `*Index.json` metadata loader for `arm64-decompile`.
//!
//! Reads `.debug_info` / `.debug_loc*` from ELF executables (`.elf`), relocatable objects (`.o`),
//! static archives (`.a`), or `rust-obj2lean` `*Index.json` sidecar files to auto-infer AAPCS64
//! entry arguments (`--args`), return registers (`--ret`), callee signatures (`--call-sig`),
//! `noreturn` functions, and stack-local buffer sizes (`--allocas`).
//!
//! All DWARF information is strictly advisory: translation soundness is always certified against
//! the machine bytes by `decide +kernel` in Lean.

use anyhow::{Context, Result, anyhow};
use gimli::{AttributeValue, DwAt, DwTag, EvaluationResult, Location, Operation, Reader, constants as dw};
use object::read::archive::ArchiveFile;
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SymbolSection};
use serde::Deserialize;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Base register used by a DWARF stack-local variable location expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StackBase {
    /// `DW_OP_fbreg` (relative to `DW_AT_frame_base`, typically entry SP or FP).
    Fbreg,
    /// `DW_OP_breg31` (`sp + offset` at function body after prologue).
    Sp,
    /// `DW_OP_breg29` (`x29 / fp + offset`).
    Fp,
}

/// Stack-allocated local variable discovered from DWARF (`DW_TAG_variable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DwarfStackLocal {
    pub name: String,
    pub base: StackBase,
    pub offset: i64,
    pub size: usize,
}

/// Extracted AAPCS64 ABI summary for one function (`DW_TAG_subprogram`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DwarfFnSig {
    /// Source or linkage name for display/diagnostics.
    pub display_name: String,
    /// Ordered AAPCS64 integer entry argument registers (`x0..x7`, plus `x8` for `sret`).
    pub arg_regs: Vec<u8>,
    /// Optional `(reg, param_name)` pairs for readable diagnostics.
    pub arg_names: Vec<(u8, String)>,
    /// AAPCS64 integer return registers (`[]`, `[0]`, or `[0, 1]`).
    pub ret_regs: Vec<u8>,
    /// True if marked `DW_AT_noreturn`.
    pub noreturn: bool,
    /// True if the function returns a non-HFA composite > 16 bytes via `x8`.
    pub uses_sret: bool,
    /// True if this came from a `DW_AT_declaration` prototype (definitions take precedence).
    pub is_declaration: bool,
    /// Stack-allocated local variables with known byte sizes (for exact alloca boundaries).
    pub stack_locals: Vec<DwarfStackLocal>,
    /// Source file path from which this DWARF entry was loaded.
    pub source: String,
}

impl DwarfFnSig {
    /// Number of positional `x0..x7` argument registers (excluding `x8` sret).
    pub fn positional_arg_count(&self) -> usize {
        self.arg_regs
            .iter()
            .filter(|&&r| r < 8)
            .map(|&r| (r as usize) + 1)
            .max()
            .unwrap_or(0)
    }

    pub fn ret_count(&self) -> usize {
        self.ret_regs.len()
    }
}

/// Indexed collection of DWARF function signatures keyed by symbol/source/section names.
#[derive(Debug, Clone, Default)]
pub struct DwarfIndex {
    /// Exact lookup table (linkage names, source names, ELF symbol names, stripped `.text.*`).
    by_name: BTreeMap<String, DwarfFnSig>,
    /// Loaded source file descriptions (for summary logging).
    pub loaded_sources: Vec<String>,
}

impl DwarfIndex {
    pub fn is_empty(&self) -> bool {
        self.by_name.is_empty()
    }

    fn insert(&mut self, key: String, sig: DwarfFnSig) {
        if key.is_empty() {
            return;
        }
        match self.by_name.get(&key) {
            Some(existing) if !existing.is_declaration && sig.is_declaration => {}
            Some(existing)
                if existing.is_declaration == sig.is_declaration
                    && existing.stack_locals.len() > sig.stack_locals.len() => {}
            _ => {
                self.by_name.insert(key, sig);
            }
        }
    }

    pub fn merge(&mut self, other: DwarfIndex) {
        for (k, v) in other.by_name {
            self.insert(k, v);
        }
        for s in other.loaded_sources {
            if !self.loaded_sources.contains(&s) {
                self.loaded_sources.push(s);
            }
        }
    }

    /// Look up a function by any candidate name (exact match, stripped leading `_`, or
    /// stripped `.text.*` section prefix).
    pub fn lookup(&self, candidates: &[&str]) -> Option<&DwarfFnSig> {
        for &raw in candidates {
            if raw.is_empty() {
                continue;
            }
            if let Some(sig) = self.by_name.get(raw) {
                return Some(sig);
            }
            if let Some(stripped) = strip_text_prefix(raw) {
                if let Some(sig) = self.by_name.get(stripped) {
                    return Some(sig);
                }
            }
        }
        None
    }

    /// Load DWARF metadata from an ELF executable, relocatable `.o`, static archive `.a`,
    /// or `rust-obj2lean` `*Index.json` file.
    pub fn load_path(path: &Path) -> Result<Self> {
        let label = path.display().to_string();
        if is_json_path(path) {
            let text = fs::read_to_string(path)
                .with_context(|| format!("failed to read DWARF index `{}`", path.display()))?;
            let mut idx = parse_index_json(&text, &label)
                .with_context(|| format!("failed to parse `*Index.json` `{}`", path.display()))?;
            for linked in resolve_index_json_linked_paths(path, &text) {
                if let Ok(part) = Self::load_path(&linked) {
                    idx.merge(part);
                }
            }
            if !idx.is_empty() && !idx.loaded_sources.contains(&label) {
                idx.loaded_sources.push(label);
            }
            return Ok(idx);
        }

        let bytes = fs::read(path)
            .with_context(|| format!("failed to read DWARF binary `{}`", path.display()))?;
        let mut idx = Self::load_bytes(&bytes, &label)?;
        if !idx.is_empty() {
            idx.loaded_sources.push(label);
        }
        Ok(idx)
    }

    /// Load DWARF metadata from in-memory ELF (`.elf`/`.o`) or archive (`.a`) bytes.
    pub fn load_bytes(bytes: &[u8], source_label: &str) -> Result<Self> {
        if is_archive_bytes(bytes) {
            let members = extract_archive_members(bytes, source_label)?;
            let mut merged = DwarfIndex::default();
            for (_member_name, data) in members {
                if let Ok(part) = read_elf_dwarf_sigs(data, source_label) {
                    merged.merge(part);
                }
            }
            return Ok(merged);
        }
        read_elf_dwarf_sigs(bytes, source_label)
    }
}

/// True if `path` has a `.json` file extension (case-insensitive).
pub fn is_json_path(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("json"))
}

/// True if `bytes` begin with the standard Unix static archive magic (`!<arch>\n`).
pub fn is_archive_bytes(bytes: &[u8]) -> bool {
    bytes.starts_with(b"!<arch>\n")
}

/// Extract `(member_name, member_bytes)` pairs from a `.a` static archive.
pub fn extract_archive_members<'a>(
    bytes: &'a [u8],
    source_label: &str,
) -> Result<Vec<(String, &'a [u8])>> {
    let archive = ArchiveFile::parse(bytes)
        .map_err(|e| anyhow!("failed to parse archive `{}`: {}", source_label, e))?;
    let mut out = Vec::new();
    for member in archive.members() {
        let Ok(member) = member else { continue };
        let Ok(data) = member.data(bytes) else { continue };
        let name = String::from_utf8_lossy(member.name()).into_owned();
        out.push((name, data));
    }
    Ok(out)
}

/// Resolve any `.o` / `.a` / `.elf` binary paths referenced inside a `*Index.json` file.
pub fn resolve_index_json_linked_paths(index_path: &Path, json_text: &str) -> Vec<PathBuf> {
    let Ok(val) = serde_json::from_str::<serde_json::Value>(json_text) else {
        return Vec::new();
    };
    let Some(obj) = val.as_object() else {
        return Vec::new();
    };
    let mut raw_paths: Vec<String> = Vec::new();
    for key in [
        "dwarf_path",
        "object_path",
        "binary_path",
        "elf_path",
        "archive_path",
        "source_object",
    ] {
        if let Some(s) = obj.get(key).and_then(|v| v.as_str()) {
            raw_paths.push(s.to_string());
        }
    }
    for key in [
        "dwarf_paths",
        "object_paths",
        "objects",
        "binaries",
        "dwarf_sources",
        "sources",
    ] {
        if let Some(arr) = obj.get(key).and_then(|v| v.as_array()) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    raw_paths.push(s.to_string());
                }
            }
        }
    }

    let base_dir = index_path.parent().unwrap_or_else(|| Path::new("."));
    let mut resolved = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for raw in raw_paths {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let p = Path::new(trimmed);
        let ext = p
            .extension()
            .and_then(|e| e.to_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        if !matches!(ext.as_str(), "o" | "a" | "elf") {
            continue;
        }
        let candidate = if p.is_absolute() {
            p.to_path_buf()
        } else {
            let rel = base_dir.join(p);
            if rel.is_file() { rel } else { p.to_path_buf() }
        };
        if candidate.is_file() && seen.insert(candidate.clone()) {
            resolved.push(candidate);
        }
    }
    resolved
}

/// Discover sibling DWARF-bearing `.elf`/`.o`/`.a` binaries near `path` (excluding `.json`).
pub fn discover_sibling_dwarf_binaries(path: &Path) -> Vec<PathBuf> {
    discover_dwarf_sources(path)
        .into_iter()
        .filter(|p| !is_json_path(p))
        .collect()
}

pub(crate) fn strip_text_prefix(s: &str) -> Option<&str> {
    for prefix in &[
        ".text.unlikely.",
        ".text.startup.",
        ".text.hot.",
        ".text.",
    ] {
        if let Some(rest) = s.strip_prefix(prefix) {
            if !rest.is_empty() {
                return Some(rest);
            }
        }
    }
    None
}

/// Check quickly whether a file is an ELF with `.debug_info`, an archive `.a`, or `*Index.json`.
fn file_has_dwarf_or_index(path: &Path) -> bool {
    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
        if name.ends_with("Index.json") {
            return true;
        }
    }
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    if !matches!(ext.as_str(), "elf" | "o" | "a") {
        return false;
    }
    let Ok(bytes) = fs::read(path) else {
        return false;
    };
    if ext == "a" {
        return bytes.starts_with(b"!<arch>\n") && bytes.windows(11).any(|w| w == b".debug_info");
    }
    object::File::parse(bytes.as_slice())
        .map(|f| f.section_by_name(".debug_info").is_some())
        .unwrap_or(false)
}

/// Auto-discover sibling `*Index.json` or DWARF-bearing `.elf`/`.o`/`.a` files near `atoms_path`.
pub fn discover_dwarf_sources(atoms_path: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let Some(gen_dir) = atoms_path.parent() else {
        return found;
    };

    // 1. Exact matching `<Stem>Index.json` in the same directory as `<Stem>Atoms.lean`.
    if let Some(stem) = atoms_path.file_stem().and_then(|s| s.to_str()) {
        let base = stem.strip_suffix("Atoms").unwrap_or(stem);
        let direct_idx = gen_dir.join(format!("{}Index.json", base));
        if direct_idx.is_file() {
            found.push(direct_idx);
        }
    }

    // 2. Scan `atoms_path.parent()`, `../Implementation/`, and `../Implementation/build/`
    // (capped to shallow directories to stay fast and deterministic).
    let mut dirs = vec![gen_dir.to_path_buf()];
    if let Some(pkg_dir) = gen_dir.parent() {
        let impl_dir = pkg_dir.join("Implementation");
        if impl_dir.is_dir() {
            dirs.push(impl_dir.clone());
            let build_dir = impl_dir.join("build");
            if build_dir.is_dir() {
                dirs.push(build_dir);
            }
        }
    }

    let mut seen: BTreeSet<PathBuf> = found.iter().cloned().collect();
    for dir in dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.is_file())
            .collect();
        paths.sort();
        for p in paths {
            if seen.contains(&p) {
                continue;
            }
            if file_has_dwarf_or_index(&p) {
                seen.insert(p.clone());
                found.push(p);
            }
        }
    }
    found
}

// ============================================================================
// `*Index.json` sidecar parser (matches `tools/rust-obj2lean/src/untrusted_index`)
// ============================================================================

#[derive(Deserialize)]
struct IndexJsonFile {
    #[serde(default)]
    functions: Vec<IndexJsonFn>,
}

#[derive(Deserialize)]
struct IndexJsonFn {
    name: String,
    #[serde(default)]
    dwarf: Option<IndexJsonDwarfFn>,
}

#[derive(Deserialize)]
struct IndexJsonDwarfFn {
    #[serde(default)]
    name: String,
    #[serde(default)]
    return_type: String,
    #[serde(default)]
    params: Vec<IndexJsonDwarfParam>,
}

#[derive(Deserialize)]
struct IndexJsonDwarfParam {
    #[serde(default)]
    name: String,
    #[serde(default)]
    c_type: String,
    #[serde(default)]
    byte_size: Option<u64>,
    #[serde(default)]
    entry_location: Option<String>,
}

fn parse_entry_reg_name(loc: &str) -> Option<u8> {
    let tok = loc.split_whitespace().next()?;
    let num = tok
        .strip_prefix('x')
        .or_else(|| tok.strip_prefix('X'))
        .or_else(|| tok.strip_prefix('w'))
        .or_else(|| tok.strip_prefix('W'))?;
    let idx: u8 = num.parse().ok()?;
    if idx <= 8 { Some(idx) } else { None }
}

fn is_float_type_name(ty: &str) -> bool {
    let t = ty.trim();
    matches!(
        t,
        "float" | "double" | "long double" | "f32" | "f64" | "_Float16" | "__fp16"
    )
}

fn parse_index_json(text: &str, source_label: &str) -> Result<DwarfIndex> {
    let parsed: IndexJsonFile = serde_json::from_str(text)?;
    let mut index = DwarfIndex::default();
    for f in parsed.functions {
        let Some(dw) = f.dwarf else { continue };
        // Guard against line-tables-only or empty entries.
        if dw.return_type.is_empty() && dw.params.is_empty() {
            continue;
        }
        let mut arg_regs = Vec::new();
        let mut arg_names = Vec::new();
        let mut next_gpr: u8 = 0;
        for p in &dw.params {
            if let Some(loc) = p.entry_location.as_deref() {
                if let Some(r) = parse_entry_reg_name(loc) {
                    if !arg_regs.contains(&r) {
                        arg_regs.push(r);
                        if !p.name.is_empty() {
                            arg_names.push((r, p.name.clone()));
                        }
                    }
                    if r < 8 {
                        next_gpr = next_gpr.max(r + 1);
                    }
                    continue;
                }
            }
            if is_float_type_name(&p.c_type) {
                continue;
            }
            let nregs: u8 = match p.byte_size {
                Some(0) => 0,
                Some(9..=16) if !p.c_type.contains('*') => 2,
                _ => 1,
            };
            for k in 0..nregs {
                if next_gpr < 8 {
                    let r = next_gpr;
                    if !arg_regs.contains(&r) {
                        arg_regs.push(r);
                        if k == 0 && !p.name.is_empty() {
                            arg_names.push((r, p.name.clone()));
                        }
                    }
                    next_gpr += 1;
                }
            }
        }
        let rt = dw.return_type.trim();
        let ret_regs = if rt.is_empty() || rt == "void" || rt == "()" || is_float_type_name(rt) {
            Vec::new()
        } else if rt == "__int128" || rt == "unsigned __int128" || rt == "i128" || rt == "u128" {
            vec![0, 1]
        } else {
            vec![0]
        };
        let display_name = if !dw.name.is_empty() {
            dw.name.clone()
        } else {
            f.name.clone()
        };
        let sig = DwarfFnSig {
            display_name,
            arg_regs,
            arg_names,
            ret_regs,
            noreturn: false,
            uses_sret: false,
            is_declaration: false,
            stack_locals: Vec::new(),
            source: source_label.to_string(),
        };
        index.insert(f.name.clone(), sig.clone());
        if !dw.name.is_empty() && dw.name != f.name {
            index.insert(dw.name, sig);
        }
    }
    Ok(index)
}

// ============================================================================
// Direct ELF / `.o` DWARF parser using `object` + `gimli`
// ============================================================================

#[derive(Clone, Debug, Default)]
struct RelocMap(Rc<HashMap<usize, u64>>);

impl gimli::read::Relocate<usize> for RelocMap {
    fn relocate_address(&self, offset: usize, value: u64) -> gimli::Result<u64> {
        Ok(self.0.get(&offset).copied().unwrap_or(value))
    }

    fn relocate_offset(&self, offset: usize, value: usize) -> gimli::Result<usize> {
        Ok(self.0.get(&offset).map_or(value, |v| *v as usize))
    }
}

type Slice<'a> = gimli::EndianSlice<'a, gimli::RunTimeEndian>;
type R<'a> = gimli::RelocateReader<Slice<'a>, RelocMap>;

fn synth(sec: usize, offset: u64) -> u64 {
    ((sec as u64) << 32) | (offset & 0xffff_ffff)
}

fn is_alloc(sec: &object::Section<'_, '_>) -> bool {
    match sec.flags() {
        object::SectionFlags::Elf { sh_flags } => sh_flags & u64::from(object::elf::SHF_ALLOC) != 0,
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AbiTypeClass {
    Void,
    FloatOrVec,
    /// Passed/returned in `n` integer GPRs (`1` or `2`).
    Gpr(u8),
    /// Non-HFA composite > 16 bytes: passed by pointer (1 GPR), returned via `x8` (`sret`).
    IndirectLarge,
}

struct Die<Rd: Reader> {
    tag: DwTag,
    children: Vec<usize>,
    attrs: Vec<(DwAt, AttributeValue<Rd>)>,
}

struct UnitReader<'d, Rd: Reader<Offset = usize>> {
    dwarf: &'d gimli::Dwarf<Rd>,
    unit: &'d gimli::Unit<Rd>,
    dies: Vec<Die<Rd>>,
    by_off: HashMap<usize, usize>,
    cu_has_types: bool,
}

impl<'d, Rd: Reader<Offset = usize>> UnitReader<'d, Rd> {
    fn new(dwarf: &'d gimli::Dwarf<Rd>, unit: &'d gimli::Unit<Rd>) -> gimli::Result<Self> {
        let mut dies: Vec<Die<Rd>> = Vec::new();
        let mut by_off = HashMap::new();
        let mut stack: Vec<usize> = Vec::new();
        let mut depth: isize = 0;
        let mut cu_has_types = false;
        let mut cursor = unit.entries();
        while let Some((delta, entry)) = cursor.next_dfs()? {
            depth += delta;
            stack.truncate(depth.max(0) as usize);
            let parent = stack.last().copied();
            let idx = dies.len();
            let tag = entry.tag();
            if matches!(
                tag,
                dw::DW_TAG_base_type
                    | dw::DW_TAG_pointer_type
                    | dw::DW_TAG_structure_type
                    | dw::DW_TAG_union_type
                    | dw::DW_TAG_enumeration_type
                    | dw::DW_TAG_typedef
                    | dw::DW_TAG_formal_parameter
            ) {
                cu_has_types = true;
            }
            let mut attrs = Vec::new();
            let mut it = entry.attrs();
            while let Some(a) = it.next()? {
                attrs.push((a.name(), a.value()));
            }
            dies.push(Die {
                tag,
                children: Vec::new(),
                attrs,
            });
            if let Some(p) = parent {
                dies[p].children.push(idx);
            }
            by_off.insert(entry.offset().0, idx);
            stack.push(idx);
        }
        Ok(Self {
            dwarf,
            unit,
            dies,
            by_off,
            cu_has_types,
        })
    }

    fn attr(&self, idx: usize, at: DwAt) -> Option<AttributeValue<Rd>> {
        self.dies[idx]
            .attrs
            .iter()
            .find(|(k, _)| *k == at)
            .map(|(_, v)| v.clone())
    }

    fn attr_with_origin(&self, idx: usize, at: DwAt, depth: usize) -> Option<AttributeValue<Rd>> {
        if let Some(v) = self.attr(idx, at) {
            return Some(v);
        }
        if depth >= 4 {
            return None;
        }
        for orig_at in [dw::DW_AT_abstract_origin, dw::DW_AT_specification] {
            if let Some(orig_idx) = self.attr_die_ref(idx, orig_at) {
                if let Some(v) = self.attr_with_origin(orig_idx, at, depth + 1) {
                    return Some(v);
                }
            }
        }
        None
    }

    fn attr_string(&self, idx: usize, at: DwAt) -> Option<String> {
        let v = self.attr_with_origin(idx, at, 0)?;
        let r = self.dwarf.attr_string(self.unit, v).ok()?;
        r.to_string_lossy().ok().map(|s| s.into_owned())
    }

    fn attr_die_ref(&self, idx: usize, at: DwAt) -> Option<usize> {
        let v = self.attr(idx, at)?;
        let off = match v {
            AttributeValue::UnitRef(u) => u.0,
            AttributeValue::DebugInfoRef(d) => {
                let u = d.to_unit_offset(&self.unit.header)?;
                u.0
            }
            _ => return None,
        };
        self.by_off.get(&off).copied()
    }

    fn attr_type_ref(&self, idx: usize) -> Option<usize> {
        let v = self.attr_with_origin(idx, dw::DW_AT_type, 0)?;
        let off = match v {
            AttributeValue::UnitRef(u) => u.0,
            AttributeValue::DebugInfoRef(d) => d.to_unit_offset(&self.unit.header)?.0,
            _ => return None,
        };
        self.by_off.get(&off).copied()
    }

    fn attr_udata(&self, idx: usize, at: DwAt) -> Option<u64> {
        self.attr_with_origin(idx, at, 0)?.udata_value()
    }

    fn attr_flag(&self, idx: usize, at: DwAt) -> bool {
        matches!(
            self.attr_with_origin(idx, at, 0),
            Some(AttributeValue::Flag(true))
        )
    }

    /// Unwrap typedefs and CVR qualifiers to the underlying type DIE.
    fn strip_qualifiers(&self, mut idx: usize) -> usize {
        for _ in 0..16 {
            let tag = self.dies[idx].tag;
            if matches!(
                tag,
                dw::DW_TAG_typedef
                    | dw::DW_TAG_const_type
                    | dw::DW_TAG_volatile_type
                    | dw::DW_TAG_restrict_type
                    | dw::DW_TAG_atomic_type
            ) {
                if let Some(next) = self.attr_type_ref(idx) {
                    idx = next;
                    continue;
                }
            }
            break;
        }
        idx
    }

    /// Compute the byte size of a type DIE (following typedefs/qualifiers/arrays).
    fn type_byte_size(&self, idx: usize, depth: usize) -> Option<u64> {
        if depth > 12 {
            return None;
        }
        let idx = self.strip_qualifiers(idx);
        let tag = self.dies[idx].tag;
        if let Some(sz) = self.attr_udata(idx, dw::DW_AT_byte_size) {
            return Some(sz);
        }
        match tag {
            dw::DW_TAG_pointer_type
            | dw::DW_TAG_reference_type
            | dw::DW_TAG_rvalue_reference_type
            | dw::DW_TAG_ptr_to_member_type => Some(8),
            dw::DW_TAG_enumeration_type => self
                .attr_type_ref(idx)
                .and_then(|t| self.type_byte_size(t, depth + 1))
                .or(Some(4)),
            dw::DW_TAG_array_type => {
                let elem_sz = self
                    .attr_type_ref(idx)
                    .and_then(|t| self.type_byte_size(t, depth + 1))?;
                let mut total = elem_sz;
                for &c in &self.dies[idx].children {
                    if self.dies[c].tag == dw::DW_TAG_subrange_type {
                        if let Some(cnt) = self.attr_udata(c, dw::DW_AT_count) {
                            total = total.checked_mul(cnt)?;
                        } else if let Some(ub) = self.attr_udata(c, dw::DW_AT_upper_bound) {
                            total = total.checked_mul(ub + 1)?;
                        } else {
                            return None;
                        }
                    }
                }
                Some(total)
            }
            _ => None,
        }
    }

    /// Check if a composite type is a Homogeneous Floating-point Aggregate (1..=4 identical floats).
    fn hfa_float_elem(&self, idx: usize, depth: usize) -> Option<(u64, u64)> {
        if depth > 6 {
            return None;
        }
        let idx = self.strip_qualifiers(idx);
        match self.dies[idx].tag {
            dw::DW_TAG_base_type => {
                let enc = self.attr(idx, dw::DW_AT_encoding)?;
                if matches!(enc, AttributeValue::Encoding(dw::DW_ATE_float)) {
                    let sz = self.attr_udata(idx, dw::DW_AT_byte_size)?;
                    if matches!(sz, 2 | 4 | 8 | 16) {
                        return Some((sz, 1));
                    }
                }
                None
            }
            dw::DW_TAG_structure_type => {
                let mut elem_sz: Option<u64> = None;
                let mut count: u64 = 0;
                for &c in &self.dies[idx].children {
                    if self.dies[c].tag == dw::DW_TAG_member {
                        let mty = self.attr_type_ref(c)?;
                        let (msz, mcnt) = self.hfa_float_elem(mty, depth + 1)?;
                        match elem_sz {
                            None => elem_sz = Some(msz),
                            Some(e) if e != msz => return None,
                            _ => {}
                        }
                        count += mcnt;
                        if count > 4 {
                            return None;
                        }
                    }
                }
                elem_sz.filter(|_| count >= 1 && count <= 4).map(|e| (e, count))
            }
            _ => None,
        }
    }

    /// Classify a type DIE for AAPCS64 GPR argument/return passing.
    fn classify_type(&self, idx: usize) -> AbiTypeClass {
        let idx = self.strip_qualifiers(idx);
        let tag = self.dies[idx].tag;
        match tag {
            dw::DW_TAG_pointer_type
            | dw::DW_TAG_reference_type
            | dw::DW_TAG_rvalue_reference_type
            | dw::DW_TAG_subroutine_type => AbiTypeClass::Gpr(1),
            dw::DW_TAG_enumeration_type => AbiTypeClass::Gpr(1),
            dw::DW_TAG_base_type => {
                if let Some(AttributeValue::Encoding(enc)) = self.attr(idx, dw::DW_AT_encoding) {
                    if matches!(
                        enc,
                        dw::DW_ATE_float
                            | dw::DW_ATE_complex_float
                            | dw::DW_ATE_imaginary_float
                            | dw::DW_ATE_decimal_float
                    ) {
                        return AbiTypeClass::FloatOrVec;
                    }
                }
                match self.type_byte_size(idx, 0) {
                    Some(0) => AbiTypeClass::Void,
                    Some(1..=8) | None => AbiTypeClass::Gpr(1),
                    Some(9..=16) => AbiTypeClass::Gpr(2),
                    Some(_) => AbiTypeClass::IndirectLarge,
                }
            }
            dw::DW_TAG_structure_type | dw::DW_TAG_union_type | dw::DW_TAG_class_type => {
                if self.hfa_float_elem(idx, 0).is_some() {
                    return AbiTypeClass::FloatOrVec;
                }
                match self.type_byte_size(idx, 0) {
                    Some(0) => AbiTypeClass::Void,
                    Some(1..=8) => AbiTypeClass::Gpr(1),
                    Some(9..=16) => AbiTypeClass::Gpr(2),
                    Some(_) => AbiTypeClass::IndirectLarge,
                    None => AbiTypeClass::Gpr(1),
                }
            }
            dw::DW_TAG_array_type => {
                // In C parameters, arrays decay to pointers; as structs/locals >16B they're indirect.
                match self.type_byte_size(idx, 0) {
                    Some(0) => AbiTypeClass::Void,
                    Some(1..=8) => AbiTypeClass::Gpr(1),
                    Some(9..=16) => AbiTypeClass::Gpr(2),
                    _ => AbiTypeClass::IndirectLarge,
                }
            }
            _ => {
                match self.type_byte_size(idx, 0) {
                    Some(0) => AbiTypeClass::Void,
                    Some(1..=8) | None => AbiTypeClass::Gpr(1),
                    Some(9..=16) => AbiTypeClass::Gpr(2),
                    Some(_) => AbiTypeClass::IndirectLarge,
                }
            }
        }
    }

    /// Evaluate a simple DWARF expression to extract an AArch64 entry register `x0..x8`.
    fn expr_entry_gpr(&self, expr: gimli::Expression<Rd>) -> Option<u8> {
        let mut ops = expr.clone().operations(self.unit.encoding());
        let op = ops.next().ok()??;
        match op {
            Operation::Register { register } => {
                let r = register.0;
                if r <= 8 { Some(r as u8) } else { None }
            }
            Operation::EntryValue { expression } => {
                let mut sub = gimli::Expression(expression).operations(self.unit.encoding());
                if let Ok(Some(Operation::Register { register })) = sub.next() {
                    if register.0 <= 8 {
                        return Some(register.0 as u8);
                    }
                }
                None
            }
            _ => {
                // Fallback: try gimli evaluator for single-piece register locations.
                let mut eval = expr.evaluation(self.unit.encoding());
                if let Ok(EvaluationResult::Complete) = eval.evaluate() {
                    let pieces = eval.result();
                    if let Some(piece) = pieces.first() {
                        if let Location::Register { register } = piece.location {
                            if register.0 <= 8 {
                                return Some(register.0 as u8);
                            }
                        }
                    }
                }
                None
            }
        }
    }

    /// Extract a parameter's entry GPR (`x0..x8`) from `DW_AT_location` if available at `fn_low_pc`.
    fn param_entry_gpr(&self, param_idx: usize, fn_low_pc: Option<u64>) -> Option<u8> {
        let loc_attr = self.attr(param_idx, dw::DW_AT_location)?;
        match loc_attr {
            AttributeValue::Exprloc(expr) => self.expr_entry_gpr(expr),
            AttributeValue::LocationListsRef(_) | AttributeValue::SecOffset(_) => {
                let offset = self.dwarf.attr_locations_offset(self.unit, loc_attr).ok()??;
                let mut locs = self.dwarf.locations(self.unit, offset).ok()?;
                while let Ok(Some(entry)) = locs.next() {
                    let covers_entry = match fn_low_pc {
                        Some(low) => entry.range.begin <= low && low < entry.range.end,
                        None => true,
                    };
                    if covers_entry {
                        return self.expr_entry_gpr(entry.data);
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Extract a stack-base offset from a local variable's `DW_AT_location`.
    fn expr_stack_loc(&self, expr: gimli::Expression<Rd>) -> Option<(StackBase, i64)> {
        let mut ops = expr.operations(self.unit.encoding());
        let first = ops.next().ok()??;
        // Require a direct address expression (not a register or complex computed value).
        if ops.next().ok().flatten().is_some() {
            return None;
        }
        match first {
            Operation::FrameOffset { offset } => Some((StackBase::Fbreg, offset)),
            Operation::RegisterOffset {
                register,
                offset,
                base_type: _,
            } => match register.0 {
                31 => Some((StackBase::Sp, offset)),
                29 => Some((StackBase::Fp, offset)),
                _ => None,
            },
            _ => None,
        }
    }

    fn collect_stack_locals(&self, parent_idx: usize, out: &mut Vec<DwarfStackLocal>) {
        for &c in &self.dies[parent_idx].children {
            match self.dies[c].tag {
                dw::DW_TAG_variable => {
                    let Some(AttributeValue::Exprloc(expr)) = self.attr(c, dw::DW_AT_location)
                    else {
                        continue;
                    };
                    let Some((base, offset)) = self.expr_stack_loc(expr) else {
                        continue;
                    };
                    let Some(ty_idx) = self.attr_type_ref(c) else {
                        continue;
                    };
                    let Some(sz) = self.type_byte_size(ty_idx, 0) else {
                        continue;
                    };
                    if sz > 0 && sz <= 1_048_576 {
                        let name = self.attr_string(c, dw::DW_AT_name).unwrap_or_default();
                        out.push(DwarfStackLocal {
                            name,
                            base,
                            offset,
                            size: sz as usize,
                        });
                    }
                }
                dw::DW_TAG_lexical_block => {
                    self.collect_stack_locals(c, out);
                }
                _ => {}
            }
        }
    }

    fn subprogram_low_pc(&self, idx: usize) -> Option<u64> {
        if let Some(v) = self.attr(idx, dw::DW_AT_low_pc) {
            if let Ok(Some(addr)) = self.dwarf.attr_address(self.unit, v) {
                return Some(addr);
            }
        }
        if let Ok(mut ranges) = self.dwarf.die_ranges(
            self.unit,
            &self.unit.entry(gimli::UnitOffset(0)).ok()?,
        ) {
            let _ = ranges.next();
        }
        None
    }

    fn collect_subprograms(
        &self,
        func_syms_by_addr: &HashMap<u64, String>,
        sec_name_by_synth: &HashMap<usize, String>,
        is_relocatable: bool,
        source_label: &str,
        out: &mut DwarfIndex,
    ) {
        for idx in 0..self.dies.len() {
            if self.dies[idx].tag != dw::DW_TAG_subprogram {
                continue;
            }
            // Skip inlined abstract origins that have no concrete code or declaration.
            let is_decl = self.attr_flag(idx, dw::DW_AT_declaration);
            let low_pc = self.subprogram_low_pc(idx);
            let has_params = self.dies[idx]
                .children
                .iter()
                .any(|&c| self.dies[c].tag == dw::DW_TAG_formal_parameter);
            let has_ret_type = self.attr_type_ref(idx).is_some();
            let is_prototyped = self.attr_flag(idx, dw::DW_AT_prototyped);

            // Guard against `-gline-tables-only` / `-g1` CUs which emit subprograms with
            // zero type info and zero formal parameters.
            if !self.cu_has_types && !has_params && !has_ret_type && !is_prototyped {
                continue;
            }

            let name = self.attr_string(idx, dw::DW_AT_name).unwrap_or_default();
            let linkage_name = self
                .attr_string(idx, dw::DW_AT_linkage_name)
                .or_else(|| self.attr_string(idx, dw::DW_AT_MIPS_linkage_name));
            if name.is_empty() && linkage_name.is_none() {
                continue;
            }

            // Return type classification.
            let ret_class = self
                .attr_type_ref(idx)
                .map(|t| self.classify_type(t))
                .unwrap_or(AbiTypeClass::Void);
            let (ret_regs, uses_sret) = match ret_class {
                AbiTypeClass::Void | AbiTypeClass::FloatOrVec => (Vec::new(), false),
                AbiTypeClass::Gpr(1) => (vec![0], false),
                AbiTypeClass::Gpr(2) => (vec![0, 1], false),
                AbiTypeClass::Gpr(_) => (vec![0, 1], false),
                AbiTypeClass::IndirectLarge => (Vec::new(), true),
            };

            // Parameter registers.
            let mut arg_regs: Vec<u8> = Vec::new();
            let mut arg_names: Vec<(u8, String)> = Vec::new();
            let mut next_gpr: u8 = 0;

            // Collect parameters from this DIE, or from abstract origin if concrete DIE omits them.
            let mut param_dies: Vec<usize> = self.dies[idx]
                .children
                .iter()
                .copied()
                .filter(|&c| self.dies[c].tag == dw::DW_TAG_formal_parameter)
                .collect();
            if param_dies.is_empty() {
                if let Some(orig) = self
                    .attr_die_ref(idx, dw::DW_AT_abstract_origin)
                    .or_else(|| self.attr_die_ref(idx, dw::DW_AT_specification))
                {
                    param_dies = self.dies[orig]
                        .children
                        .iter()
                        .copied()
                        .filter(|&c| self.dies[c].tag == dw::DW_TAG_formal_parameter)
                        .collect();
                }
            }

            for p in param_dies {
                if self.attr_flag(p, dw::DW_AT_artificial) && self.attr_string(p, dw::DW_AT_name).is_none() {
                    continue;
                }
                let pname = self.attr_string(p, dw::DW_AT_name).unwrap_or_default();
                let pclass = self
                    .attr_type_ref(p)
                    .map(|t| self.classify_type(t))
                    .unwrap_or(AbiTypeClass::Gpr(1));

                // Check DWARF entry register location first (only when consistent with GPR class).
                if let Some(loc_reg) = self.param_entry_gpr(p, low_pc) {
                    if !matches!(pclass, AbiTypeClass::FloatOrVec | AbiTypeClass::Void) {
                        let span = match pclass {
                            AbiTypeClass::Gpr(2) => 2u8,
                            _ => 1u8,
                        };
                        for k in 0..span {
                            let r = loc_reg + k;
                            if r <= 8 && !arg_regs.contains(&r) {
                                arg_regs.push(r);
                                if k == 0 && !pname.is_empty() {
                                    arg_names.push((r, pname.clone()));
                                }
                            }
                        }
                        if loc_reg < 8 {
                            next_gpr = next_gpr.max((loc_reg + span).min(8));
                        }
                        continue;
                    }
                }

                let nregs = match pclass {
                    AbiTypeClass::Void | AbiTypeClass::FloatOrVec => 0u8,
                    AbiTypeClass::Gpr(1) | AbiTypeClass::IndirectLarge => 1u8,
                    AbiTypeClass::Gpr(n) => n,
                };
                for k in 0..nregs {
                    if next_gpr < 8 {
                        let r = next_gpr;
                        if !arg_regs.contains(&r) {
                            arg_regs.push(r);
                            if k == 0 && !pname.is_empty() {
                                arg_names.push((r, pname.clone()));
                            }
                        }
                        next_gpr += 1;
                    }
                }
            }

            if uses_sret {
                if let Some(pos) = arg_regs.iter().position(|&r| r == 8) {
                    if pos != 0 {
                        arg_regs.remove(pos);
                        arg_regs.insert(0, 8);
                    }
                } else {
                    arg_regs.insert(0, 8);
                }
                if let Some(pos) = arg_names.iter().position(|&(r, _)| r == 8) {
                    if pos != 0 {
                        let item = arg_names.remove(pos);
                        arg_names.insert(0, item);
                    }
                } else {
                    arg_names.insert(0, (8, "sret".to_string()));
                }
            }

            let mut stack_locals = Vec::new();
            if !is_decl {
                self.collect_stack_locals(idx, &mut stack_locals);
            }

            let noreturn = self.attr_flag(idx, dw::DW_AT_noreturn);
            let display_name = linkage_name
                .clone()
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| name.clone());

            let sig = DwarfFnSig {
                display_name,
                arg_regs,
                arg_names,
                ret_regs,
                noreturn,
                uses_sret,
                is_declaration: is_decl,
                stack_locals,
                source: source_label.to_string(),
            };

            if let Some(ln) = &linkage_name {
                out.insert(ln.clone(), sig.clone());
            }
            if !name.is_empty() {
                out.insert(name.clone(), sig.clone());
            }
            if let Some(addr) = low_pc {
                if let Some(sym) = func_syms_by_addr.get(&addr) {
                    out.insert(sym.clone(), sig.clone());
                }
                if is_relocatable {
                    let sec = (addr >> 32) as usize;
                    if let Some(sec_name) = sec_name_by_synth.get(&sec) {
                        out.insert(sec_name.clone(), sig.clone());
                        if let Some(stripped) = strip_text_prefix(sec_name) {
                            out.insert(stripped.to_string(), sig);
                        }
                    }
                }
            }
        }
    }
}

fn read_elf_dwarf_sigs(elf: &[u8], source_label: &str) -> Result<DwarfIndex> {
    let file = object::File::parse(elf)
        .map_err(|e| anyhow!("not a valid ELF/object file `{}`: {}", source_label, e))?;
    if file.section_by_name(".debug_info").is_none() {
        return Ok(DwarfIndex::default());
    }
    let endian = if file.is_little_endian() {
        gimli::RunTimeEndian::Little
    } else {
        gimli::RunTimeEndian::Big
    };
    let is_relocatable = file.kind() == object::ObjectKind::Relocatable;

    let mut data: HashMap<String, (Cow<'_, [u8]>, RelocMap)> = HashMap::new();
    for sec in file.sections() {
        let Ok(name) = sec.name() else { continue };
        if !name.starts_with(".debug_") {
            continue;
        }
        let bytes = sec.uncompressed_data().unwrap_or(Cow::Borrowed(&[]));
        let mut relocs = HashMap::new();
        if is_relocatable {
            for (off, rel) in sec.relocations() {
                let (target_sec, sym_value) = match rel.target() {
                    RelocationTarget::Symbol(si) => {
                        let Ok(sym) = file.symbol_by_index(si) else {
                            continue;
                        };
                        match sym.section() {
                            SymbolSection::Section(s) => (Some(s), sym.address()),
                            _ => (None, sym.address()),
                        }
                    }
                    RelocationTarget::Section(s) => (Some(s), 0),
                    _ => continue,
                };
                let base = match target_sec.and_then(|s| file.section_by_index(s).ok()) {
                    Some(t) if is_alloc(&t) => synth(t.index().0, sym_value),
                    _ => sym_value,
                };
                let val = base.wrapping_add(rel.addend() as u64);
                relocs.insert(off as usize, val);
            }
        }
        data.insert(name.to_string(), (bytes, RelocMap(Rc::new(relocs))));
    }

    let dwarf = gimli::Dwarf::load(|id| -> gimli::Result<R<'_>> {
        let (bytes, relocs) = data
            .get(id.name())
            .map(|(b, r)| (b.as_ref(), r.clone()))
            .unwrap_or((&[], RelocMap::default()));
        Ok(gimli::RelocateReader::new(
            gimli::EndianSlice::new(bytes, endian),
            relocs,
        ))
    })
    .map_err(|e| anyhow!("cannot load DWARF from `{}`: {}", source_label, e))?;

    let mut func_syms_by_addr: HashMap<u64, String> = HashMap::new();
    let mut sec_name_by_synth: HashMap<usize, String> = HashMap::new();
    for sec in file.sections() {
        if let Ok(name) = sec.name() {
            sec_name_by_synth.insert(sec.index().0, name.to_string());
        }
    }
    for sym in file.symbols() {
        if sym.kind() != object::SymbolKind::Text {
            continue;
        }
        if let (SymbolSection::Section(s), Ok(name)) = (sym.section(), sym.name()) {
            let addr = if is_relocatable {
                synth(s.0, sym.address())
            } else {
                sym.address()
            };
            func_syms_by_addr.entry(addr).or_insert_with(|| name.to_string());
        }
    }

    let mut out = DwarfIndex::default();
    let mut units = dwarf.units();
    while let Some(header) = units
        .next()
        .map_err(|e| anyhow!("DWARF unit header in `{}`: {}", source_label, e))?
    {
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let Ok(reader) = UnitReader::new(&dwarf, &unit) else {
            continue;
        };
        reader.collect_subprograms(
            &func_syms_by_addr,
            &sec_name_by_synth,
            is_relocatable,
            source_label,
            &mut out,
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_index_json_signatures() {
        let json = r#"{
            "functions": [
                {
                    "name": "sum_list",
                    "dwarf": {
                        "name": "sum_list",
                        "return_type": "int",
                        "params": [
                            { "name": "p", "c_type": "node_t *", "byte_size": 8, "entry_location": "x0" },
                            { "name": "unused", "c_type": "int", "byte_size": 4, "entry_location": null },
                            { "name": "k", "c_type": "uint32_t", "byte_size": 4, "entry_location": "x2" }
                        ]
                    }
                },
                {
                    "name": "clear_buf",
                    "dwarf": {
                        "name": "clear_buf",
                        "return_type": "void",
                        "params": [
                            { "name": "buf", "c_type": "uint8_t *", "byte_size": 8, "entry_location": "x0" },
                            { "name": "n", "c_type": "size_t", "byte_size": 8, "entry_location": "x1" }
                        ]
                    }
                },
                {
                    "name": "wide_ret",
                    "dwarf": {
                        "name": "wide_ret",
                        "return_type": "unsigned __int128",
                        "params": [
                            { "name": "x", "c_type": "uint64_t", "byte_size": 8, "entry_location": "x0" }
                        ]
                    }
                }
            ]
        }"#;
        let idx = parse_index_json(json, "testIndex.json").unwrap();
        let sum = idx.lookup(&["sum_list"]).unwrap();
        assert_eq!(sum.positional_arg_count(), 3);
        assert_eq!(sum.ret_regs, vec![0]);

        let clear = idx.lookup(&["clear_buf"]).unwrap();
        assert_eq!(clear.arg_regs, vec![0, 1]);
        assert!(clear.ret_regs.is_empty());

        let wide = idx.lookup(&["wide_ret"]).unwrap();
        assert_eq!(wide.arg_regs, vec![0]);
        assert_eq!(wide.ret_regs, vec![0, 1]);
    }

    #[test]
    fn line_tables_only_elf_does_not_emit_bogus_zero_arg_sigs() {
        // Checked-in fixture whose musl CUs are compiled with `-gline-tables-only`.
        let elf_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../CaseStudies/SpecDslDemo/Implementation/spec_dsl_demo.elf");
        if !elf_path.is_file() {
            return;
        }
        let idx = DwarfIndex::load_path(&elf_path).unwrap();
        // `calloc` in `-g1` DWARF has no params/return type DIEs and must NOT be recorded as 0-arg void.
        assert!(
            idx.lookup(&["calloc"]).is_none(),
            "line-tables-only CU must not produce bogus ABI signature for `calloc`"
        );
    }

    #[test]
    fn reads_real_aarch64_dwarf_object_for_args_rets_sret_noreturn_and_locals() {
        let scratch = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_dwarf_arm64_decompile");
        let _ = fs::create_dir_all(&scratch);
        let c_path = scratch.join("fixture.c");
        let o_path = scratch.join("fixture.o");
        let c_src = r#"
#include <stdint.h>
#include <stddef.h>

typedef struct { uint64_t lo; uint64_t hi; } Pair128;
typedef struct { uint64_t a; uint64_t b; uint64_t c; } Big24;

extern void sink_buf(uint64_t *p, size_t n);
extern _Noreturn void fatal_stop(int code);

uint64_t add_with_unused(uint64_t a, uint64_t unused, uint64_t c) {
    (void)unused;
    return a + c;
}

void write_void(uint64_t *dst, uint64_t val) {
    *dst = val;
}

Pair128 make_pair(uint64_t a, uint64_t b) {
    Pair128 p = { a + 1, b + 2 };
    return p;
}

Big24 make_big(uint64_t x) {
    Big24 r = { x, x + 1, x + 2 };
    return r;
}

void use_local_buf(uint64_t seed) {
    uint64_t buf[2];
    buf[0] = seed;
    buf[1] = seed ^ 1;
    sink_buf(buf, 2);
}

void guard_nonzero(uint64_t x) {
    if (x == 0) fatal_stop(1);
}
"#;
        fs::write(&c_path, c_src).unwrap();

        let compiled =
            crate::test_compile_aarch64_c(&c_path, &o_path, &["-O2", "-g", "-ffunction-sections"]);

        if !compiled {
            let _ = fs::remove_dir_all(&scratch);
            return;
        }

        let idx = DwarfIndex::load_path(&o_path).unwrap();
        let _ = fs::remove_dir_all(&scratch);

        // 1. Unused middle parameter still yields 3 args (`x0, x1, x2`) and 1 return (`x0`).
        let add = idx.lookup(&["add_with_unused", ".text.add_with_unused"]).unwrap();
        assert_eq!(add.positional_arg_count(), 3);
        assert_eq!(add.ret_regs, vec![0]);

        // 2. Void function yields `ret_regs = []` and 2 args.
        let wv = idx.lookup(&["write_void"]).unwrap();
        assert_eq!(wv.arg_regs, vec![0, 1]);
        assert!(wv.ret_regs.is_empty());

        // 3. 16-byte struct return yields 2 return regs (`x0, x1`).
        let pair = idx.lookup(&["make_pair"]).unwrap();
        assert_eq!(pair.arg_regs, vec![0, 1]);
        assert_eq!(pair.ret_regs, vec![0, 1]);

        // 4. 24-byte struct return uses `x8` sret at index 0 and returns void (`[]`).
        let big = idx.lookup(&["make_big"]).unwrap();
        assert!(big.uses_sret);
        assert_eq!(big.arg_regs.first(), Some(&8));
        assert!(big.arg_regs.contains(&0));
        assert!(big.ret_regs.is_empty());

        // 5. Local `uint64_t buf[2]` has 16-byte stack-local DWARF entry.
        let ulb = idx.lookup(&["use_local_buf"]).unwrap();
        assert!(
            ulb.stack_locals.iter().any(|l| l.name == "buf" && l.size == 16),
            "expected 16-byte stack local `buf`, got {:?}",
            ulb.stack_locals
        );

        // 6. External declaration `fatal_stop` marked `DW_AT_noreturn` (when emitted by compiler).
        if let Some(fsig) = idx.lookup(&["fatal_stop"]) {
            assert!(fsig.noreturn);
        }
    }
}
