// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Untrusted DWARF, layout-JSON, and CLI hint loader (`[OUTSIDE TCB]`).
//!
//! Reads DWARF debug info from ELF executables (`.elf`), relocatable objects (`.o`),
//! static archives (`.a`), and `rust-obj2lean` `*Index.json` sidecar files, plus
//! `spec-oracle` `LayoutProbeReport` JSON files and lightweight CLI overrides
//! (`--names`, `--struct-spec`, `--param-struct`) to supply human-readable parameter
//! names, local variable hints, and struct layouts (with nested struct flattening)
//! to `--emit-high`, `--emit-lenses`, `--emit-monadic`, and `--emit-skeleton`.

use crate::dwarf;
use anyhow::{Context, Result, bail};
use rust_obj2lean::untrusted_dwarf::{
    DwarfFunctionInfo, DwarfMember, DwarfObject, DwarfParam, DwarfTypeLayout, DwarfVarLocation,
    DwarfVariable, FoundFunction, reachable_layouts, read_elf_dwarf,
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// One field of a C/Rust struct layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldHint {
    pub name: String,
    pub offset: usize,
    pub size: usize,
}

/// Byte layout of a C/Rust struct for `--emit-lenses` and `--emit-high`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructHint {
    pub name: String,
    pub size: usize,
    pub fields: Vec<FieldHint>,
}

impl StructHint {
    /// True if this struct has at least one scalar field (`1`/`2`/`4`/`8` bytes)
    /// that `--emit-lenses` can emit a `FieldLens` for.
    pub fn has_scalar_lens_field(&self) -> bool {
        self.fields.iter().any(|f| matches!(f.size, 1 | 2 | 4 | 8))
    }
}

/// Merged untrusted naming and layout hints for a decompiled function.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DwarfHints {
    /// Ordered, sanitized Lean parameter names (index `i` corresponds to entry arg `i`).
    pub param_names: Vec<String>,
    /// Ordered source parameter type strings from DWARF (if available).
    pub param_types: Vec<String>,
    /// Local variable names keyed by DWARF variable name or location description.
    pub local_names: BTreeMap<String, String>,
    /// Struct layouts keyed by sanitized Lean `StructName`.
    pub structs: BTreeMap<String, StructHint>,
    /// Mapping from entry parameter index (`0`-based) to sanitized `StructName` for pointer params.
    pub param_structs: BTreeMap<usize, String>,
    /// Recovered DWARF5 enums and niche-packed ADTs keyed by DWARF qualified type name.
    pub enums: BTreeMap<String, crate::dwarf_enum::EnumHint>,
    /// Recovered fixed-length `[T; N]` struct fields keyed by DWARF qualified struct name.
    pub struct_arrays: BTreeMap<String, Vec<crate::dwarf_enum::ArrayFieldHint>>,
    /// Transparently unwrapped `MaybeUninit<T>` / `ManuallyDrop<T>` wrapper types (`outer -> inner`).
    pub unwrapped_maybe_uninit: BTreeMap<String, String>,
}

impl DwarfHints {
    /// Return the parameter binder name for argument index `idx`, falling back to `arg{idx}`.
    pub fn param_name(&self, idx: usize) -> String {
        self.param_names
            .get(idx)
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| format!("arg{}", idx))
    }

    /// Return a full list of `count` unique, sanitized parameter names.
    pub fn resolve_param_names(&self, count: usize) -> Vec<String> {
        let mut used: BTreeSet<String> = BTreeSet::new();
        let mut out = Vec::with_capacity(count);
        for i in 0..count {
            let base = self.param_name(i);
            let unique = make_unique_ident(&base, &mut used);
            out.push(unique);
        }
        out
    }

    /// Look up a struct layout by exact name or sanitized Lean type name.
    pub fn find_struct(&self, query: &str) -> Option<&StructHint> {
        if let Some(s) = self.structs.get(query) {
            return Some(s);
        }
        let san = sanitize_lean_type_ident(query, "Struct");
        if let Some(s) = self.structs.get(&san) {
            return Some(s);
        }
        self.structs
            .values()
            .find(|s| s.name.eq_ignore_ascii_case(query) || s.name.eq_ignore_ascii_case(&san))
    }

    /// Number of structs in `self.structs` with at least one scalar lens field.
    #[allow(dead_code)]
    pub fn lens_eligible_struct_count(&self) -> usize {
        self.structs
            .values()
            .filter(|s| s.has_scalar_lens_field())
            .count()
    }

    /// True if at least one parameter maps to a lens-eligible struct in `self.structs`.
    pub fn has_param_struct_lens(&self) -> bool {
        self.param_structs
            .values()
            .any(|sname| self.find_struct(sname).is_some_and(StructHint::has_scalar_lens_field))
    }

    /// Look up fixed-length `[T; N]` array fields for a struct by exact key, sanitized Lean type
    /// name, or DWARF qualified suffix.
    pub fn find_struct_arrays(&self, query: &str) -> Option<&[crate::dwarf_enum::ArrayFieldHint]> {
        if let Some(v) = self.struct_arrays.get(query) {
            return Some(v.as_slice());
        }
        let san = sanitize_lean_type_ident(query, "Struct");
        if let Some(v) = self.struct_arrays.get(&san) {
            return Some(v.as_slice());
        }
        self.struct_arrays
            .iter()
            .find(|(k, _)| {
                sanitize_lean_type_ident(k, "Struct").eq_ignore_ascii_case(&san)
                    || crate::dwarf_enum::sanitize_enum_type_name(k).eq_ignore_ascii_case(&san)
            })
            .map(|(_, v)| v.as_slice())
    }

    /// Merge extended DWARF5 type information (enums, fixed `[T; N]` struct arrays, and unwrapped
    /// `MaybeUninit<T>` mappings) into `self`, preferring complete definitions over declarations.
    pub fn merge_extended_dwarf(&mut self, ext: crate::dwarf_enum::DwarfExtendedTypes) {
        let mut cur = crate::dwarf_enum::DwarfExtendedTypes {
            enums: std::mem::take(&mut self.enums),
            struct_arrays: std::mem::take(&mut self.struct_arrays),
            unwrapped_maybe_uninit: std::mem::take(&mut self.unwrapped_maybe_uninit),
        };
        cur.merge(ext);
        self.enums = cur.enums;
        self.struct_arrays = cur.struct_arrays;
        self.unwrapped_maybe_uninit = cur.unwrapped_maybe_uninit;
    }
}

/// Reserved Lean 4 keywords and internal VDec binder names that must not be shadowed by params.
const RESERVED_LEAN_IDENTS: &[&str] = &[
    "def",
    "theorem",
    "lemma",
    "let",
    "in",
    "if",
    "then",
    "else",
    "match",
    "with",
    "fun",
    "do",
    "by",
    "where",
    "end",
    "namespace",
    "open",
    "section",
    "structure",
    "inductive",
    "class",
    "instance",
    "import",
    "public",
    "private",
    "protected",
    "module",
    "return",
    "for",
    "while",
    "have",
    "show",
    "from",
    "at",
    "type",
    "Type",
    "Prop",
    "Sort",
    "true",
    "false",
    "some",
    "none",
    "abbrev",
    "axiom",
    "opaque",
    "mutual",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "deriving",
    "extends",
    "sorry",
    // Internal binders used by VDec generated functions:
    "ro",
    "rw",
    "mem",
    "fuel",
    "symAddr",
];

fn is_reserved_ident(s: &str) -> bool {
    RESERVED_LEAN_IDENTS.contains(&s)
}

/// Sanitize an arbitrary C/Rust variable or field name into a valid Lean 4 identifier.
pub fn sanitize_lean_ident(raw: &str, fallback: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return fallback.to_string();
    }
    let mut out = String::with_capacity(trimmed.len() + 4);
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    // Trim leading underscores if they would leave an empty or all-underscore ident.
    let all_underscores = out.chars().all(|c| c == '_');
    if out.is_empty() || all_underscores {
        return fallback.to_string();
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "p_");
    } else if out.starts_with('_') {
        // Avoid Lean unused-binder suppression semantics on leading `_`.
        let stripped = out.trim_start_matches('_');
        if stripped.is_empty() || stripped.starts_with(|c: char| c.is_ascii_digit()) {
            out = format!("p{}", out);
        } else {
            out = stripped.to_string();
        }
    }
    if is_reserved_ident(&out) {
        out.push_str("_arg");
    }
    out
}

/// Sanitize a C/Rust struct/type name into a valid PascalCase Lean type identifier.
pub fn sanitize_lean_type_ident(raw: &str, fallback: &str) -> String {
    let stripped = raw
        .trim()
        .strip_prefix("struct ")
        .or_else(|| raw.trim().strip_prefix("union "))
        .or_else(|| raw.trim().strip_prefix("class "))
        .unwrap_or(raw.trim())
        .trim();
    // Take the final path component for Rust paths like `my_crate::Widget`.
    let tail = stripped.rsplit("::").next().unwrap_or(stripped);
    // Drop generic params if any (e.g. `Vec<u32>` -> `Vec_u32`).
    let mut words: Vec<String> = Vec::new();
    let mut cur = String::new();
    for ch in tail.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch);
        } else if !cur.is_empty() {
            words.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        words.push(cur);
    }
    if words.is_empty() {
        return fallback.to_string();
    }
    let mut out = String::new();
    for w in words {
        let mut chars = w.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.push_str(chars.as_str());
        }
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, 'S');
    }
    if is_reserved_ident(&out) {
        out.push_str("Struct");
    }
    out
}

fn make_unique_ident(base: &str, used: &mut BTreeSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut n = 1usize;
    loop {
        let cand = format!("{}_{}", base, n);
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

/// Parse `--names a,b,c` into sanitized, deduplicated Lean identifiers.
pub fn parse_names_override(raw: &str) -> Vec<String> {
    let mut used = BTreeSet::new();
    raw.split(',')
        .enumerate()
        .filter_map(|(i, tok)| {
            let t = tok.trim();
            if t.is_empty() {
                None
            } else {
                let fallback = format!("arg{}", i);
                let san = sanitize_lean_ident(t, &fallback);
                Some(make_unique_ident(&san, &mut used))
            }
        })
        .collect()
}

fn parse_usize_or_hex(s: &str) -> Result<usize> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        usize::from_str_radix(hex, 16).with_context(|| format!("invalid hex integer `{}`", s))
    } else {
        t.parse::<usize>()
            .with_context(|| format!("invalid integer `{}`", s))
    }
}

fn parse_field_type_size(ty: &str) -> Result<usize> {
    match ty.trim() {
        "u8" | "i8" | "bool" | "char" | "byte" => Ok(1),
        "u16" | "i16" | "short" => Ok(2),
        "u32" | "i32" | "int" | "f32" => Ok(4),
        "u64" | "i64" | "usize" | "isize" | "ptr" | "long" | "f64" => Ok(8),
        "u128" | "i128" => Ok(16),
        other => {
            let n = parse_usize_or_hex(other).with_context(|| {
                format!(
                    "invalid field type/size `{}` (expected u8/u16/u32/u64/i8/i16/i32/i64/usize/ptr or byte count)",
                    other
                )
            })?;
            if n == 0 {
                bail!("field size must be > 0");
            }
            Ok(n)
        }
    }
}

/// Parse lightweight CLI `--struct-spec` syntax:
/// `StructName:field1@0:u32,field2@4:u64`
/// (optionally `StructName(size):...` to force an explicit total struct size).
pub fn parse_struct_spec(raw: &str) -> Result<StructHint> {
    let (head, body) = raw.split_once(':').ok_or_else(|| {
        anyhow::anyhow!(
            "invalid --struct-spec `{}` (expected StructName:field1@0:u32,field2@4:u64)",
            raw
        )
    })?;
    let head = head.trim();
    let (raw_name, explicit_size) = if let Some(lparen) = head.find('(') {
        let rest = &head[lparen + 1..];
        let rparen = rest.find(')').ok_or_else(|| {
            anyhow::anyhow!("unclosed '(' in --struct-spec header `{}`", head)
        })?;
        let sz = parse_usize_or_hex(&rest[..rparen])?;
        (&head[..lparen], Some(sz))
    } else {
        (head, None)
    };
    let name = sanitize_lean_type_ident(raw_name, "Struct");
    if raw_name.trim().is_empty() {
        bail!("empty struct name in --struct-spec `{}`", raw);
    }

    let mut fields = Vec::new();
    let mut used_fields = BTreeSet::new();
    let mut max_end = 0usize;
    for item in body.split(',') {
        let item = item.trim();
        if item.is_empty() {
            continue;
        }
        let (fname_raw, off_ty) = item.split_once('@').ok_or_else(|| {
            anyhow::anyhow!(
                "invalid field `{}` in --struct-spec `{}` (expected field@offset:type)",
                item,
                raw
            )
        })?;
        let (off_str, ty_str) = off_ty.split_once(':').ok_or_else(|| {
            anyhow::anyhow!(
                "invalid field `{}` in --struct-spec `{}` (expected field@offset:type)",
                item,
                raw
            )
        })?;
        let offset = parse_usize_or_hex(off_str)?;
        let size = parse_field_type_size(ty_str)?;
        let fname = make_unique_ident(
            &sanitize_lean_ident(fname_raw, &format!("field_{}", offset)),
            &mut used_fields,
        );
        max_end = max_end.max(offset + size);
        fields.push(FieldHint {
            name: fname,
            offset,
            size,
        });
    }
    if fields.is_empty() {
        bail!("--struct-spec `{}` must declare at least one field", raw);
    }
    fields.sort_by_key(|f| (f.offset, f.size));
    let size = match explicit_size {
        Some(sz) => {
            if sz < max_end {
                bail!(
                    "--struct-spec `{}` explicit size {} is smaller than field end {}",
                    raw,
                    sz,
                    max_end
                );
            }
            sz
        }
        None => max_end,
    };
    Ok(StructHint { name, size, fields })
}

/// Parse `--param-struct <paramIdx>:<StructName>` (also accepting `x0:StructName`).
pub fn parse_param_struct(raw: &str) -> Result<(usize, String)> {
    let (idx_str, sname) = raw.split_once(':').ok_or_else(|| {
        anyhow::anyhow!(
            "invalid --param-struct `{}` (expected <paramIdx>:<StructName>)",
            raw
        )
    })?;
    let trimmed = idx_str.trim();
    let num_str = trimmed
        .strip_prefix('x')
        .or_else(|| trimmed.strip_prefix('X'))
        .unwrap_or(trimmed);
    let idx: usize = num_str
        .parse()
        .with_context(|| format!("invalid parameter index in --param-struct `{}`", raw))?;
    let sname = sname.trim();
    if sname.is_empty() {
        bail!("empty struct name in --param-struct `{}`", raw);
    }
    Ok((idx, sanitize_lean_type_ident(sname, "Struct")))
}

// ---------------------------------------------------------------------------
// `spec-oracle` `LayoutProbeReport` JSON loader (`--layout-json`)
// ---------------------------------------------------------------------------

#[derive(Debug, Deserialize)]
struct LayoutJsonFile {
    #[serde(default)]
    types: Vec<LayoutJsonType>,
}

#[derive(Debug, Deserialize)]
struct LayoutJsonType {
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    type_expr: Option<String>,
    #[serde(default)]
    lean_name: Option<String>,
    size: usize,
    #[serde(default, alias = "fields_in_memory_order")]
    fields: Vec<LayoutJsonField>,
}

#[derive(Debug, Deserialize)]
struct LayoutJsonField {
    name: String,
    offset: usize,
    size: usize,
}

/// Parse a `spec-oracle` `LayoutProbeReport` JSON string into `StructHint` entries.
pub fn parse_layout_json_str(json: &str) -> Result<BTreeMap<String, StructHint>> {
    let parsed: LayoutJsonFile =
        serde_json::from_str(json).context("failed to parse --layout-json as LayoutProbeReport")?;
    let mut out = BTreeMap::new();
    for ty in parsed.types {
        let raw_name = ty
            .name
            .or(ty.type_expr)
            .or(ty.lean_name)
            .unwrap_or_else(|| "Struct".to_string());
        let name = sanitize_lean_type_ident(&raw_name, "Struct");
        let mut used_fields = BTreeSet::new();
        let mut fields: Vec<FieldHint> = ty
            .fields
            .into_iter()
            .filter(|f| f.size > 0)
            .map(|f| {
                let fname = make_unique_ident(
                    &sanitize_lean_ident(&f.name, &format!("field_{}", f.offset)),
                    &mut used_fields,
                );
                FieldHint {
                    name: fname,
                    offset: f.offset,
                    size: f.size,
                }
            })
            .collect();
        fields.sort_by_key(|f| (f.offset, f.size));
        if !fields.is_empty() {
            out.insert(
                name.clone(),
                StructHint {
                    name,
                    size: ty.size,
                    fields,
                },
            );
        }
    }
    Ok(out)
}

/// Load a `--layout-json <path>` file.
pub fn load_layout_json(path: &Path) -> Result<BTreeMap<String, StructHint>> {
    let content = fs::read_to_string(path)
        .with_context(|| format!("failed to read --layout-json `{}`", path.display()))?;
    parse_layout_json_str(&content)
}

// ---------------------------------------------------------------------------
// DWARF `.o` / `.elf` / `.a` / `*Index.json` loader via `rust_obj2lean::untrusted_dwarf`
// ---------------------------------------------------------------------------

const MAX_NESTED_STRUCT_DEPTH: usize = 8;

fn lookup_layout<'a>(
    all_layouts: &'a BTreeMap<String, DwarfTypeLayout>,
    key: &str,
) -> Option<&'a DwarfTypeLayout> {
    if let Some(layout) = all_layouts.get(key) {
        return Some(layout);
    }
    all_layouts
        .values()
        .find(|l| l.typedefs.iter().any(|td| td == key))
}

fn combine_nested_prefix(prefix: &str, member_name: &str) -> String {
    let p = prefix.trim();
    let m = member_name.trim();
    if p.is_empty() {
        return m.to_string();
    }
    if m.is_empty() {
        return p.to_string();
    }
    let m_stripped = m.trim_start_matches('_');
    let m_part = if m_stripped.is_empty() { m } else { m_stripped };
    format!("{}_{}", p, m_part)
}

fn flatten_dwarf_members(
    layout: &DwarfTypeLayout,
    all_layouts: &BTreeMap<String, DwarfTypeLayout>,
    base_offset: usize,
    prefix: &str,
    depth: usize,
    visited: &mut BTreeSet<String>,
    used_fields: &mut BTreeSet<String>,
    out: &mut Vec<FieldHint>,
) {
    for m in &layout.members {
        // Skip bitfields and zero-sized members in scalar struct hints.
        if m.bit_size.is_some() || m.byte_size == 0 {
            continue;
        }
        let field_offset = base_offset.saturating_add(m.byte_offset as usize);
        let is_nested_value_struct = m.pointee.is_none() && m.array_elem_size.is_none();
        if is_nested_value_struct && depth < MAX_NESTED_STRUCT_DEPTH {
            if let Some(agg_key) = m.aggregate.as_deref() {
                if let Some(sub) = lookup_layout(all_layouts, agg_key) {
                    if sub.kind != "union"
                        && !sub.members.is_empty()
                        && !visited.contains(&sub.name)
                    {
                        let child_prefix = combine_nested_prefix(prefix, &m.name);
                        let sub_key = sub.name.clone();
                        visited.insert(sub_key.clone());
                        let before = out.len();
                        flatten_dwarf_members(
                            sub,
                            all_layouts,
                            field_offset,
                            &child_prefix,
                            depth + 1,
                            visited,
                            used_fields,
                            out,
                        );
                        visited.remove(&sub_key);
                        if out.len() > before {
                            continue;
                        }
                    }
                }
            }
        }
        let raw_name = combine_nested_prefix(prefix, &m.name);
        let fallback = format!("field_{}", field_offset);
        let fname = make_unique_ident(&sanitize_lean_ident(&raw_name, &fallback), used_fields);
        out.push(FieldHint {
            name: fname,
            offset: field_offset,
            size: m.byte_size as usize,
        });
    }
}

/// Convert a [`DwarfTypeLayout`] into a [`StructHint`], recursively flattening non-pointer
/// nested struct fields into prefixed leaf [`FieldHint`]s (`outer_inner`, offset `outer + inner`).
pub fn dwarf_layout_to_struct_hint(
    layout: &DwarfTypeLayout,
    all_layouts: &BTreeMap<String, DwarfTypeLayout>,
) -> Option<StructHint> {
    if layout.byte_size == 0 || layout.members.is_empty() {
        return None;
    }
    let preferred_name = if layout.name.contains("<anon@") {
        layout
            .typedefs
            .first()
            .map(String::as_str)
            .unwrap_or(&layout.name)
    } else if !layout.typedefs.is_empty() && layout.name.starts_with("struct ") {
        // Prefer canonical struct tag name if present, else typedef.
        &layout.name
    } else {
        &layout.name
    };
    let name = sanitize_lean_type_ident(preferred_name, "Struct");
    let mut used_fields = BTreeSet::new();
    let mut visited = BTreeSet::new();
    visited.insert(layout.name.clone());
    let mut fields = Vec::new();
    flatten_dwarf_members(
        layout,
        all_layouts,
        0,
        "",
        0,
        &mut visited,
        &mut used_fields,
        &mut fields,
    );
    if fields.is_empty() {
        return None;
    }
    fields.sort_by_key(|f| (f.offset, f.size));
    Some(StructHint {
        name,
        size: layout.byte_size as usize,
        fields,
    })
}

fn normalize_sym_candidate(s: &str) -> String {
    let s = s.trim();
    let s = dwarf::strip_text_prefix(s).unwrap_or(s);
    let s = s.strip_suffix("Atom").unwrap_or(s);
    s.to_string()
}

fn found_function_is_rich(f: &FoundFunction) -> bool {
    !f.info.params.is_empty()
        || !f.info.variables.is_empty()
        || (f.info.decl_line > 0 && !f.info.return_type.is_empty())
}

fn pick_best_match<'a>(matches: impl Iterator<Item = &'a FoundFunction>) -> Option<&'a FoundFunction> {
    let mut first: Option<&'a FoundFunction> = None;
    for f in matches {
        if found_function_is_rich(f) {
            return Some(f);
        }
        if first.is_none() {
            first = Some(f);
        }
    }
    first
}

fn match_dwarf_function<'a>(
    obj: &'a DwarfObject,
    candidates: &[&str],
) -> Option<&'a FoundFunction> {
    let norm_cands: Vec<String> = candidates
        .iter()
        .map(|c| normalize_sym_candidate(c))
        .filter(|c| !c.is_empty())
        .collect();
    if norm_cands.is_empty() {
        return pick_best_match(obj.functions.iter());
    }
    // Pass 1: exact match on ELF symbol or DWARF subprogram name (preferring rich DWARF over `-g1`).
    for cand in &norm_cands {
        if let Some(f) = pick_best_match(obj.functions.iter().filter(|f| {
            f.symbol.as_deref() == Some(cand.as_str()) || f.info.name == *cand
        })) {
            return Some(f);
        }
    }
    // Pass 2: match on demangled/path suffix after `::` or section name suffix.
    for cand in &norm_cands {
        if let Some(f) = pick_best_match(obj.functions.iter().filter(|f| {
            let info_tail = f.info.name.rsplit("::").next().unwrap_or(&f.info.name);
            let sym_tail = f
                .symbol
                .as_deref()
                .and_then(|s| s.rsplit("::").next())
                .unwrap_or("");
            let sec_tail = dwarf::strip_text_prefix(&f.section).unwrap_or(&f.section);
            info_tail == cand || sym_tail == cand || sec_tail == cand
        })) {
            return Some(f);
        }
    }
    None
}

// Permissive `*Index.json` mirror structs (tolerates both full `TargetSymbolIndex` and minimal JSON).
#[derive(Debug, Default, Deserialize)]
struct IndexJsonDwarfFile {
    #[serde(default)]
    functions: Vec<IndexJsonFnEntry>,
    #[serde(default)]
    dwarf_types: Vec<IndexJsonTypeLayout>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonFnEntry {
    #[serde(default)]
    name: String,
    #[serde(default)]
    dwarf: Option<IndexJsonFnInfo>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonFnInfo {
    #[serde(default)]
    name: String,
    #[serde(default)]
    decl_file: String,
    #[serde(default)]
    decl_line: u64,
    #[serde(default)]
    return_type: String,
    #[serde(default)]
    params: Vec<IndexJsonParam>,
    #[serde(default)]
    external: bool,
    #[serde(default)]
    language: String,
    #[serde(default)]
    exact: bool,
    #[serde(default)]
    variables: Vec<IndexJsonVariable>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonParam {
    #[serde(default)]
    name: String,
    #[serde(default)]
    c_type: String,
    #[serde(default)]
    byte_size: Option<u64>,
    #[serde(default)]
    entry_location: Option<String>,
    #[serde(default)]
    optimized_out: bool,
    #[serde(default)]
    pointee: Option<String>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonVarLocation {
    #[serde(default)]
    start: u64,
    #[serde(default)]
    end: u64,
    #[serde(default)]
    location: String,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonVariable {
    #[serde(default)]
    name: String,
    #[serde(default)]
    c_type: String,
    #[serde(default)]
    kind: String,
    #[serde(default)]
    inlined_from: String,
    #[serde(default)]
    locations: Vec<IndexJsonVarLocation>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonMember {
    #[serde(default)]
    name: String,
    #[serde(default)]
    byte_offset: u64,
    #[serde(default)]
    byte_size: u64,
    #[serde(default)]
    bit_offset: Option<u64>,
    #[serde(default)]
    bit_size: Option<u64>,
    #[serde(default)]
    c_type: String,
    #[serde(default)]
    aggregate: Option<String>,
    #[serde(default)]
    pointee: Option<String>,
    #[serde(default)]
    array_elem_size: Option<u64>,
    #[serde(default)]
    array_elem_aggregate: Option<String>,
}

#[derive(Debug, Default, Deserialize)]
struct IndexJsonTypeLayout {
    #[serde(default)]
    name: String,
    #[serde(default)]
    kind: String,
    #[serde(default)]
    byte_size: u64,
    #[serde(default)]
    alignment: u64,
    #[serde(default)]
    decl_file: String,
    #[serde(default)]
    decl_line: u64,
    #[serde(default)]
    typedefs: Vec<String>,
    #[serde(default)]
    members: Vec<IndexJsonMember>,
}

fn parse_index_json_dwarf_object(text: &str) -> Result<DwarfObject> {
    let parsed: IndexJsonDwarfFile =
        serde_json::from_str(text).context("failed to parse `*Index.json` DWARF metadata")?;
    let mut obj = DwarfObject::default();
    for f in parsed.functions {
        let Some(dw) = f.dwarf else { continue };
        let fn_name = if !dw.name.is_empty() {
            dw.name
        } else {
            f.name.clone()
        };
        let info = DwarfFunctionInfo {
            name: fn_name,
            decl_file: dw.decl_file,
            decl_line: dw.decl_line,
            return_type: dw.return_type,
            params: dw
                .params
                .into_iter()
                .map(|p| DwarfParam {
                    name: p.name,
                    c_type: p.c_type,
                    byte_size: p.byte_size,
                    entry_location: p.entry_location,
                    optimized_out: p.optimized_out,
                    pointee: p.pointee,
                })
                .collect(),
            external: dw.external,
            language: dw.language,
            exact: dw.exact,
            lines: Vec::new(),
            variables: dw
                .variables
                .into_iter()
                .map(|v| DwarfVariable {
                    name: v.name,
                    c_type: v.c_type,
                    kind: v.kind,
                    inlined_from: v.inlined_from,
                    locations: v
                        .locations
                        .into_iter()
                        .map(|loc| DwarfVarLocation {
                            start: loc.start,
                            end: loc.end,
                            location: loc.location,
                        })
                        .collect(),
                })
                .collect(),
        };
        obj.functions.push(FoundFunction {
            section: String::new(),
            section_offset: 0,
            size: 0,
            symbol: (!f.name.is_empty()).then_some(f.name),
            info,
        });
    }
    for ty in parsed.dwarf_types {
        if ty.name.is_empty() {
            continue;
        }
        let kind = if ty.kind.is_empty() {
            "struct".to_string()
        } else {
            ty.kind
        };
        let layout = DwarfTypeLayout {
            name: ty.name.clone(),
            kind,
            byte_size: ty.byte_size,
            alignment: ty.alignment,
            decl_file: ty.decl_file,
            decl_line: ty.decl_line,
            typedefs: ty.typedefs,
            members: ty
                .members
                .into_iter()
                .map(|m| DwarfMember {
                    name: m.name,
                    byte_offset: m.byte_offset,
                    byte_size: m.byte_size,
                    bit_offset: m.bit_offset,
                    bit_size: m.bit_size,
                    c_type: m.c_type,
                    aggregate: m.aggregate,
                    pointee: m.pointee,
                    array_elem_size: m.array_elem_size,
                    array_elem_aggregate: m.array_elem_aggregate,
                })
                .collect(),
        };
        obj.layouts.entry(ty.name).or_insert(layout);
    }
    Ok(obj)
}

/// Load a [`DwarfObject`] from raw `.elf`, `.o`, or `.a` archive bytes.
pub fn load_dwarf_object_from_bytes(bytes: &[u8], source_label: &str) -> Result<DwarfObject> {
    if dwarf::is_archive_bytes(bytes) {
        let members = dwarf::extract_archive_members(bytes, source_label)?;
        let mut merged = DwarfObject::default();
        for (_member_name, data) in members {
            if !data.starts_with(b"\x7fELF") {
                continue;
            }
            if let Ok(part) = read_elf_dwarf(data) {
                merged.merge(part);
            }
        }
        return Ok(merged);
    }
    read_elf_dwarf(bytes)
        .with_context(|| format!("failed to read DWARF from `{}`", source_label))
}

/// Load a [`DwarfObject`] from a `.elf`, `.o`, `.a` archive, or `*Index.json` file.
pub fn load_dwarf_object_from_path(path: &Path) -> Result<DwarfObject> {
    let label = path.display().to_string();
    if dwarf::is_json_path(path) {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read DWARF index `{}`", path.display()))?;
        let mut merged = parse_index_json_dwarf_object(&text)
            .with_context(|| format!("failed to parse `*Index.json` `{}`", path.display()))?;
        let linked = dwarf::resolve_index_json_linked_paths(path, &text);
        for linked_path in &linked {
            if let Ok(part) = load_dwarf_object_from_path(linked_path) {
                merged.merge(part);
            }
        }
        // If `*Index.json` carries no struct layouts or functions and didn't specify linked paths,
        // fall back to sibling `.elf`/`.o`/`.a` binaries via `dwarf.rs`.
        if merged.layouts.is_empty() && linked.is_empty() {
            for sibling in dwarf::discover_sibling_dwarf_binaries(path) {
                if let Ok(part) = load_dwarf_object_from_path(&sibling) {
                    merged.merge(part);
                }
            }
        }
        return Ok(merged);
    }
    let bytes =
        fs::read(path).with_context(|| format!("failed to read --dwarf `{}`", path.display()))?;
    load_dwarf_object_from_bytes(&bytes, &label)
}

/// Load and merge [`DwarfObject`]s from explicit (`--dwarf`) and auto-discovered paths.
///
/// Explicit paths take priority and fail hard if missing or unreadable. Auto-discovered paths
/// fill in fallback definitions and skip gracefully with a warning if unreadable or malformed.
pub fn load_dwarf_object_from_sources(
    explicit_paths: &[&Path],
    auto_paths: &[&Path],
) -> Result<(DwarfObject, Vec<String>)> {
    let mut merged = DwarfObject::default();
    let mut warnings = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();

    for &p in explicit_paths {
        let pb = p.to_path_buf();
        if !seen.insert(pb) {
            continue;
        }
        let part = load_dwarf_object_from_path(p)?;
        merged.merge(part);
    }

    for &p in auto_paths {
        let pb = p.to_path_buf();
        if !seen.insert(pb) {
            continue;
        }
        match load_dwarf_object_from_path(p) {
            Ok(part) => merged.merge(part),
            Err(e) => warnings.push(format!(
                "skipping auto-discovered DWARF `{}`: {}",
                p.display(),
                e
            )),
        }
    }

    Ok((merged, warnings))
}

/// Count `(non_union_structs, lens_eligible_structs)` across all layouts in `obj`.
pub fn count_lens_eligible_structs(obj: &DwarfObject) -> (usize, usize) {
    let mut total_structs = 0usize;
    let mut lens_eligible = 0usize;
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    for layout in obj.layouts.values() {
        if layout.kind == "union" {
            continue;
        }
        let Some(sh) = dwarf_layout_to_struct_hint(layout, &obj.layouts) else {
            continue;
        };
        if !seen_names.insert(sh.name.clone()) {
            continue;
        }
        total_structs += 1;
        if sh.has_scalar_lens_field() {
            lens_eligible += 1;
        }
    }
    (total_structs, lens_eligible)
}

/// Extract [`DwarfHints`] from a loaded [`DwarfObject`] for a function matching `fn_candidates`.
pub fn hints_from_dwarf_object(
    obj: &DwarfObject,
    fn_candidates: &[&str],
    extra_struct_queries: &[String],
) -> DwarfHints {
    let mut hints = DwarfHints::default();
    let mut raw_key_to_sanitized: BTreeMap<String, String> = BTreeMap::new();

    if let Some(found) = match_dwarf_function(obj, fn_candidates) {
        let mut used_params = BTreeSet::new();
        for (idx, p) in found.info.params.iter().enumerate() {
            let fallback = format!("arg{}", idx);
            let san = make_unique_ident(&sanitize_lean_ident(&p.name, &fallback), &mut used_params);
            hints.param_names.push(san);
            hints.param_types.push(p.c_type.clone());
        }
        for v in &found.info.variables {
            if v.kind == "local" && !v.name.is_empty() {
                let san = sanitize_lean_ident(&v.name, "local");
                hints.local_names.insert(v.name.clone(), san.clone());
                for loc in &v.locations {
                    if !loc.location.is_empty() {
                        hints
                            .local_names
                            .entry(loc.location.clone())
                            .or_insert_with(|| san.clone());
                    }
                }
            }
        }
        let reachable = reachable_layouts([&found.info], &obj.layouts, 2);
        for layout in &reachable {
            if layout.kind == "union" {
                continue;
            }
            if let Some(sh) = dwarf_layout_to_struct_hint(layout, &obj.layouts) {
                raw_key_to_sanitized.insert(layout.name.clone(), sh.name.clone());
                for td in &layout.typedefs {
                    raw_key_to_sanitized.insert(td.clone(), sh.name.clone());
                }
                hints.structs.entry(sh.name.clone()).or_insert(sh);
            }
        }
        for (idx, p) in found.info.params.iter().enumerate() {
            if let Some(pointee) = &p.pointee {
                if let Some(sname) = raw_key_to_sanitized.get(pointee) {
                    hints.param_structs.insert(idx, sname.clone());
                }
            }
        }
    }

    // Also include any structs explicitly queried (e.g. via `--param-struct`) or all user structs
    // if no reachable layouts were found.
    let need_all = hints.structs.is_empty();
    for layout in obj.layouts.values() {
        if layout.kind == "union" {
            continue;
        }
        let Some(sh) = dwarf_layout_to_struct_hint(layout, &obj.layouts) else {
            continue;
        };
        let queried = extra_struct_queries.iter().any(|q| {
            q.eq_ignore_ascii_case(&sh.name)
                || q.eq_ignore_ascii_case(&layout.name)
                || layout.typedefs.iter().any(|td| td.eq_ignore_ascii_case(q))
        });
        if need_all || queried {
            hints.structs.entry(sh.name.clone()).or_insert(sh);
        }
    }

    hints
}

fn load_dwarf_bundle_from_bytes(
    bytes: &[u8],
    source_label: &str,
) -> Result<(DwarfObject, crate::dwarf_enum::DwarfExtendedTypes)> {
    let obj = load_dwarf_object_from_bytes(bytes, source_label)?;
    let ext = crate::dwarf_enum::extract_extended_dwarf_from_bytes(bytes);
    Ok((obj, ext))
}

fn load_dwarf_bundle_from_path(
    path: &Path,
) -> Result<(DwarfObject, crate::dwarf_enum::DwarfExtendedTypes)> {
    let label = path.display().to_string();
    if dwarf::is_json_path(path) {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read DWARF index `{}`", path.display()))?;
        let mut merged_obj = parse_index_json_dwarf_object(&text)
            .with_context(|| format!("failed to parse `*Index.json` `{}`", path.display()))?;
        let mut merged_ext = crate::dwarf_enum::DwarfExtendedTypes::default();
        let linked = dwarf::resolve_index_json_linked_paths(path, &text);
        for linked_path in &linked {
            if let Ok((part_obj, part_ext)) = load_dwarf_bundle_from_path(linked_path) {
                merged_obj.merge(part_obj);
                merged_ext.merge(part_ext);
            }
        }
        if merged_obj.layouts.is_empty() && linked.is_empty() {
            for sibling in dwarf::discover_sibling_dwarf_binaries(path) {
                if let Ok((part_obj, part_ext)) = load_dwarf_bundle_from_path(&sibling) {
                    merged_obj.merge(part_obj);
                    merged_ext.merge(part_ext);
                }
            }
        }
        return Ok((merged_obj, merged_ext));
    }
    let bytes =
        fs::read(path).with_context(|| format!("failed to read --dwarf `{}`", path.display()))?;
    load_dwarf_bundle_from_bytes(&bytes, &label)
}

fn load_dwarf_bundle_from_sources(
    explicit_paths: &[&Path],
    auto_paths: &[&Path],
) -> Result<(DwarfObject, crate::dwarf_enum::DwarfExtendedTypes, Vec<String>)> {
    let mut merged_obj = DwarfObject::default();
    let mut merged_ext = crate::dwarf_enum::DwarfExtendedTypes::default();
    let mut warnings = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();

    for &p in explicit_paths {
        let pb = p.to_path_buf();
        if !seen.insert(pb) {
            continue;
        }
        let (part_obj, part_ext) = load_dwarf_bundle_from_path(p)?;
        merged_obj.merge(part_obj);
        merged_ext.merge(part_ext);
    }

    for &p in auto_paths {
        let pb = p.to_path_buf();
        if !seen.insert(pb) {
            continue;
        }
        match load_dwarf_bundle_from_path(p) {
            Ok((part_obj, part_ext)) => {
                merged_obj.merge(part_obj);
                merged_ext.merge(part_ext);
            }
            Err(e) => warnings.push(format!(
                "skipping auto-discovered DWARF `{}`: {}",
                p.display(),
                e
            )),
        }
    }

    Ok((merged_obj, merged_ext, warnings))
}

/// Extract [`DwarfHints`] from raw `.elf`, `.o`, or `.a` archive bytes for a function matching
/// `fn_candidates`.
#[allow(dead_code)]
pub fn load_dwarf_hints_bytes(
    bytes: &[u8],
    fn_candidates: &[&str],
    extra_struct_queries: &[String],
) -> Result<DwarfHints> {
    let (obj, ext) = load_dwarf_bundle_from_bytes(bytes, "<bytes>")?;
    let mut hints = hints_from_dwarf_object(&obj, fn_candidates, extra_struct_queries);
    hints.merge_extended_dwarf(ext);
    Ok(hints)
}

/// Load [`DwarfHints`] from a `.o`, `.elf`, `.a` archive, or `*Index.json` file.
#[allow(dead_code)]
pub fn load_dwarf_hints(
    path: &Path,
    fn_candidates: &[&str],
    extra_struct_queries: &[String],
) -> Result<DwarfHints> {
    let (obj, ext) = load_dwarf_bundle_from_path(path)?;
    let mut hints = hints_from_dwarf_object(&obj, fn_candidates, extra_struct_queries);
    hints.merge_extended_dwarf(ext);
    Ok(hints)
}

/// Alias for [`load_dwarf_hints`] supporting `.elf`, `.o`, `.a`, and `*Index.json`.
#[allow(dead_code)]
pub fn load_dwarf_hints_from_path(
    path: &Path,
    fn_candidates: &[&str],
    extra_struct_queries: &[String],
) -> Result<DwarfHints> {
    load_dwarf_hints(path, fn_candidates, extra_struct_queries)
}

/// Load merged [`DwarfHints`] from explicit and auto-discovered DWARF sources.
pub fn load_from_dwarf_sources(
    explicit_paths: &[&Path],
    auto_paths: &[&Path],
    fn_candidates: &[&str],
    extra_struct_queries: &[String],
) -> Result<(DwarfHints, Vec<String>)> {
    let (obj, ext, warnings) = load_dwarf_bundle_from_sources(explicit_paths, auto_paths)?;
    let mut hints = hints_from_dwarf_object(&obj, fn_candidates, extra_struct_queries);
    hints.merge_extended_dwarf(ext);
    Ok((hints, warnings))
}

/// CLI inputs for constructing merged [`DwarfHints`].
#[derive(Debug, Default)]
pub struct HintInputs<'a> {
    /// Legacy single explicit DWARF path (combined with `dwarf_paths` when set).
    pub dwarf_path: Option<&'a Path>,
    /// Explicit `--dwarf` paths (`.elf`/`.o`/`.a`/`*Index.json`); fail hard if missing/invalid.
    pub dwarf_paths: &'a [PathBuf],
    /// Auto-discovered DWARF paths; lower priority than explicit paths, skip gracefully on error.
    pub auto_dwarf_paths: &'a [PathBuf],
    pub dwarf_fn: Option<&'a str>,
    pub fn_candidates: Vec<&'a str>,
    pub names_override: Option<&'a str>,
    pub layout_json_path: Option<&'a Path>,
    pub struct_specs: &'a [String],
    pub param_structs: &'a [String],
}

/// Resolve and merge all hint sources in deterministic precedence order, returning any non-fatal
/// warnings from auto-discovered DWARF sources:
/// auto-DWARF < explicit `--dwarf` < `--layout-json` < `--struct-spec`, `--names` overrides
/// param names, and `--param-struct` overrides DWARF parameter pointees.
pub fn resolve_hints_with_warnings(inputs: &HintInputs<'_>) -> Result<(DwarfHints, Vec<String>)> {
    let mut parsed_param_structs: Vec<(usize, String)> = Vec::new();
    let mut queried_structs: Vec<String> = Vec::new();
    for raw in inputs.param_structs {
        let (idx, sname) = parse_param_struct(raw)?;
        queried_structs.push(sname.clone());
        parsed_param_structs.push((idx, sname));
    }

    let mut explicit_paths: Vec<&Path> = Vec::new();
    if let Some(p) = inputs.dwarf_path {
        explicit_paths.push(p);
    }
    for p in inputs.dwarf_paths {
        explicit_paths.push(p.as_path());
    }
    let auto_paths: Vec<&Path> = inputs.auto_dwarf_paths.iter().map(PathBuf::as_path).collect();

    let (mut hints, warnings) = if !explicit_paths.is_empty() || !auto_paths.is_empty() {
        let mut cands: Vec<&str> = Vec::new();
        if let Some(df) = inputs.dwarf_fn {
            cands.push(df);
        }
        cands.extend(inputs.fn_candidates.iter().copied());
        load_from_dwarf_sources(&explicit_paths, &auto_paths, &cands, &queried_structs)?
    } else {
        (DwarfHints::default(), Vec::new())
    };

    if let Some(layout_path) = inputs.layout_json_path {
        let json_structs = load_layout_json(layout_path)?;
        for (k, v) in json_structs {
            hints.structs.insert(k, v);
        }
    }

    for spec in inputs.struct_specs {
        let sh = parse_struct_spec(spec)?;
        hints.structs.insert(sh.name.clone(), sh);
    }

    if let Some(names_raw) = inputs.names_override {
        let names = parse_names_override(names_raw);
        if !names.is_empty() {
            hints.param_names = names;
        }
    }

    for (idx, sname) in parsed_param_structs {
        hints.param_structs.insert(idx, sname);
    }

    Ok((hints, warnings))
}

/// Resolve and merge all hint sources in deterministic precedence order:
/// auto-DWARF < `--dwarf` < `--layout-json` < `--struct-spec`, `--names` overrides param names,
/// and `--param-struct` overrides DWARF parameter pointees.
#[allow(dead_code)]
pub fn resolve_hints(inputs: &HintInputs<'_>) -> Result<DwarfHints> {
    let (hints, _warnings) = resolve_hints_with_warnings(inputs)?;
    Ok(hints)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn sanitize_lean_ident_handles_keywords_and_punctuation() {
        assert_eq!(sanitize_lean_ident("count", "arg0"), "count");
        assert_eq!(sanitize_lean_ident("match", "arg0"), "match_arg");
        assert_eq!(sanitize_lean_ident("fuel", "arg0"), "fuel_arg");
        assert_eq!(sanitize_lean_ident("0foo", "arg0"), "p_0foo");
        assert_eq!(sanitize_lean_ident("_ptr", "arg0"), "ptr");
        assert_eq!(sanitize_lean_ident("___", "arg0"), "arg0");
        assert_eq!(sanitize_lean_type_ident("struct point_2d", "S"), "Point2d");
        assert_eq!(sanitize_lean_type_ident("my_crate::Widget", "S"), "Widget");
    }

    #[test]
    fn parse_struct_spec_valid_and_explicit_size() {
        let sh = parse_struct_spec("Header:magic@0:u32,flags@4:u16,tag@6:u8,len@8:u64").unwrap();
        assert_eq!(sh.name, "Header");
        assert_eq!(sh.size, 16);
        assert_eq!(sh.fields.len(), 4);
        assert_eq!(
            sh.fields[0],
            FieldHint {
                name: "magic".into(),
                offset: 0,
                size: 4
            }
        );
        assert_eq!(
            sh.fields[3],
            FieldHint {
                name: "len".into(),
                offset: 8,
                size: 8
            }
        );

        let padded = parse_struct_spec("Padded(16):a@0:u32,b@8:u32").unwrap();
        assert_eq!(padded.size, 16);
        assert!(parse_struct_spec("Bad(4):a@0:u64").is_err());
    }

    #[test]
    fn parse_layout_json_supports_spec_oracle_and_simple_schemas() {
        let oracle_json = r#"{
            "target_triple": "aarch64-unknown-linux-gnu",
            "types": [
                {
                    "type_expr": "SampleVec",
                    "lean_name": "vecAt",
                    "size": 24,
                    "align": 8,
                    "fields_in_memory_order": [
                        { "name": "ptr", "rust_type": "u64", "offset": 0, "size": 8 },
                        { "name": "len", "rust_type": "usize", "offset": 8, "size": 8 },
                        { "name": "cap", "rust_type": "usize", "offset": 16, "size": 8 }
                    ]
                }
            ]
        }"#;
        let m1 = parse_layout_json_str(oracle_json).unwrap();
        let sv = m1.get("SampleVec").unwrap();
        assert_eq!(sv.size, 24);
        assert_eq!(sv.fields.len(), 3);
        assert_eq!(sv.fields[1].name, "len");
        assert_eq!(sv.fields[1].offset, 8);

        let simple_json = r#"{
            "types": [
                {
                    "name": "Pair",
                    "size": 12,
                    "fields": [
                        { "name": "lo", "offset": 0, "size": 4 },
                        { "name": "hi", "offset": 4, "size": 8 }
                    ]
                }
            ]
        }"#;
        let m2 = parse_layout_json_str(simple_json).unwrap();
        let p = m2.get("Pair").unwrap();
        assert_eq!(p.size, 12);
        assert_eq!(p.fields[0].size, 4);
        assert_eq!(p.fields[1].offset, 4);
    }

    #[test]
    fn load_dwarf_from_clang_aarch64_object() {
        let tmp_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test-tmp/dwarf_hints_test");
        fs::create_dir_all(&tmp_dir).unwrap();
        let c_path = tmp_dir.join("sample.c");
        let o_path = tmp_dir.join("sample.o");

        let c_src = r#"
#include <stdint.h>

struct Counter {
    uint32_t tag;
    uint32_t flags;
    uint64_t total;
};

uint64_t bump_counter(struct Counter *ctr, uint64_t delta) {
    uint64_t next = ctr->total + delta;
    ctr->total = next;
    ctr->tag = ctr->tag + 1u;
    return next;
}
"#;
        fs::write(&c_path, c_src).unwrap();
        let compiled = crate::test_compile_aarch64_c(&c_path, &o_path, &["-g", "-O2"]);
        if !compiled {
            let _ = fs::remove_file(&c_path);
            return;
        }

        let hints = load_dwarf_hints(&o_path, &["bump_counter"], &[]).unwrap();
        assert_eq!(hints.param_names, vec!["ctr".to_string(), "delta".to_string()]);
        assert_eq!(
            hints.param_structs.get(&0).map(String::as_str),
            Some("Counter")
        );

        let ctr = hints
            .find_struct("Counter")
            .expect("Counter struct layout should be extracted from DWARF");
        assert_eq!(ctr.size, 16);
        assert_eq!(
            ctr.fields,
            vec![
                FieldHint {
                    name: "tag".into(),
                    offset: 0,
                    size: 4
                },
                FieldHint {
                    name: "flags".into(),
                    offset: 4,
                    size: 4
                },
                FieldHint {
                    name: "total".into(),
                    offset: 8,
                    size: 8
                },
            ]
        );

        let _ = fs::remove_file(&c_path);
        let _ = fs::remove_file(&o_path);
    }

    fn build_unix_archive(members: &[(&str, &[u8])]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"!<arch>\n");
        for (name, data) in members {
            let mut name_field = format!("{}/", name);
            if name_field.len() > 16 {
                name_field.truncate(16);
            }
            let header = format!(
                "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                name_field,
                "0",
                "0",
                "0",
                "100644",
                data.len(),
            );
            assert_eq!(header.len(), 60);
            out.extend_from_slice(header.as_bytes());
            out.extend_from_slice(data);
            if data.len() % 2 == 1 {
                out.push(b'\n');
            }
        }
        out
    }

    #[test]
    fn flattens_nested_structs_recursively_and_preserves_pointers_and_unions() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "struct Point".to_string(),
            DwarfTypeLayout {
                name: "struct Point".to_string(),
                kind: "struct".to_string(),
                byte_size: 8,
                alignment: 4,
                members: vec![
                    DwarfMember {
                        name: "x".to_string(),
                        byte_offset: 0,
                        byte_size: 4,
                        c_type: "uint32_t".to_string(),
                        ..Default::default()
                    },
                    DwarfMember {
                        name: "y".to_string(),
                        byte_offset: 4,
                        byte_size: 4,
                        c_type: "uint32_t".to_string(),
                        ..Default::default()
                    },
                ],
                ..Default::default()
            },
        );
        layouts.insert(
            "struct AnonInner".to_string(),
            DwarfTypeLayout {
                name: "struct AnonInner".to_string(),
                kind: "struct".to_string(),
                byte_size: 4,
                alignment: 2,
                members: vec![
                    DwarfMember {
                        name: "lo".to_string(),
                        byte_offset: 0,
                        byte_size: 2,
                        c_type: "uint16_t".to_string(),
                        ..Default::default()
                    },
                    DwarfMember {
                        name: "hi".to_string(),
                        byte_offset: 2,
                        byte_size: 2,
                        c_type: "uint16_t".to_string(),
                        ..Default::default()
                    },
                ],
                ..Default::default()
            },
        );
        layouts.insert(
            "union RawVal".to_string(),
            DwarfTypeLayout {
                name: "union RawVal".to_string(),
                kind: "union".to_string(),
                byte_size: 8,
                alignment: 8,
                members: vec![
                    DwarfMember {
                        name: "u".to_string(),
                        byte_offset: 0,
                        byte_size: 8,
                        c_type: "uint64_t".to_string(),
                        ..Default::default()
                    },
                    DwarfMember {
                        name: "i".to_string(),
                        byte_offset: 0,
                        byte_size: 8,
                        c_type: "int64_t".to_string(),
                        ..Default::default()
                    },
                ],
                ..Default::default()
            },
        );
        let outer = DwarfTypeLayout {
            name: "struct Rect".to_string(),
            kind: "struct".to_string(),
            byte_size: 40,
            alignment: 8,
            members: vec![
                // Named nested struct #1 (reused sibling type)
                DwarfMember {
                    name: "min".to_string(),
                    byte_offset: 0,
                    byte_size: 8,
                    c_type: "struct Point".to_string(),
                    aggregate: Some("struct Point".to_string()),
                    ..Default::default()
                },
                // Named nested struct #2 (same inner type must also flatten!)
                DwarfMember {
                    name: "max".to_string(),
                    byte_offset: 8,
                    byte_size: 8,
                    c_type: "struct Point".to_string(),
                    aggregate: Some("struct Point".to_string()),
                    ..Default::default()
                },
                // Anonymous nested struct (empty member name)
                DwarfMember {
                    name: String::new(),
                    byte_offset: 16,
                    byte_size: 4,
                    c_type: "struct AnonInner".to_string(),
                    aggregate: Some("struct AnonInner".to_string()),
                    ..Default::default()
                },
                // Pointer to struct: must NOT be flattened!
                DwarfMember {
                    name: "next".to_string(),
                    byte_offset: 24,
                    byte_size: 8,
                    c_type: "struct Rect *".to_string(),
                    pointee: Some("struct Rect".to_string()),
                    ..Default::default()
                },
                // Union member: must NOT be flattened into overlapping offset-0 fields!
                DwarfMember {
                    name: "payload".to_string(),
                    byte_offset: 32,
                    byte_size: 8,
                    c_type: "union RawVal".to_string(),
                    aggregate: Some("union RawVal".to_string()),
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        layouts.insert(outer.name.clone(), outer.clone());

        let sh = dwarf_layout_to_struct_hint(&outer, &layouts).unwrap();
        assert_eq!(sh.name, "Rect");
        assert_eq!(sh.size, 40);
        assert_eq!(
            sh.fields,
            vec![
                FieldHint { name: "min_x".into(), offset: 0, size: 4 },
                FieldHint { name: "min_y".into(), offset: 4, size: 4 },
                FieldHint { name: "max_x".into(), offset: 8, size: 4 },
                FieldHint { name: "max_y".into(), offset: 12, size: 4 },
                FieldHint { name: "lo".into(), offset: 16, size: 2 },
                FieldHint { name: "hi".into(), offset: 18, size: 2 },
                FieldHint { name: "next".into(), offset: 24, size: 8 },
                FieldHint { name: "payload".into(), offset: 32, size: 8 },
            ]
        );
    }

    #[test]
    fn loads_nested_struct_from_static_archive_and_index_json_and_auto_discovery() {
        let tmp_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test-tmp/dwarf_hints_unified_test");
        let _ = fs::remove_dir_all(&tmp_dir);
        let gen_dir = tmp_dir.join("Pkg/Generated");
        let impl_dir = tmp_dir.join("Pkg/Implementation");
        fs::create_dir_all(&gen_dir).unwrap();
        fs::create_dir_all(&impl_dir).unwrap();

        // 1. Embedded `*Index.json` with nested struct layout (works even without C compiler).
        let embedded_idx = gen_dir.join("WidgetIndex.json");
        let embedded_json = r#"{
            "functions": [
                {
                    "name": "box_sum",
                    "dwarf": {
                        "name": "box_sum",
                        "return_type": "uint64_t",
                        "params": [
                            { "name": "box", "c_type": "struct Box *", "byte_size": 8, "pointee": "struct Box" },
                            { "name": "extra", "c_type": "uint64_t", "byte_size": 8 }
                        ]
                    }
                }
            ],
            "dwarf_types": [
                {
                    "name": "struct Point",
                    "kind": "struct",
                    "byte_size": 8,
                    "members": [
                        { "name": "x", "byte_offset": 0, "byte_size": 4, "c_type": "uint32_t" },
                        { "name": "y", "byte_offset": 4, "byte_size": 4, "c_type": "uint32_t" }
                    ]
                },
                {
                    "name": "struct Box",
                    "kind": "struct",
                    "byte_size": 24,
                    "members": [
                        { "name": "tag", "byte_offset": 0, "byte_size": 4, "c_type": "uint32_t" },
                        { "name": "origin", "byte_offset": 4, "byte_size": 8, "c_type": "struct Point", "aggregate": "struct Point" },
                        { "name": "area", "byte_offset": 16, "byte_size": 8, "c_type": "uint64_t" }
                    ]
                }
            ]
        }"#;
        fs::write(&embedded_idx, embedded_json).unwrap();
        let atoms_stub = gen_dir.join("WidgetAtoms.lean");
        fs::write(&atoms_stub, "-- stub\n").unwrap();

        // Auto-discovery picks up `WidgetIndex.json` and skips broken auto-discovered files gracefully.
        let broken_auto = impl_dir.join("corrupt.o");
        fs::write(&broken_auto, b"not an elf").unwrap();
        let mut auto_paths = dwarf::discover_dwarf_sources(&atoms_stub);
        assert!(auto_paths.contains(&embedded_idx));
        auto_paths.push(broken_auto.clone());

        let (hints_auto, warnings) = resolve_hints_with_warnings(&HintInputs {
            auto_dwarf_paths: &auto_paths,
            fn_candidates: vec!["box_sum"],
            ..Default::default()
        })
        .unwrap();
        assert_eq!(warnings.len(), 1, "broken auto path should warn, not fail");
        assert_eq!(hints_auto.param_names, vec!["box".to_string(), "extra".to_string()]);
        assert_eq!(hints_auto.param_structs.get(&0).map(String::as_str), Some("Box"));
        let bx = hints_auto.find_struct("Box").unwrap();
        assert_eq!(
            bx.fields,
            vec![
                FieldHint { name: "tag".into(), offset: 0, size: 4 },
                FieldHint { name: "origin_x".into(), offset: 4, size: 4 },
                FieldHint { name: "origin_y".into(), offset: 8, size: 4 },
                FieldHint { name: "area".into(), offset: 16, size: 8 },
            ]
        );

        // Missing explicit `--dwarf` path MUST still fail hard.
        let missing = tmp_dir.join("does_not_exist.o");
        assert!(
            resolve_hints(&HintInputs {
                dwarf_paths: &[missing],
                auto_dwarf_paths: &auto_paths,
                fn_candidates: vec!["box_sum"],
                ..Default::default()
            })
            .is_err()
        );

        // Explicit `--dwarf` overrides auto-discovered DWARF param names.
        let override_idx = tmp_dir.join("OverrideIndex.json");
        fs::write(
            &override_idx,
            r#"{
                "functions": [
                    {
                        "name": "box_sum",
                        "dwarf": {
                            "name": "box_sum",
                            "return_type": "uint64_t",
                            "params": [
                                { "name": "explicit_box", "c_type": "struct Box *", "byte_size": 8, "pointee": "struct Box" },
                                { "name": "explicit_extra", "c_type": "uint64_t", "byte_size": 8 }
                            ]
                        }
                    }
                ]
            }"#,
        )
        .unwrap();
        let hints_prio = resolve_hints(&HintInputs {
            dwarf_paths: &[override_idx],
            auto_dwarf_paths: &[embedded_idx.clone()],
            fn_candidates: vec!["box_sum"],
            ..Default::default()
        })
        .unwrap();
        assert_eq!(
            hints_prio.param_names,
            vec!["explicit_box".to_string(), "explicit_extra".to_string()]
        );
        // Struct layout still resolved from merged auto-discovered fallback!
        assert!(hints_prio.find_struct("Box").is_some());

        // 2. Real Clang `.o` packaged into a `.a` static archive + linked `*Index.json`.
        let c_path = impl_dir.join("nested.c");
        let o_path = impl_dir.join("nested.o");
        let c_src = r#"
#include <stdint.h>

struct Point {
    uint32_t x;
    uint32_t y;
};

struct Box {
    uint32_t tag;
    struct Point origin;
    uint64_t area;
};

uint64_t box_sum(struct Box *b, uint64_t extra) {
    return (uint64_t)b->tag + (uint64_t)b->origin.x + (uint64_t)b->origin.y + b->area + extra;
}
"#;
        fs::write(&c_path, c_src).unwrap();
        let compiled = crate::test_compile_aarch64_c(&c_path, &o_path, &["-g", "-O2"]);

        if compiled {
            let o_bytes = fs::read(&o_path).unwrap();
            let a_bytes = build_unix_archive(&[("nested.o", &o_bytes)]);
            let a_path = impl_dir.join("libnested.a");
            fs::write(&a_path, &a_bytes).unwrap();

            // Load directly from `.a` archive.
            let ar_hints = load_dwarf_hints_from_path(&a_path, &["box_sum"], &[]).unwrap();
            assert_eq!(ar_hints.param_names, vec!["b".to_string(), "extra".to_string()]);
            assert_eq!(ar_hints.param_structs.get(&0).map(String::as_str), Some("Box"));
            let ar_box = ar_hints.find_struct("Box").expect("Box from .a archive");
            assert_eq!(ar_box.size, 24);
            assert_eq!(
                ar_box.fields,
                vec![
                    FieldHint { name: "tag".into(), offset: 0, size: 4 },
                    FieldHint { name: "origin_x".into(), offset: 4, size: 4 },
                    FieldHint { name: "origin_y".into(), offset: 8, size: 4 },
                    FieldHint { name: "area".into(), offset: 16, size: 8 },
                ]
            );
            assert!(ar_hints.has_param_struct_lens());
            assert!(ar_hints.lens_eligible_struct_count() >= 1);

            // Load from `*Index.json` referencing `libnested.a` via `archive_path`.
            let link_idx = impl_dir.join("LinkedIndex.json");
            fs::write(&link_idx, r#"{ "archive_path": "libnested.a" }"#).unwrap();
            let linked_hints = load_dwarf_hints_from_path(&link_idx, &["box_sum"], &[]).unwrap();
            assert_eq!(linked_hints.param_names, vec!["b".to_string(), "extra".to_string()]);
            assert_eq!(linked_hints.find_struct("Box").unwrap().fields, ar_box.fields);
        }

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn load_dwarf_hints_extracts_enums_and_struct_arrays_and_emits_lenses() {
        use crate::dwarf_enum::{
            ArrayFieldHint, DwarfExtendedTypes, EnumHint, EnumReprKind, EnumVariantHint,
        };
        use crate::lens_emit::{
            SharedLensesConfig, emit_lenses_section, emit_shared_lenses_module,
            needs_enum_lens_import,
        };

        // 1. Synthetic merge + lookup check (always executes even without an aarch64 C compiler).
        let mut synth = DwarfHints::default();
        let mut ext = DwarfExtendedTypes::default();
        ext.enums.insert(
            "demo::Mode".to_string(),
            EnumHint {
                name: "demo::Mode".to_string(),
                size: 4,
                repr: EnumReprKind::CEnum {
                    tag_offset: 0,
                    tag_size: 4,
                },
                variants: vec![
                    EnumVariantHint {
                        name: "Idle".into(),
                        discr_value: Some(0),
                        is_default_variant: false,
                        fields: vec![],
                    },
                    EnumVariantHint {
                        name: "Active".into(),
                        discr_value: Some(1),
                        is_default_variant: false,
                        fields: vec![],
                    },
                    EnumVariantHint {
                        name: "Error".into(),
                        discr_value: Some(2),
                        is_default_variant: false,
                        fields: vec![],
                    },
                ],
            },
        );
        ext.struct_arrays.insert(
            "demo::Ring".to_string(),
            vec![ArrayFieldHint {
                name: "entries".to_string(),
                offset: 8,
                elem_size: 8,
                elem_count: 4,
                elem_type_name: Some("u64".to_string()),
                is_elem_struct: false,
            }],
        );
        ext.unwrapped_maybe_uninit.insert(
            "core::mem::maybe_uninit::MaybeUninit<demo::Ring>".to_string(),
            "demo::Ring".to_string(),
        );
        synth.merge_extended_dwarf(ext);
        assert_eq!(synth.enums.len(), 1);
        assert_eq!(synth.find_struct_arrays("Ring").unwrap().len(), 1);
        assert_eq!(
            synth
                .unwrapped_maybe_uninit
                .get("core::mem::maybe_uninit::MaybeUninit<demo::Ring>")
                .map(String::as_str),
            Some("demo::Ring")
        );

        // 2. End-to-end real compiled AArch64 object (`.o`) and static archive (`.a`).
        let tmp_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test-tmp/dwarf_hints_enum_array_test");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let c_path = tmp_dir.join("enum_arr.c");
        let o_path = tmp_dir.join("enum_arr.o");

        let c_src = r#"
#include <stdint.h>

enum Color {
    COLOR_RED = 0,
    COLOR_GREEN = 1,
    COLOR_BLUE = 2
};

struct Bucket {
    uint32_t count;
    uint32_t items[4];
    uint64_t checksum;
};

uint64_t bucket_fold(struct Bucket *b, enum Color c) {
    uint64_t acc = b->checksum + (uint64_t)b->count + (uint64_t)c;
    for (uint32_t i = 0; i < 4; ++i) {
        acc += (uint64_t)b->items[i];
    }
    return acc;
}
"#;
        fs::write(&c_path, c_src).unwrap();
        let compiled = crate::test_compile_aarch64_c(&c_path, &o_path, &["-g", "-O2"]);
        if compiled {
            let o_bytes = fs::read(&o_path).unwrap();
            let o_hints = load_dwarf_hints(&o_path, &["bucket_fold"], &[]).unwrap();
            let b_hints = load_dwarf_hints_bytes(&o_bytes, &["bucket_fold"], &[]).unwrap();
            assert_eq!(o_hints.enums, b_hints.enums);
            assert_eq!(o_hints.struct_arrays, b_hints.struct_arrays);

            assert!(
                o_hints.enums.values().any(|e| e.name.contains("Color") && e.variants.len() == 3),
                "expected 3-variant Color enum in DWARF hints, got: {:?}",
                o_hints.enums
            );
            let arrs = o_hints
                .find_struct_arrays("Bucket")
                .expect("Bucket fixed array field should be extracted from DWARF");
            assert_eq!(arrs.len(), 1);
            assert_eq!(arrs[0].name, "items");
            assert_eq!(arrs[0].offset, 4);
            assert_eq!(arrs[0].elem_size, 4);
            assert_eq!(arrs[0].elem_count, 4);

            // Also verify `.a` static archive path populates the same extended DWARF fields.
            let a_bytes = build_unix_archive(&[("enum_arr.o", &o_bytes)]);
            let a_path = tmp_dir.join("libenum_arr.a");
            fs::write(&a_path, &a_bytes).unwrap();
            let a_hints = load_dwarf_hints_from_path(&a_path, &["bucket_fold"], &[]).unwrap();
            assert_eq!(a_hints.find_struct_arrays("Bucket"), Some(arrs));
            assert!(a_hints.enums.values().any(|e| e.name.contains("Color")));

            // Verify lens emission on the real compiled `DwarfHints`.
            assert!(needs_enum_lens_import(&o_hints));
            let section = emit_lenses_section(&o_hints);
            assert!(section.contains("structure Bucket where"), "{section}");
            assert!(section.contains("def Bucket.countLens : VDec.High.FieldLens (BitVec 32)"), "{section}");
            assert!(section.contains("def Bucket.itemsArrayLens : VDec.High.ArrayFieldLens where"), "{section}");
            assert!(section.contains("def Bucket.itemsLens : VDec.High.ArrayLens (BitVec 32)"), "{section}");
            assert!(section.contains("inductive Color where"), "{section}");
            assert!(section.contains("def Color.codec : VDec.High.CEnumCodec Color"), "{section}");

            let cfg = SharedLensesConfig {
                namespace: "Demo.Generated.CrateLenses",
                crate_label: "demo",
                extra_imports: &[],
            };
            let shared = emit_shared_lenses_module(&cfg, &o_hints);
            assert!(shared.contains("public import ProofLib.VDec.High.Lens"), "{shared}");
            assert!(shared.contains("public import ProofLib.VDec.High.EnumLens"), "{shared}");
            assert!(shared.contains("def Bucket.itemsArrayLens : VDec.High.ArrayFieldLens where"), "{shared}");
            assert!(shared.contains("inductive Color where"), "{shared}");
        }

        let _ = fs::remove_dir_all(&tmp_dir);
    }
}
