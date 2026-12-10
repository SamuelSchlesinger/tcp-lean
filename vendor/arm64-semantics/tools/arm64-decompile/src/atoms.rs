// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Parser for `AtomSep.ObjLink` `*Atoms.lean` + companion `*Atoms.bin` files.

use anyhow::{Context, Result, bail};
use regex::Regex;
use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::Path;
use std::sync::LazyLock;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetRef {
    Sym { name: String, weak: bool },
    Atom { id_expr: String, sec_off: u64 },
}

impl TargetRef {
    /// Emit Lean `AtomSep.ObjLink.TargetRef` syntax:
    /// `.sym "<name>" <bool>` or `.atom <id_expr> <sec_off>`.
    pub fn to_lean(&self) -> String {
        match self {
            TargetRef::Sym { name, weak } => format!(".sym \"{}\" {}", name, weak),
            TargetRef::Atom { id_expr, sec_off } => format!(".atom {} {}", id_expr, sec_off),
        }
    }
}

impl fmt::Display for TargetRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TargetRef::Sym { name, weak } => {
                if *weak {
                    write!(f, "sym:{}(weak)", name)
                } else {
                    write!(f, "{}", name)
                }
            }
            TargetRef::Atom { id_expr, sec_off } => {
                if *sec_off == 0 {
                    write!(f, "atom:{}", id_expr)
                } else {
                    write!(f, "atom:{}:{}", id_expr, sec_off)
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum AtomBytesSource {
    Inline(Vec<u8>),
    BinSlice {
        bin_file: String,
        offset: usize,
        len: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RelocKind {
    Call26,
    Jump26,
    AdrpHi21,
    AddLo12,
    Ldst8Lo12,
    Ldst16Lo12,
    Ldst32Lo12,
    Ldst64Lo12,
    Ldst128Lo12,
    AdrGotPage,
    Ld64GotLo12Nc,
    Other(String),
}

impl RelocKind {
    /// Lean `Arm64.Obj.RelocKind` constructor syntax for supported relocations.
    pub fn to_lean(&self) -> Option<&'static str> {
        match self {
            RelocKind::Call26 => Some(".call26"),
            RelocKind::Jump26 => Some(".jump26"),
            RelocKind::AdrpHi21 => Some(".adrpHi21"),
            RelocKind::AddLo12 => Some(".addLo12"),
            RelocKind::Ldst8Lo12 => Some(".ldst8Lo12"),
            RelocKind::Ldst16Lo12 => Some(".ldst16Lo12"),
            RelocKind::Ldst32Lo12 => Some(".ldst32Lo12"),
            RelocKind::Ldst64Lo12 => Some(".ldst64Lo12"),
            RelocKind::Ldst128Lo12 => Some(".ldst128Lo12"),
            RelocKind::AdrGotPage => Some(".adrGotPage"),
            RelocKind::Ld64GotLo12Nc => Some(".ld64GotLo12Nc"),
            RelocKind::Other(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedReloc {
    pub offset: usize,
    pub kind: RelocKind,
    pub target: Option<TargetRef>,
    pub addend: i64,
}

#[derive(Debug, Clone)]
pub struct ParsedCodeAtom {
    pub ident: String,
    pub debug_name: String,
    pub namespace: Option<String>,
    pub bytes: AtomBytesSource,
    pub relocs: Vec<ParsedReloc>,
    pub has_relocs: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DataAtomKind {
    Rodata,
    Data,
    Bss,
    Other(String),
}

#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct ParsedDataAtom {
    pub ident: String,
    pub debug_name: String,
    pub namespace: Option<String>,
    pub kind: DataAtomKind,
    pub size: usize,
    pub bytes: AtomBytesSource,
    pub relocs: Vec<ParsedReloc>,
}

fn load_atom_bytes(src: &AtomBytesSource, lean_dir: &Path) -> Result<Vec<u8>> {
    match src {
        AtomBytesSource::Inline(bs) => Ok(bs.clone()),
        AtomBytesSource::BinSlice {
            bin_file,
            offset,
            len,
        } => {
            let p = lean_dir.join(bin_file);
            let data = fs::read(&p)
                .with_context(|| format!("failed to read companion binary `{}`", p.display()))?;
            let end = offset.saturating_add(*len);
            if end > data.len() {
                bail!(
                    "slice {}..{} out of bounds for `{}` ({} bytes)",
                    offset,
                    end,
                    p.display(),
                    data.len()
                );
            }
            Ok(data[*offset..end].to_vec())
        }
    }
}

impl ParsedCodeAtom {
    pub fn load_bytes(&self, lean_dir: &Path) -> Result<Vec<u8>> {
        load_atom_bytes(&self.bytes, lean_dir)
    }
}

impl ParsedDataAtom {
    #[allow(dead_code)]
    pub fn load_bytes(&self, lean_dir: &Path) -> Result<Vec<u8>> {
        load_atom_bytes(&self.bytes, lean_dir)
    }
}

/// Read-only `.rodata` byte table indexed by atom identifier and exported symbol name,
/// used for automatic AArch64 jump-table recovery without extra CLI flags.
#[derive(Debug, Clone, Default)]
pub struct RodataStore {
    by_ident: BTreeMap<String, Vec<u8>>,
    by_sym: BTreeMap<String, (String, u64)>,
}

impl RodataStore {
    /// Build a `RodataStore` from parsed `ObjDataAtom` definitions and `ExportDef`s
    /// (mapping symbol name → `(atom_ident, byte_offset)`), caching companion `.bin` reads
    /// so each sidecar binary is read at most once.
    pub fn from_parsed(
        data_atoms: &[ParsedDataAtom],
        exports: &BTreeMap<String, (String, u64)>,
        lean_dir: &Path,
    ) -> Self {
        let mut store = Self::default();
        let mut bin_cache: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for d in data_atoms {
            if d.kind != DataAtomKind::Rodata || !d.relocs.is_empty() {
                continue;
            }
            let bytes_opt = match &d.bytes {
                AtomBytesSource::Inline(bs) => Some(bs.clone()),
                AtomBytesSource::BinSlice {
                    bin_file,
                    offset,
                    len,
                } => {
                    if !bin_cache.contains_key(bin_file) {
                        if let Ok(raw) = fs::read(lean_dir.join(bin_file)) {
                            bin_cache.insert(bin_file.clone(), raw);
                        }
                    }
                    bin_cache.get(bin_file).and_then(|raw| {
                        let end = offset.saturating_add(*len);
                        raw.get(*offset..end).map(|s| s.to_vec())
                    })
                }
            };
            if let Some(bs) = bytes_opt {
                if !bs.is_empty() {
                    store.by_ident.insert(d.ident.clone(), bs);
                }
            }
        }
        for (sym, (ident, off)) in exports {
            if store.by_ident.contains_key(ident) {
                store.by_sym.insert(sym.clone(), (ident.clone(), *off));
            }
        }
        store
    }

    /// Insert an in-memory `.rodata` table atom directly (convenient in unit tests).
    pub fn insert_rodata(&mut self, ident: impl Into<String>, bytes: Vec<u8>) {
        self.by_ident.insert(ident.into(), bytes);
    }

    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.by_ident.is_empty()
    }

    /// Resolve a relocation target + addend to `(atom_ident, effective_byte_offset)`
    /// within a known `.rodata` atom.
    pub fn resolve_offset<'a>(
        &'a self,
        target: &'a TargetRef,
        addend: i64,
    ) -> Option<(&'a str, usize)> {
        let (ident, base_off): (&str, u64) = match target {
            TargetRef::Atom { id_expr, sec_off } => {
                let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
                let ident = short.strip_suffix("AtomId").unwrap_or(short);
                (ident, *sec_off)
            }
            TargetRef::Sym { name, .. } => {
                if let Some((ident, off)) = self.by_sym.get(name) {
                    (ident.as_str(), *off)
                } else {
                    (name.as_str(), 0)
                }
            }
        };
        let bytes = self.by_ident.get(ident)?;
        let eff = (base_off as i64).checked_add(addend)?;
        if eff < 0 {
            return None;
        }
        let eff_u = eff as usize;
        if eff_u <= bytes.len() {
            Some((ident, eff_u))
        } else {
            None
        }
    }

    /// Resolve a relocation target + addend to the remaining `.rodata` byte slice.
    pub fn lookup(&self, target: &TargetRef, addend: i64) -> Option<&[u8]> {
        let (ident, eff_u) = self.resolve_offset(target, addend)?;
        Some(&self.by_ident.get(ident)?[eff_u..])
    }
}

static CODE_HDR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)Atom\s*:\s*(?:AtomSep\.ObjLink\.)?CodeAtom\s*:=",
    )
    .unwrap()
});
static DATA_HDR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)Atom\s*:\s*AtomSep\.ObjLink\.ObjDataAtom\s*:=",
    )
    .unwrap()
});
static DATA_KIND_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"kind\s*:=\s*\.([A-Za-z0-9_]+)").unwrap());
static DATA_SIZE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"size\s*:=\s*(0x[0-9a-fA-F]+|\d+)").unwrap());
static NAMESPACE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^namespace\s+([A-Za-z0-9_.']+)\s*$").unwrap());
static INC_BYTES_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"include_bytes%\s+"([^"]+)"\s+(\d+)\s+(\d+)"#).unwrap());
static HEX_BYTE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"0x([0-9a-fA-F]{2})#8").unwrap());
static DEBUG_NAME_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"debugName\s*:=\s*"([^"]*)""#).unwrap());
static RELOC_ENTRY_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"\{\s*offset\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*kind\s*:=\s*\.([A-Za-z0-9_]+)\s*,\s*target\s*:=\s*([^,}]+?)(?:\s*,\s*addend\s*:=\s*\(?\s*(-?\d+)\s*\)?)?\s*\}"#,
    )
    .unwrap()
});
static SYM_TARGET_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"^\.sym\s+"([^"]+)"\s+(true|false)$"#).unwrap());
static ATOM_TARGET_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"^\.atom\s+([A-Za-z0-9_.']+)\s+(0x[0-9a-fA-F]+|\d+)$"#).unwrap()
});

fn parse_nat_or_hex(s: &str) -> Result<usize> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(usize::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn parse_u64_or_hex(s: &str) -> Result<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn parse_target_ref(raw: &str) -> Result<Option<TargetRef>> {
    let trimmed = raw
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(raw.trim())
        .trim();
    if let Some(c) = SYM_TARGET_RE.captures(trimmed) {
        Ok(Some(TargetRef::Sym {
            name: c[1].to_string(),
            weak: &c[2] == "true",
        }))
    } else if let Some(c) = ATOM_TARGET_RE.captures(trimmed) {
        let sec_off = parse_u64_or_hex(&c[2])?;
        Ok(Some(TargetRef::Atom {
            id_expr: c[1].to_string(),
            sec_off,
        }))
    } else {
        Ok(None)
    }
}

fn parse_relocs(block: &str) -> Result<Vec<ParsedReloc>> {
    let mut relocs = Vec::new();
    for caps in RELOC_ENTRY_RE.captures_iter(block) {
        let offset = parse_nat_or_hex(&caps[1])?;
        let kind = match &caps[2] {
            "call26" => RelocKind::Call26,
            "jump26" => RelocKind::Jump26,
            "adrpHi21" => RelocKind::AdrpHi21,
            "addLo12" => RelocKind::AddLo12,
            "ldst8Lo12" => RelocKind::Ldst8Lo12,
            "ldst16Lo12" => RelocKind::Ldst16Lo12,
            "ldst32Lo12" => RelocKind::Ldst32Lo12,
            "ldst64Lo12" => RelocKind::Ldst64Lo12,
            "ldst128Lo12" => RelocKind::Ldst128Lo12,
            "adrGotPage" => RelocKind::AdrGotPage,
            "ld64GotLo12Nc" => RelocKind::Ld64GotLo12Nc,
            other => RelocKind::Other(other.to_string()),
        };
        let target = parse_target_ref(&caps[3])?;
        let addend: i64 = match caps.get(4) {
            Some(m) => m.as_str().parse()?,
            None => 0,
        };
        relocs.push(ParsedReloc {
            offset,
            kind,
            target,
            addend,
        });
    }
    Ok(relocs)
}

pub fn parse_atoms_str(src: &str) -> Result<Vec<ParsedCodeAtom>> {
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut current_ns: Option<String> = None;
    let mut i = 0;
    while i < lines.len() {
        if let Some(nc) = NAMESPACE_RE.captures(lines[i].trim()) {
            current_ns = Some(nc[1].to_string());
            i += 1;
            continue;
        }
        if let Some(caps) = CODE_HDR_RE.captures(lines[i]) {
            let ident = caps[1].to_string();
            let mut block = String::new();
            i += 1;
            while i < lines.len() {
                let l = lines[i];
                block.push_str(l);
                block.push('\n');
                i += 1;
                if l.trim() == "}" || l.trim_end().ends_with("  }") {
                    break;
                }
            }
            let debug_name = DEBUG_NAME_RE
                .captures(&block)
                .map(|c| c[1].to_string())
                .unwrap_or_default();
            let bytes = if let Some(c) = INC_BYTES_RE.captures(&block) {
                AtomBytesSource::BinSlice {
                    bin_file: c[1].to_string(),
                    offset: c[2].parse()?,
                    len: c[3].parse()?,
                }
            } else {
                let mut bs = Vec::new();
                for c in HEX_BYTE_RE.captures_iter(&block) {
                    bs.push(u8::from_str_radix(&c[1], 16)?);
                }
                AtomBytesSource::Inline(bs)
            };
            let relocs = parse_relocs(&block)?;
            let has_relocs = !relocs.is_empty() || block.contains("offset :=");
            out.push(ParsedCodeAtom {
                ident,
                debug_name,
                namespace: current_ns.clone(),
                bytes,
                relocs,
                has_relocs,
            });
        } else {
            i += 1;
        }
    }
    Ok(out)
}

/// Parse all `AtomSep.ObjLink.ObjDataAtom` definitions from an `*Atoms.lean` source string.
pub fn parse_data_atoms_str(src: &str) -> Result<Vec<ParsedDataAtom>> {
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut current_ns: Option<String> = None;
    let mut i = 0;
    while i < lines.len() {
        if let Some(nc) = NAMESPACE_RE.captures(lines[i].trim()) {
            current_ns = Some(nc[1].to_string());
            i += 1;
            continue;
        }
        if let Some(caps) = DATA_HDR_RE.captures(lines[i]) {
            let ident = caps[1].to_string();
            let mut block = String::new();
            // Capture any inline body on the header line after `:=`
            if let Some(pos) = lines[i].find(":=") {
                let tail = lines[i][pos + 2..].trim();
                if !tail.is_empty() {
                    block.push_str(tail);
                    block.push('\n');
                }
            }
            let single_line_closed = block.contains('{') && block.trim_end().ends_with('}');
            i += 1;
            if !single_line_closed {
                while i < lines.len() {
                    let l = lines[i];
                    block.push_str(l);
                    block.push('\n');
                    i += 1;
                    if l.trim() == "}" || l.trim_end().ends_with("  }") {
                        break;
                    }
                }
            }
            let debug_name = DEBUG_NAME_RE
                .captures(&block)
                .map(|c| c[1].to_string())
                .unwrap_or_default();
            let kind = match DATA_KIND_RE.captures(&block).map(|c| c[1].to_string()) {
                Some(k) if k == "rodata" => DataAtomKind::Rodata,
                Some(k) if k == "data" => DataAtomKind::Data,
                Some(k) if k == "bss" => DataAtomKind::Bss,
                Some(other) => DataAtomKind::Other(other),
                None => DataAtomKind::Rodata,
            };
            let bytes = if let Some(c) = INC_BYTES_RE.captures(&block) {
                AtomBytesSource::BinSlice {
                    bin_file: c[1].to_string(),
                    offset: c[2].parse()?,
                    len: c[3].parse()?,
                }
            } else {
                let mut bs = Vec::new();
                for c in HEX_BYTE_RE.captures_iter(&block) {
                    bs.push(u8::from_str_radix(&c[1], 16)?);
                }
                AtomBytesSource::Inline(bs)
            };
            let size = DATA_SIZE_RE
                .captures(&block)
                .and_then(|c| parse_nat_or_hex(&c[1]).ok())
                .unwrap_or_else(|| match &bytes {
                    AtomBytesSource::Inline(bs) => bs.len(),
                    AtomBytesSource::BinSlice { len, .. } => *len,
                });
            let relocs = parse_relocs(&block)?;
            out.push(ParsedDataAtom {
                ident,
                debug_name,
                namespace: current_ns.clone(),
                kind,
                size,
                bytes,
                relocs,
            });
        } else {
            i += 1;
        }
    }
    Ok(out)
}

static EXPORT_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"\{\s*name\s*:=\s*"([^"]+)"\s*,\s*atom\s*:=\s*([A-Za-z0-9_.']+)\s*,\s*offset\s*:=\s*(0x[0-9a-fA-F]+|\d+)"#,
    )
    .unwrap()
});

/// Parse `ExportDef` entries (`{ name := "...", atom := fooAtomId, offset := ..., ... }`)
/// mapping exported symbol names to `(atom_ident, byte_offset)`.
pub fn parse_export_offsets(src: &str) -> BTreeMap<String, (String, u64)> {
    let mut map = BTreeMap::new();
    for caps in EXPORT_DEF_RE.captures_iter(src) {
        let Ok(off) = parse_u64_or_hex(&caps[3]) else {
            continue;
        };
        let sym = caps[1].to_string();
        let raw_id = &caps[2];
        let short = raw_id.rsplit('.').next().unwrap_or(raw_id);
        let ident = short.strip_suffix("AtomId").unwrap_or(short).to_string();
        map.entry(sym).or_insert((ident, off));
    }
    map
}

/// Parse `ExportDef` entries (`{ name := "...", atom := fooAtomId, offset := 0, ... }`) from an
/// `*Atoms.lean` source string, mapping exported symbol names to atom identifiers (without `AtomId`).
pub fn parse_export_sym_map(src: &str) -> BTreeMap<String, String> {
    parse_export_offsets(src)
        .into_iter()
        .filter(|(_, (_, off))| *off == 0)
        .map(|(sym, (ident, _))| (sym, ident))
        .collect()
}

/// Find a code atom by exact identifier (with or without `Atom` suffix), exported symbol name,
/// or `debugName` suffix; on failure, suggest close matches from the file.
pub fn find_atom_with_exports<'a>(
    atoms: &'a [ParsedCodeAtom],
    exports: &BTreeMap<String, String>,
    query: &str,
) -> Result<&'a ParsedCodeAtom> {
    let stripped = query.strip_suffix("Atom").unwrap_or(query);
    if let Some(a) = atoms.iter().find(|a| a.ident == stripped) {
        return Ok(a);
    }
    if let Some(ident) = exports.get(query).or_else(|| exports.get(stripped)) {
        if let Some(a) = atoms.iter().find(|a| a.ident == *ident) {
            return Ok(a);
        }
    }
    let matches: Vec<&ParsedCodeAtom> = atoms
        .iter()
        .filter(|a| a.debug_name == query || a.debug_name.ends_with(&format!(".{}", query)))
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => {
            let q_lower = stripped.to_ascii_lowercase();
            let mut suggestions: Vec<String> = atoms
                .iter()
                .filter(|a| {
                    a.ident.to_ascii_lowercase().contains(&q_lower)
                        || a.debug_name.to_ascii_lowercase().contains(&q_lower)
                })
                .take(8)
                .map(|a| {
                    if a.debug_name.is_empty() {
                        format!("{}Atom", a.ident)
                    } else {
                        format!("{}Atom ({})", a.ident, a.debug_name)
                    }
                })
                .collect();
            if suggestions.is_empty() {
                suggestions = atoms
                    .iter()
                    .take(8)
                    .map(|a| format!("{}Atom", a.ident))
                    .collect();
                bail!(
                    "no CodeAtom matching `{}` (file defines {} code atoms; examples: {})",
                    query,
                    atoms.len(),
                    suggestions.join(", ")
                );
            }
            bail!(
                "no CodeAtom matching `{}`; did you mean: {}?",
                query,
                suggestions.join(", ")
            )
        }
        n => bail!(
            "ambiguous atom query `{}` ({} matches: {})",
            query,
            n,
            matches
                .iter()
                .map(|a| format!("{}Atom ({})", a.ident, a.debug_name))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// Find a code atom by exact identifier (with or without `Atom` suffix) or debugName substring.
pub fn find_atom<'a>(atoms: &'a [ParsedCodeAtom], query: &str) -> Result<&'a ParsedCodeAtom> {
    find_atom_with_exports(atoms, &BTreeMap::new(), query)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_atomsep_headers() {
        let src = r#"
@[expose] def new_fnAtom : AtomSep.ObjLink.CodeAtom := {
  id := { unit := "u.o", idx := 0 }
  debugName := ".text.new_fn"
  align := 4
  bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}
@[expose] def bare_fnAtom : CodeAtom := {
  id := { unit := "u.o", idx := 1 }
  debugName := ".text.bare_fn"
  align := 4
  bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}
@[expose] def new_roAtom : AtomSep.ObjLink.ObjDataAtom := {
  id := { unit := "u.o", idx := 2 }
  debugName := ".rodata.new_ro"
  kind := .rodata
  align := 4
  size := 4
  initBytes := [0x01#8, 0x02#8, 0x03#8, 0x04#8]
  relocs := []
}
"#;
        let code = parse_atoms_str(src).unwrap();
        let code_names: Vec<&str> = code.iter().map(|a| a.ident.as_str()).collect();
        assert_eq!(code_names, vec!["new_fn", "bare_fn"]);

        let data = parse_data_atoms_str(src).unwrap();
        let data_names: Vec<&str> = data.iter().map(|a| a.ident.as_str()).collect();
        assert_eq!(data_names, vec!["new_ro"]);
    }
}
