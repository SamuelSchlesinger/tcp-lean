// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! DWARF5 enum, niche-packed ADT, fixed `[T; N]` array, and `MaybeUninit<T>` recovery
//! (`[OUTSIDE TCB]`).
//!
//! Directly inspects DWARF5 `.debug_info` / `.debug_abbrev` / `.debug_str*` sections from ELF
//! executables (`.elf`), relocatable objects (`.o` with `.rela.debug_*` relocations), and Unix
//! static archives (`.a`) via `gimli` and `object`, without requiring `rustc_driver`.
//!
//! Recovers:
//! - C-style and fieldless Rust enums (`DW_TAG_enumeration_type` and fieldless `DW_TAG_variant_part`),
//! - 2-variant `0`/`1` flag enums (`FlagEnum`),
//! - Single-word and 16-byte two-word niche-packed enums (`Option<&T>`, `Option<NonZeroU64>`,
//!   `Option<&[u8]>`, `Option<&str>`),
//! - General tagged unions (`Result<T, E>` and multi-variant enums with payload fields),
//! - Fixed-length inline struct array fields (`[T; N]` via `DW_TAG_array_type` +
//!   `DW_TAG_subrange_type`), and
//! - Transparent `MaybeUninit<T>` / `ManuallyDrop<T>` wrapper unwrapping.
//!
//! Also emits kernel-friendly Lean 4 `inductive` + `EnumCodec` and `ArrayFieldLens` declarations
//! targeting `ProofLib.VDec.High.EnumLens`.

use crate::dwarf_hints::sanitize_lean_ident;
use gimli::{AttributeValue, DwAt, DwTag, Reader, constants as dw};
use object::read::archive::ArchiveFile;
use object::{Object, ObjectSection, ObjectSymbol, Relocation, RelocationTarget, SymbolSection};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as FmtWrite;
use std::rc::Rc;

/// Maximum recursion depth when resolving nested DWARF type DIEs (typedefs, qualifiers,
/// transparent wrappers, and nested variants).
///
/// Sized to `48` so deep non-recursive Rust types resolve without truncation while bounding
/// cyclic DWARF type graphs.
pub const MAX_TYPE_DEPTH: usize = 48;

const MAYBE_UNINIT_QUAL_PREFIX: &str = "core::mem::maybe_uninit::MaybeUninit<";
const MAYBE_UNINIT_SHORT_PREFIX: &str = "MaybeUninit<";
const MANUALLY_DROP_QUAL_PREFIX: &str = "core::mem::manually_drop::ManuallyDrop<";
const MANUALLY_DROP_SHORT_PREFIX: &str = "ManuallyDrop<";
const MAYBE_DANGLING_QUAL_PREFIX: &str = "core::mem::maybe_dangling::MaybeDangling<";
const MAYBE_DANGLING_SHORT_PREFIX: &str = "MaybeDangling<";

// ============================================================================
// Public Data Model
// ============================================================================

/// Inline fixed-length array field `[T; N]` recovered from a struct's `DW_TAG_member`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArrayFieldHint {
    pub name: String,
    pub offset: u64,
    pub elem_size: u64,
    pub elem_count: usize,
    pub elem_type_name: Option<String>,
    pub is_elem_struct: bool,
}

/// One payload field inside an enum variant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumVariantField {
    pub name: String,
    pub offset: u64,
    pub size: u64,
    pub type_name: Option<String>,
}

/// One variant of a DWARF enumeration or `DW_TAG_variant_part` ADT.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumVariantHint {
    pub name: String,
    pub discr_value: Option<u64>,
    pub is_default_variant: bool,
    pub fields: Vec<EnumVariantField>,
}

/// Classified memory / ABI representation of an enum recovered from DWARF5.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EnumReprKind {
    /// C-style or fieldless Rust enum (`DW_TAG_enumeration_type` or fieldless `DW_TAG_variant_part`).
    CEnum { tag_offset: u64, tag_size: u64 },
    /// 2-variant `0`/`1` boolean-like enum.
    FlagEnum { tag_offset: u64, tag_size: u64 },
    /// Single-word niche enum (e.g. `Option<&T>`, `Option<NonZeroU64>`), where a single value such
    /// as `0` encodes the niche variant and all other values encode the payload variant.
    SingleWordNiche {
        tag_offset: u64,
        tag_size: u64,
        niche_value: u64,
        payload_variant: String,
        niche_variant: String,
    },
    /// 16-byte two-word niche enum (e.g. `Option<&[u8]>`, `Option<&str>`), with a niche word
    /// (typically pointer at offset 0 with niche `0`) paired with a second metadata/length word.
    Packed2Niche {
        tag_offset: u64,
        tag_size: u64,
        niche_value: u64,
        payload_variant: String,
        niche_variant: String,
    },
    /// General tagged union (`Result<T, E>` or multi-variant Rust enum with discriminant + payload).
    TaggedUnion { tag_offset: u64, tag_size: u64 },
}

/// Complete recovered layout and representation of one enum / ADT type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumHint {
    pub name: String,
    pub size: u64,
    pub repr: EnumReprKind,
    pub variants: Vec<EnumVariantHint>,
}

/// Extended DWARF5 type information extracted from an ELF object or static archive.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DwarfExtendedTypes {
    /// Recovered enums and niche-packed ADTs keyed by DWARF qualified type name.
    pub enums: BTreeMap<String, EnumHint>,
    /// Fixed-length `[T; N]` struct fields keyed by DWARF qualified struct name.
    pub struct_arrays: BTreeMap<String, Vec<ArrayFieldHint>>,
    /// Transparently unwrapped `MaybeUninit<T>` types mapping outer DWARF name to inner `T` name.
    pub unwrapped_maybe_uninit: BTreeMap<String, String>,
}

impl DwarfExtendedTypes {
    /// Merge another [`DwarfExtendedTypes`] into `self`, preferring complete definitions over
    /// forward declarations or empty entries.
    pub fn merge(&mut self, other: DwarfExtendedTypes) {
        for (k, v) in other.enums {
            insert_enum_prefer_def(&mut self.enums, k, v);
        }
        for (k, v) in other.struct_arrays {
            insert_struct_arrays_prefer_rich(&mut self.struct_arrays, k, v);
        }
        for (k, v) in other.unwrapped_maybe_uninit {
            self.unwrapped_maybe_uninit.entry(k).or_insert(v);
        }
    }

    /// Look up an enum by exact qualified name, trailing `::Name` suffix, or sanitized Lean type name.
    #[allow(dead_code)]
    pub fn find_enum(&self, query: &str) -> Option<&EnumHint> {
        if let Some(e) = self.enums.get(query) {
            return Some(e);
        }
        let query_san = sanitize_enum_type_name(query);
        self.enums.values().find(|e| {
            e.name == query
                || short_type_name(&e.name) == query
                || e.name
                    .strip_suffix(query)
                    .is_some_and(|p| p.ends_with("::"))
                || sanitize_enum_type_name(&e.name) == query_san
        })
    }

    /// Look up fixed-length array fields for a struct by exact name or trailing `::Name` suffix.
    #[allow(dead_code)]
    pub fn find_struct_arrays(&self, query: &str) -> Option<&[ArrayFieldHint]> {
        if let Some(v) = self.struct_arrays.get(query) {
            return Some(v.as_slice());
        }
        self.struct_arrays
            .iter()
            .find(|(k, _)| {
                short_type_name(k) == query
                    || k.strip_suffix(query).is_some_and(|p| p.ends_with("::"))
            })
            .map(|(_, v)| v.as_slice())
    }
}

fn enum_richness(eh: &EnumHint) -> (u8, usize, usize, u64) {
    let has_size = u8::from(eh.size > 0);
    let field_count: usize = eh.variants.iter().map(|v| v.fields.len()).sum();
    (has_size, eh.variants.len(), field_count, eh.size)
}

fn insert_enum_prefer_def(map: &mut BTreeMap<String, EnumHint>, key: String, val: EnumHint) {
    match map.get(&key) {
        Some(existing) if enum_richness(existing) >= enum_richness(&val) => {}
        _ => {
            map.insert(key, val);
        }
    }
}

fn insert_struct_arrays_prefer_rich(
    map: &mut BTreeMap<String, Vec<ArrayFieldHint>>,
    key: String,
    val: Vec<ArrayFieldHint>,
) {
    if val.is_empty() {
        return;
    }
    match map.get(&key) {
        Some(existing) if existing.len() >= val.len() => {}
        _ => {
            map.insert(key, val);
        }
    }
}

// ============================================================================
// Low-Level Bit & Pointer Helpers
// ============================================================================

/// Truncate/mask a 64-bit constant (including sign-extended `DW_FORM_sdata`) to `byte_size` bytes.
#[inline]
fn mask_to_byte_width(val: u64, byte_size: u64) -> u64 {
    match byte_size {
        1 => val & 0xFF,
        2 => val & 0xFFFF,
        4 => val & 0xFFFF_FFFF,
        _ => val,
    }
}

fn is_maybe_uninit_name(qualified: &str, short: &str) -> bool {
    qualified.starts_with(MAYBE_UNINIT_QUAL_PREFIX) || short.starts_with(MAYBE_UNINIT_SHORT_PREFIX)
}

fn is_transparent_mem_wrapper_name(qualified: &str, short: &str) -> bool {
    qualified.starts_with(MANUALLY_DROP_QUAL_PREFIX)
        || short.starts_with(MANUALLY_DROP_SHORT_PREFIX)
        || qualified.starts_with(MAYBE_DANGLING_QUAL_PREFIX)
        || short.starts_with(MAYBE_DANGLING_SHORT_PREFIX)
}

/// Strip leading Rust/C module qualifiers before any `<...>` generic parameter list.
#[allow(dead_code)]
fn short_type_name(full: &str) -> &str {
    let s = full.trim();
    let head = match s.find('<') {
        Some(lt) => &s[..lt],
        None => s,
    };
    match head.rfind("::") {
        Some(idx) => &s[idx + 2..],
        None => s,
    }
}

fn strip_keyword<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    s.strip_prefix(kw)
        .filter(|after| after.starts_with(|c: char| !c.is_ascii_alphanumeric() && c != '_'))
        .map(str::trim_start)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PtrPrefixKind {
    SharedRef,
    MutRef,
    ConstPtr,
    MutPtr,
    Unknown,
}

impl PtrPrefixKind {
    fn from_dwarf_name(name: &str) -> Self {
        let s = name.trim();
        if let Some(rest) = s.strip_prefix('&') {
            let rest = rest.trim_start();
            let rest = if let Some(after_tick) = rest.strip_prefix('\'') {
                after_tick
                    .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
                    .trim_start()
            } else {
                rest
            };
            if strip_keyword(rest, "mut").is_some() {
                Self::MutRef
            } else {
                Self::SharedRef
            }
        } else if let Some(rest) = s.strip_prefix('*') {
            let rest = rest.trim_start();
            if strip_keyword(rest, "const").is_some() {
                Self::ConstPtr
            } else if strip_keyword(rest, "mut").is_some() {
                Self::MutPtr
            } else {
                Self::Unknown
            }
        } else {
            Self::Unknown
        }
    }

    fn prefix(self) -> &'static str {
        match self {
            Self::SharedRef => "&",
            Self::MutRef => "&mut ",
            Self::ConstPtr => "*const ",
            Self::MutPtr => "*mut ",
            Self::Unknown => "*",
        }
    }
}

// ============================================================================
// Relocation-Aware DWARF5 Section Loading (ELF .elf/.o & Static Archive .a)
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
type RelocReader<'a> = gimli::RelocateReader<Slice<'a>, RelocMap>;
type DebugSectionMap<'a> = HashMap<String, (Cow<'a, [u8]>, RelocMap)>;

fn is_alloc_section(sec: &object::Section<'_, '_>) -> bool {
    match sec.flags() {
        object::SectionFlags::Elf { sh_flags } => sh_flags & u64::from(object::elf::SHF_ALLOC) != 0,
        _ => false,
    }
}

fn synth_alloc_addr(sec: usize, offset: u64) -> u64 {
    ((sec as u64) << 32) | (offset & 0xffff_ffff)
}

fn resolve_reloc_value(
    file: &object::File<'_>,
    bytes: &[u8],
    off: u64,
    rel: &Relocation,
) -> Option<u64> {
    let (target_sec, sym_value) = match rel.target() {
        RelocationTarget::Symbol(si) => {
            let sym = file.symbol_by_index(si).ok()?;
            match sym.section() {
                SymbolSection::Section(s) => (Some(s), sym.address()),
                _ => (None, sym.address()),
            }
        }
        RelocationTarget::Section(s) => (Some(s), 0),
        _ => return None,
    };
    let base = match target_sec.and_then(|s| file.section_by_index(s).ok()) {
        Some(t) if is_alloc_section(&t) => synth_alloc_addr(t.index().0, sym_value),
        _ => sym_value,
    };
    let mut value = base.wrapping_add(rel.addend() as u64);
    if rel.has_implicit_addend() {
        let o = off as usize;
        let n = (rel.size() / 8) as usize;
        if n <= 8
            && let Some(end) = o.checked_add(n)
            && let Some(b) = bytes.get(o..end)
        {
            let mut buf = [0u8; 8];
            buf[..n].copy_from_slice(b);
            value = value.wrapping_add(u64::from_le_bytes(buf));
        }
    }
    Some(value)
}

fn load_debug_sections<'a>(file: &object::File<'a>) -> DebugSectionMap<'a> {
    let mut sections = HashMap::new();
    for sec in file.sections() {
        let Ok(name) = sec.name() else { continue };
        if !name.starts_with(".debug_") {
            continue;
        }
        let bytes = sec.uncompressed_data().unwrap_or(Cow::Borrowed(&[]));
        let mut relocs = HashMap::new();
        for (off, rel) in sec.relocations() {
            if let Some(value) = resolve_reloc_value(file, &bytes, off, &rel) {
                relocs.insert(off as usize, value);
            }
        }
        sections.insert(name.to_string(), (bytes, RelocMap(Rc::new(relocs))));
    }
    sections
}

// ============================================================================
// Per-CU Indexed DIE Tree & Recursive Type Resolution
// ============================================================================

struct Die<Rd: Reader> {
    tag: DwTag,
    parent: Option<usize>,
    children: Vec<usize>,
    attrs: Vec<(DwAt, AttributeValue<Rd>)>,
}

struct UnitCtx<'d, Rd: Reader<Offset = usize>> {
    dwarf: &'d gimli::Dwarf<Rd>,
    unit: &'d gimli::Unit<Rd>,
    dies: Vec<Die<Rd>>,
    by_off: HashMap<usize, usize>,
    /// Map from qualified type name -> best concrete definition DIE index in this CU,
    /// used to resolve forward declarations (`DW_AT_declaration = true`) to definitions.
    def_by_qname: HashMap<String, usize>,
}

impl<'d, Rd: Reader<Offset = usize>> UnitCtx<'d, Rd> {
    fn new(dwarf: &'d gimli::Dwarf<Rd>, unit: &'d gimli::Unit<Rd>) -> gimli::Result<Self> {
        let mut dies: Vec<Die<Rd>> = Vec::new();
        let mut by_off = HashMap::new();
        let mut stack: Vec<usize> = Vec::new();
        let mut depth: isize = 0;
        let mut cursor = unit.entries();
        while let Some((delta, entry)) = cursor.next_dfs()? {
            depth += delta;
            stack.truncate(depth.max(0) as usize);
            let parent = stack.last().copied();
            let idx = dies.len();
            let mut attrs = Vec::new();
            let mut it = entry.attrs();
            while let Some(a) = it.next()? {
                attrs.push((a.name(), a.value()));
            }
            dies.push(Die {
                tag: entry.tag(),
                parent,
                children: Vec::new(),
                attrs,
            });
            if let Some(p) = parent {
                dies[p].children.push(idx);
            }
            by_off.insert(entry.offset().0, idx);
            stack.push(idx);
        }

        let mut ctx = Self {
            dwarf,
            unit,
            dies,
            by_off,
            def_by_qname: HashMap::new(),
        };

        // Pre-index definition DIEs so forward declarations resolve to definitions regardless of
        // DIE ordering in `.debug_info`.
        for idx in 0..ctx.dies.len() {
            let tag = ctx.dies[idx].tag;
            if matches!(
                tag,
                dw::DW_TAG_structure_type | dw::DW_TAG_union_type | dw::DW_TAG_enumeration_type
            ) && ctx.is_definition_die(idx)
                && let Some((qname, _)) = ctx.qualified_die_name(idx)
            {
                let replace = match ctx.def_by_qname.get(&qname) {
                    Some(&prev) => ctx.dies[idx].children.len() > ctx.dies[prev].children.len(),
                    None => true,
                };
                if replace {
                    ctx.def_by_qname.insert(qname, idx);
                }
            }
        }

        Ok(ctx)
    }

    #[inline]
    fn tag(&self, idx: usize) -> DwTag {
        self.dies[idx].tag
    }

    fn children_with_tag(&self, idx: usize, tag: DwTag) -> impl Iterator<Item = usize> + '_ {
        self.dies[idx]
            .children
            .iter()
            .copied()
            .filter(move |&ch| self.dies[ch].tag == tag)
    }

    fn first_child_with_tag(&self, idx: usize, tag: DwTag) -> Option<usize> {
        self.children_with_tag(idx, tag).next()
    }

    fn attr(&self, idx: usize, at: DwAt) -> Option<AttributeValue<Rd>> {
        self.dies[idx]
            .attrs
            .iter()
            .find(|(n, _)| *n == at)
            .map(|(_, v)| v.clone())
    }

    fn resolve_die_ref(&self, val: AttributeValue<Rd>) -> Option<usize> {
        match val {
            AttributeValue::UnitRef(o) => self.by_off.get(&o.0).copied(),
            AttributeValue::DebugInfoRef(o) => o
                .to_unit_offset(&self.unit.header)
                .and_then(|uo| self.by_off.get(&uo.0).copied()),
            _ => None,
        }
    }

    fn ref_attr(&self, idx: usize, at: DwAt) -> Option<usize> {
        self.resolve_die_ref(self.attr(idx, at)?)
    }

    fn ref_attr_follow(&self, idx: usize, at: DwAt) -> Option<usize> {
        self.resolve_die_ref(self.attr_follow(idx, at)?)
    }

    fn attr_follow(&self, idx: usize, at: DwAt) -> Option<AttributeValue<Rd>> {
        let mut cur = idx;
        for _ in 0..8 {
            if let Some(v) = self.attr(cur, at) {
                return Some(v);
            }
            cur = self
                .ref_attr(cur, dw::DW_AT_abstract_origin)
                .or_else(|| self.ref_attr(cur, dw::DW_AT_specification))?;
        }
        None
    }

    fn string(&self, v: AttributeValue<Rd>) -> Option<String> {
        let r = self.dwarf.attr_string(self.unit, v).ok()?;
        r.to_string_lossy().ok().map(|s| s.into_owned())
    }

    fn name(&self, idx: usize) -> Option<String> {
        self.attr_follow(idx, dw::DW_AT_name)
            .and_then(|v| self.string(v))
    }

    fn is_declaration(&self, idx: usize) -> bool {
        matches!(
            self.attr(idx, dw::DW_AT_declaration),
            Some(AttributeValue::Flag(true))
        )
    }

    /// True if `idx` is a concrete type definition DIE (`DW_AT_byte_size` present and not marked
    /// `DW_AT_declaration = true`).
    fn is_definition_die(&self, idx: usize) -> bool {
        !self.is_declaration(idx) && self.udata_attr(idx, dw::DW_AT_byte_size).is_some()
    }

    /// If `idx` is a forward declaration, redirect to the matching concrete definition DIE in the
    /// same CU when available.
    fn prefer_definition(&self, idx: usize) -> usize {
        if self.is_definition_die(idx) {
            return idx;
        }
        if matches!(
            self.tag(idx),
            dw::DW_TAG_structure_type | dw::DW_TAG_union_type | dw::DW_TAG_enumeration_type
        ) && let Some((qname, _)) = self.qualified_die_name(idx)
            && let Some(&def_idx) = self.def_by_qname.get(&qname)
        {
            return def_idx;
        }
        idx
    }

    fn udata_attr(&self, idx: usize, at: DwAt) -> Option<u64> {
        match self.attr_follow(idx, at)? {
            AttributeValue::Sdata(v) => Some(v as u64),
            other => other.udata_value(),
        }
    }

    fn udata_attr_masked(&self, idx: usize, at: DwAt, byte_size: u64) -> Option<u64> {
        self.udata_attr(idx, at)
            .map(|v| mask_to_byte_width(v, byte_size))
    }

    fn member_offset(&self, idx: usize) -> u64 {
        match self.attr(idx, dw::DW_AT_data_member_location) {
            Some(AttributeValue::Exprloc(expr)) => {
                let mut ops = expr.operations(self.unit.encoding());
                if let Ok(Some(gimli::Operation::PlusConstant { value })) = ops.next() {
                    return value;
                }
                0
            }
            Some(v) => v.udata_value().unwrap_or(0),
            None => 0,
        }
    }

    fn qualified_name(&self, idx: usize, leaf: &str) -> String {
        let mut parts = vec![leaf.to_string()];
        let mut cur = self.dies[idx].parent;
        while let Some(p) = cur {
            let tag = self.dies[p].tag;
            if matches!(
                tag,
                dw::DW_TAG_namespace | dw::DW_TAG_structure_type | dw::DW_TAG_union_type
            ) && let Some(n) = self.name(p)
            {
                parts.push(n);
            }
            cur = self.dies[p].parent;
        }
        parts.reverse();
        parts.join("::")
    }

    fn qualified_die_name(&self, idx: usize) -> Option<(String, String)> {
        let short = self.name(idx)?;
        let qualified = self.qualified_name(idx, &short);
        Some((qualified, short))
    }

    fn has_variant_part(&self, idx: usize) -> bool {
        self.first_child_with_tag(idx, dw::DW_TAG_variant_part)
            .is_some()
    }

    fn is_variant_payload_struct(&self, idx: usize) -> bool {
        self.dies[idx].parent.is_some_and(|p| {
            self.dies[p].tag == dw::DW_TAG_structure_type && self.has_variant_part(p)
        })
    }

    fn is_offset_zero_value_member(&self, member_idx: usize) -> bool {
        self.name(member_idx).as_deref() == Some("value") && self.member_offset(member_idx) == 0
    }

    /// Recognize `core::mem::maybe_uninit::MaybeUninit<T>` `DW_TAG_union_type` DIEs via their
    /// offset-0 `value` member (ensuring non-`MaybeUninit` C unions remain excluded).
    fn maybe_uninit_value_member(&self, idx: usize) -> Option<(usize, usize)> {
        let idx = self.prefer_definition(idx);
        if self.tag(idx) != dw::DW_TAG_union_type {
            return None;
        }
        let (qname, short) = self.qualified_die_name(idx)?;
        if !is_maybe_uninit_name(&qname, &short) {
            return None;
        }
        let mut value_member = None;
        for ch in self.children_with_tag(idx, dw::DW_TAG_member) {
            if self.is_offset_zero_value_member(ch) {
                let val_ty = self.ref_attr(ch, dw::DW_AT_type)?;
                value_member = Some((ch, val_ty));
            } else {
                // Other members of `MaybeUninit<T>` (such as `uninit: ()`) must be ZST.
                let is_zst = self
                    .ref_attr(ch, dw::DW_AT_type)
                    .map(|ti| self.type_size(ti, 0))
                    == Some(0);
                if !is_zst {
                    return None;
                }
            }
        }
        value_member
    }

    /// Recognize single-member transparent `core::mem` wrapper structs (`ManuallyDrop<T>` and
    /// `MaybeDangling<T>`).
    fn transparent_struct_wrapper_inner_type(&self, idx: usize) -> Option<usize> {
        let idx = self.prefer_definition(idx);
        if self.tag(idx) != dw::DW_TAG_structure_type {
            return None;
        }
        let (qname, short) = self.qualified_die_name(idx)?;
        if !is_transparent_mem_wrapper_name(&qname, &short) {
            return None;
        }
        let mut members = self.children_with_tag(idx, dw::DW_TAG_member);
        let first = members.next()?;
        if members.next().is_some() {
            return None;
        }
        if self.member_offset(first) != 0 {
            return None;
        }
        self.ref_attr(first, dw::DW_AT_type)
    }

    /// Peel typedef/const/volatile/restrict/atomic qualifiers plus transparent `MaybeUninit<T>` /
    /// `ManuallyDrop<T>` wrappers up to [`MAX_TYPE_DEPTH`], preferring definition DIEs.
    fn unwrap_type(&self, mut ty_idx: usize, start_depth: usize) -> usize {
        for depth in start_depth..MAX_TYPE_DEPTH {
            let _ = depth;
            ty_idx = self.prefer_definition(ty_idx);
            match self.tag(ty_idx) {
                dw::DW_TAG_typedef
                | dw::DW_TAG_const_type
                | dw::DW_TAG_volatile_type
                | dw::DW_TAG_restrict_type
                | dw::DW_TAG_atomic_type => {
                    if let Some(inner) = self.ref_attr(ty_idx, dw::DW_AT_type) {
                        ty_idx = inner;
                        continue;
                    }
                    break;
                }
                dw::DW_TAG_union_type => {
                    if let Some((_, val_ty)) = self.maybe_uninit_value_member(ty_idx) {
                        ty_idx = val_ty;
                        continue;
                    }
                    break;
                }
                dw::DW_TAG_structure_type => {
                    if let Some(inner) = self.transparent_struct_wrapper_inner_type(ty_idx) {
                        ty_idx = inner;
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }
        self.prefer_definition(ty_idx)
    }

    fn subrange_count(&self, subrange_idx: usize) -> Option<u64> {
        if let Some(c) = self.udata_attr(subrange_idx, dw::DW_AT_count) {
            return Some(c);
        }
        match self.attr_follow(subrange_idx, dw::DW_AT_upper_bound)? {
            AttributeValue::Sdata(v) => {
                if v < 0 {
                    Some(0)
                } else {
                    let lb = self
                        .udata_attr(subrange_idx, dw::DW_AT_lower_bound)
                        .unwrap_or(0);
                    Some((v as u64).saturating_sub(lb).saturating_add(1))
                }
            }
            other => {
                let ub = other.udata_value()?;
                let lb = self
                    .udata_attr(subrange_idx, dw::DW_AT_lower_bound)
                    .unwrap_or(0);
                Some(ub.saturating_sub(lb).saturating_add(1))
            }
        }
    }

    fn type_size(&self, ty_idx: usize, depth: usize) -> u64 {
        if depth > MAX_TYPE_DEPTH {
            return 0;
        }
        let ty_idx = self.prefer_definition(ty_idx);
        if let Some(sz) = self.udata_attr(ty_idx, dw::DW_AT_byte_size) {
            return sz;
        }
        match self.tag(ty_idx) {
            dw::DW_TAG_pointer_type | dw::DW_TAG_reference_type => {
                u64::from(self.unit.encoding().address_size)
            }
            dw::DW_TAG_typedef
            | dw::DW_TAG_const_type
            | dw::DW_TAG_volatile_type
            | dw::DW_TAG_restrict_type
            | dw::DW_TAG_atomic_type => self
                .ref_attr(ty_idx, dw::DW_AT_type)
                .map(|inner| self.type_size(inner, depth + 1))
                .unwrap_or(0),
            dw::DW_TAG_array_type => {
                let elem_sz = self
                    .ref_attr(ty_idx, dw::DW_AT_type)
                    .map(|inner| self.type_size(inner, depth + 1))
                    .unwrap_or(0);
                let mut has_subrange = false;
                let mut count = 1u64;
                for ch in self.children_with_tag(ty_idx, dw::DW_TAG_subrange_type) {
                    if let Some(c) = self.subrange_count(ch) {
                        has_subrange = true;
                        count = count.saturating_mul(c);
                    }
                }
                if has_subrange {
                    elem_sz.saturating_mul(count)
                } else {
                    0
                }
            }
            dw::DW_TAG_union_type => self
                .maybe_uninit_value_member(ty_idx)
                .map(|(_, val_ty)| self.type_size(val_ty, depth + 1))
                .unwrap_or(0),
            dw::DW_TAG_structure_type => self
                .transparent_struct_wrapper_inner_type(ty_idx)
                .map(|inner| self.type_size(inner, depth + 1))
                .unwrap_or(0),
            _ => 0,
        }
    }

    fn pointer_type_name(&self, ty_idx: usize, tag: DwTag, depth: usize) -> String {
        let raw_name = self.name(ty_idx).filter(|s| !s.is_empty());
        let kind = match raw_name.as_deref().map(PtrPrefixKind::from_dwarf_name) {
            Some(k) if k != PtrPrefixKind::Unknown => k,
            _ if tag == dw::DW_TAG_reference_type => PtrPrefixKind::SharedRef,
            _ => PtrPrefixKind::Unknown,
        };
        // Preserve named opaque/function pointers (e.g. `fn(u64) -> u64`) verbatim.
        if tag == dw::DW_TAG_pointer_type
            && kind == PtrPrefixKind::Unknown
            && let Some(name) = raw_name
        {
            return name;
        }
        match self.ref_attr_follow(ty_idx, dw::DW_AT_type) {
            Some(inner_idx) => format!("{}{}", kind.prefix(), self.type_name(inner_idx, depth + 1)),
            None => raw_name.unwrap_or_else(|| format!("{}void", kind.prefix())),
        }
    }

    fn type_name(&self, ty_idx: usize, depth: usize) -> String {
        if depth > MAX_TYPE_DEPTH {
            return "<recursive>".to_string();
        }
        let ty_idx = self.prefer_definition(ty_idx);
        let tag = self.tag(ty_idx);
        match tag {
            dw::DW_TAG_pointer_type | dw::DW_TAG_reference_type => {
                self.pointer_type_name(ty_idx, tag, depth)
            }
            dw::DW_TAG_const_type => {
                let inner = self
                    .ref_attr(ty_idx, dw::DW_AT_type)
                    .map(|i| self.type_name(i, depth + 1))
                    .unwrap_or_else(|| "void".to_string());
                format!("const {inner}")
            }
            dw::DW_TAG_volatile_type => {
                let inner = self
                    .ref_attr(ty_idx, dw::DW_AT_type)
                    .map(|i| self.type_name(i, depth + 1))
                    .unwrap_or_else(|| "void".to_string());
                format!("volatile {inner}")
            }
            dw::DW_TAG_restrict_type | dw::DW_TAG_atomic_type => self
                .ref_attr(ty_idx, dw::DW_AT_type)
                .map(|i| self.type_name(i, depth + 1))
                .unwrap_or_else(|| "void".to_string()),
            dw::DW_TAG_typedef => {
                if let Some(n) = self.name(ty_idx) {
                    n
                } else {
                    self.ref_attr(ty_idx, dw::DW_AT_type)
                        .map(|i| self.type_name(i, depth + 1))
                        .unwrap_or_else(|| "<unnamed>".to_string())
                }
            }
            dw::DW_TAG_array_type => {
                let elem = self
                    .ref_attr(ty_idx, dw::DW_AT_type)
                    .map(|i| self.type_name(i, depth + 1))
                    .unwrap_or_else(|| "u8".to_string());
                let count = self
                    .first_child_with_tag(ty_idx, dw::DW_TAG_subrange_type)
                    .and_then(|ch| self.subrange_count(ch));
                match count {
                    Some(n) => format!("[{elem}; {n}]"),
                    None => format!("[{elem}]"),
                }
            }
            dw::DW_TAG_structure_type | dw::DW_TAG_union_type | dw::DW_TAG_enumeration_type => {
                match self.qualified_die_name(ty_idx) {
                    Some((qualified, _)) => qualified,
                    None => "<anon>".to_string(),
                }
            }
            _ => self.name(ty_idx).unwrap_or_else(|| "<unnamed>".to_string()),
        }
    }

    // ------------------------------------------------------------------------
    // Enum & Variant Extraction + Classification
    // ------------------------------------------------------------------------

    fn extract_c_enum(&self, idx: usize) -> Option<EnumHint> {
        if self.is_declaration(idx)
            && self.udata_attr(idx, dw::DW_AT_byte_size).is_none()
            && self.first_child_with_tag(idx, dw::DW_TAG_enumerator).is_none()
        {
            return None;
        }
        let (name, _) = self.qualified_die_name(idx)?;
        let size = self
            .udata_attr(idx, dw::DW_AT_byte_size)
            .or_else(|| self.ref_attr(idx, dw::DW_AT_type).map(|ti| self.type_size(ti, 0)))
            .unwrap_or(4);

        let variants: Vec<EnumVariantHint> = self
            .children_with_tag(idx, dw::DW_TAG_enumerator)
            .map(|ch| EnumVariantHint {
                name: self.name(ch).unwrap_or_else(|| "variant".to_string()),
                discr_value: self.udata_attr_masked(ch, dw::DW_AT_const_value, size),
                is_default_variant: false,
                fields: Vec::new(),
            })
            .collect();

        if variants.is_empty() {
            return None;
        }

        let repr = classify_enum_repr(size, 0, size, &variants);
        Some(EnumHint {
            name,
            size,
            repr,
            variants,
        })
    }

    fn extract_variant_payload(&self, variant_idx: usize) -> (String, Vec<EnumVariantField>) {
        let mut vname = "variant".to_string();
        let mut fields = Vec::new();

        let Some(m_idx) = self.first_child_with_tag(variant_idx, dw::DW_TAG_member) else {
            return (vname, fields);
        };
        if let Some(n) = self.name(m_idx) {
            vname = n;
        }
        let base_off = self.member_offset(m_idx);
        let Some(raw_vty_idx) = self.ref_attr(m_idx, dw::DW_AT_type) else {
            return (vname, fields);
        };
        let vty_idx = self.prefer_definition(raw_vty_idx);

        if self.tag(vty_idx) == dw::DW_TAG_structure_type {
            let mut had_child_members = false;
            for f_idx in self.children_with_tag(vty_idx, dw::DW_TAG_member) {
                had_child_members = true;
                let fname = self
                    .name(f_idx)
                    .unwrap_or_else(|| format!("__f{}", fields.len()));
                let foff = base_off.saturating_add(self.member_offset(f_idx));
                let (fsize, fty_name) = match self.ref_attr(f_idx, dw::DW_AT_type) {
                    Some(raw_ti) => {
                        let unwrapped = self.unwrap_type(raw_ti, 0);
                        let sz = self.type_size(unwrapped, 0);
                        let tn = self.type_name(unwrapped, 0);
                        (sz, Some(tn))
                    }
                    None => (0, None),
                };
                fields.push(EnumVariantField {
                    name: fname,
                    offset: foff,
                    size: fsize,
                    type_name: fty_name,
                });
            }
            if !had_child_members {
                // Variant struct has no fields (unit / ZST variant like `None`).
                return (vname, fields);
            }
        } else {
            // Direct payload member without an intermediate variant struct.
            let unwrapped = self.unwrap_type(vty_idx, 0);
            let fsize = self.type_size(unwrapped, 0);
            if fsize > 0 {
                fields.push(EnumVariantField {
                    name: "__0".to_string(),
                    offset: base_off,
                    size: fsize,
                    type_name: Some(self.type_name(unwrapped, 0)),
                });
            }
        }

        (vname, fields)
    }

    fn extract_variant_enum(&self, idx: usize) -> Option<EnumHint> {
        if self.is_declaration(idx) && self.udata_attr(idx, dw::DW_AT_byte_size).is_none() {
            return None;
        }
        let (name, _) = self.qualified_die_name(idx)?;
        let size = self.udata_attr(idx, dw::DW_AT_byte_size).unwrap_or(0);
        let vp_idx = self.first_child_with_tag(idx, dw::DW_TAG_variant_part)?;

        let (tag_offset, tag_size) = if let Some(d_idx) = self.ref_attr(vp_idx, dw::DW_AT_discr) {
            let off = self.member_offset(d_idx);
            let sz = self
                .ref_attr(d_idx, dw::DW_AT_type)
                .map(|ti| self.type_size(ti, 0))
                .unwrap_or(0);
            (off, sz)
        } else if let Some(d_ty) = self.ref_attr(vp_idx, dw::DW_AT_type) {
            (0, self.type_size(d_ty, 0))
        } else {
            (0, 0)
        };

        let has_discr = tag_size > 0;
        let mut variants = Vec::new();
        for ch in self.children_with_tag(vp_idx, dw::DW_TAG_variant) {
            let discr_value = self.udata_attr_masked(ch, dw::DW_AT_discr_value, tag_size);
            let is_default_variant = has_discr && discr_value.is_none();
            let (vname, fields) = self.extract_variant_payload(ch);
            variants.push(EnumVariantHint {
                name: vname,
                discr_value,
                is_default_variant,
                fields,
            });
        }

        if variants.is_empty() {
            return None;
        }

        let repr = classify_enum_repr(size, tag_offset, tag_size, &variants);
        Some(EnumHint {
            name,
            size,
            repr,
            variants,
        })
    }

    // ------------------------------------------------------------------------
    // Fixed-Length `[T; N]` Array Field Extraction on Structs
    // ------------------------------------------------------------------------

    fn extract_struct_arrays(&self, idx: usize) -> Option<(String, Vec<ArrayFieldHint>)> {
        if self.is_declaration(idx) && self.udata_attr(idx, dw::DW_AT_byte_size).is_none() {
            return None;
        }
        let (struct_name, _) = self.qualified_die_name(idx)?;
        let mut arrays = Vec::new();

        for m_idx in self.children_with_tag(idx, dw::DW_TAG_member) {
            let Some(raw_ty) = self.ref_attr(m_idx, dw::DW_AT_type) else {
                continue;
            };
            let resolved_ty = self.unwrap_type(raw_ty, 0);
            if self.tag(resolved_ty) != dw::DW_TAG_array_type {
                continue;
            }
            let Some(count) = self.array_element_count(resolved_ty) else {
                continue;
            };
            let field_name = self
                .name(m_idx)
                .unwrap_or_else(|| format!("arr_{}", arrays.len()));
            let offset = self.member_offset(m_idx);

            let (elem_size, elem_type_name, is_elem_struct) =
                match self.ref_attr(resolved_ty, dw::DW_AT_type) {
                    Some(raw_elem) => {
                        let unwrapped_elem = self.unwrap_type(raw_elem, 1);
                        let esz = self.type_size(unwrapped_elem, 1);
                        let etype = self.type_name(unwrapped_elem, 1);
                        let is_struct = self.tag(unwrapped_elem) == dw::DW_TAG_structure_type
                            && !self.has_variant_part(unwrapped_elem);
                        (esz, Some(etype), is_struct)
                    }
                    None => (0, None, false),
                };

            arrays.push(ArrayFieldHint {
                name: field_name,
                offset,
                elem_size,
                elem_count: count,
                elem_type_name,
                is_elem_struct,
            });
        }

        if arrays.is_empty() {
            None
        } else {
            Some((struct_name, arrays))
        }
    }

    fn array_element_count(&self, arr_idx: usize) -> Option<usize> {
        let mut found = false;
        let mut total: u64 = 1;
        for ch in self.children_with_tag(arr_idx, dw::DW_TAG_subrange_type) {
            if let Some(c) = self.subrange_count(ch) {
                found = true;
                total = total.saturating_mul(c);
            }
        }
        if found {
            usize::try_from(total).ok()
        } else {
            None
        }
    }

    // ------------------------------------------------------------------------
    // `MaybeUninit<T>` / `ManuallyDrop<T>` Recovery
    // ------------------------------------------------------------------------

    fn extract_maybe_uninit_mapping(&self, idx: usize) -> Option<(String, String)> {
        let (_, raw_val_ty) = self.maybe_uninit_value_member(idx)?;
        let (outer_name, _) = self.qualified_die_name(idx)?;
        let inner_ty = self.unwrap_type(raw_val_ty, 1);
        let inner_name = self.type_name(inner_ty, 1);
        Some((outer_name, inner_name))
    }

    // ------------------------------------------------------------------------
    // CU Walk
    // ------------------------------------------------------------------------

    fn collect_into(&self, out: &mut DwarfExtendedTypes) {
        for idx in 0..self.dies.len() {
            match self.tag(idx) {
                dw::DW_TAG_enumeration_type => {
                    if let Some(eh) = self.extract_c_enum(idx) {
                        insert_enum_prefer_def(&mut out.enums, eh.name.clone(), eh);
                    }
                }
                dw::DW_TAG_structure_type => {
                    if self.has_variant_part(idx) {
                        if let Some(eh) = self.extract_variant_enum(idx) {
                            insert_enum_prefer_def(&mut out.enums, eh.name.clone(), eh);
                        }
                    } else if !self.is_variant_payload_struct(idx) {
                        if let Some((sname, arrs)) = self.extract_struct_arrays(idx) {
                            insert_struct_arrays_prefer_rich(&mut out.struct_arrays, sname, arrs);
                        }
                    }
                }
                dw::DW_TAG_union_type => {
                    if let Some((outer, inner)) = self.extract_maybe_uninit_mapping(idx) {
                        out.unwrapped_maybe_uninit.entry(outer).or_insert(inner);
                    }
                }
                _ => {}
            }
        }
    }
}

/// Classify a DWARF5 enum's ABI representation into [`EnumReprKind`].
pub fn classify_enum_repr(
    size: u64,
    tag_offset: u64,
    tag_size: u64,
    variants: &[EnumVariantHint],
) -> EnumReprKind {
    let variant_has_payload = |v: &EnumVariantHint| v.fields.iter().any(|f| f.size > 0);
    let all_fieldless = variants.iter().all(|v| !variant_has_payload(v));

    if all_fieldless {
        if variants.len() == 2 && matches!(tag_size, 1 | 2 | 4 | 8) {
            let d0 = variants[0].discr_value;
            let d1 = variants[1].discr_value;
            let is_zero_one = matches!(
                (d0, d1),
                (Some(0), Some(1))
                    | (Some(1), Some(0))
                    | (Some(0), None)
                    | (None, Some(0))
                    | (Some(1), None)
                    | (None, Some(1))
            );
            if is_zero_one {
                return EnumReprKind::FlagEnum {
                    tag_offset,
                    tag_size,
                };
            }
        }
        return EnumReprKind::CEnum {
            tag_offset,
            tag_size,
        };
    }

    // Check for 2-variant niche-packed ADTs (one explicit empty/niche variant + one default
    // payload variant).
    if variants.len() == 2 && matches!(tag_size, 1 | 2 | 4 | 8) {
        let default_vars: Vec<&EnumVariantHint> =
            variants.iter().filter(|v| v.is_default_variant).collect();
        let explicit_vars: Vec<&EnumVariantHint> =
            variants.iter().filter(|v| !v.is_default_variant).collect();

        if default_vars.len() == 1
            && explicit_vars.len() == 1
            && let Some(niche_value) = explicit_vars[0].discr_value
            && !variant_has_payload(explicit_vars[0])
        {
            let niche_var = explicit_vars[0];
            let payload_var = default_vars[0];

            // Single-word niche (`Option<&T>`, `Option<NonZeroU64>`, `Option<NonZeroU32>`, etc.).
            if matches!(size, 1 | 2 | 4 | 8) && tag_offset == 0 && tag_size == size {
                return EnumReprKind::SingleWordNiche {
                    tag_offset,
                    tag_size,
                    niche_value,
                    payload_variant: payload_var.name.clone(),
                    niche_variant: niche_var.name.clone(),
                };
            }

            // 16-byte two-word niche (`Option<&[u8]>`, `Option<&str>`, `Option<StrRef>`, etc.).
            if size == 16 && tag_offset.saturating_add(tag_size) <= 16 {
                return EnumReprKind::Packed2Niche {
                    tag_offset,
                    tag_size,
                    niche_value,
                    payload_variant: payload_var.name.clone(),
                    niche_variant: niche_var.name.clone(),
                };
            }
        }
    }

    EnumReprKind::TaggedUnion {
        tag_offset,
        tag_size,
    }
}

// ============================================================================
// Public Entry Point
// ============================================================================

/// Extract extended DWARF5 type information (enums, niche-packed ADTs, fixed `[T; N]` struct
/// arrays, and `MaybeUninit<T>` unwrappings) from ELF (`.elf` / `.o`) or static archive (`.a`)
/// bytes.
///
/// Returns an empty [`DwarfExtendedTypes`] if `bytes` has no `.debug_info` section or cannot be
/// parsed.
pub fn extract_extended_dwarf_from_bytes(bytes: &[u8]) -> DwarfExtendedTypes {
    if bytes.starts_with(b"!<arch>\n") {
        let Ok(archive) = ArchiveFile::parse(bytes) else {
            return DwarfExtendedTypes::default();
        };
        let mut merged = DwarfExtendedTypes::default();
        for member in archive.members() {
            let Ok(member) = member else { continue };
            let Ok(data) = member.data(bytes) else {
                continue;
            };
            let part = extract_extended_dwarf_from_elf(data);
            merged.merge(part);
        }
        return merged;
    }
    extract_extended_dwarf_from_elf(bytes)
}

fn extract_extended_dwarf_from_elf(elf_bytes: &[u8]) -> DwarfExtendedTypes {
    let Ok(file) = object::File::parse(elf_bytes) else {
        return DwarfExtendedTypes::default();
    };
    let endian = if file.is_little_endian() {
        gimli::RunTimeEndian::Little
    } else {
        gimli::RunTimeEndian::Big
    };

    let sections = load_debug_sections(&file);
    if !sections.contains_key(".debug_info") {
        return DwarfExtendedTypes::default();
    }

    let Ok(dwarf) = gimli::Dwarf::load(|id| -> gimli::Result<RelocReader<'_>> {
        let (bytes, rel) = sections
            .get(id.name())
            .map(|(b, r)| (b.as_ref(), r.clone()))
            .unwrap_or((&[][..], RelocMap::default()));
        Ok(gimli::RelocateReader::new(
            gimli::EndianSlice::new(bytes, endian),
            rel,
        ))
    }) else {
        return DwarfExtendedTypes::default();
    };

    let mut out = DwarfExtendedTypes::default();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let Ok(ctx) = UnitCtx::new(&dwarf, &unit) else {
            continue;
        };
        ctx.collect_into(&mut out);
    }
    out
}

// ============================================================================
// Lean 4 Naming & Sanitization Helpers
// ============================================================================

const LEAN_CTOR_RESERVED: &[&str] = &[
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
    // Generated namespace members on `<EnumName>`
    "codec",
    "decode",
    "encode",
    "valid",
    "decode_encode",
];

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn pascal_words(raw: &str) -> String {
    let mut out = String::new();
    let mut cur = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch);
        } else if !cur.is_empty() {
            let mut chars = cur.chars();
            if let Some(first) = chars.next() {
                out.push(first.to_ascii_uppercase());
                out.push_str(chars.as_str());
            }
            cur.clear();
        }
    }
    if !cur.is_empty() {
        let mut chars = cur.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.push_str(chars.as_str());
        }
    }
    out
}

/// Sanitize a DWARF C/Rust enum or struct name (including generic arguments like
/// `core::option::Option<&[u8]>` or `Result<u64, u32>`) into a PascalCase Lean 4 type identifier.
pub fn sanitize_enum_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    for prefix in ["enum ", "struct ", "union ", "class "] {
        if let Some(rest) = s.strip_prefix(prefix) {
            s = rest.trim();
        }
    }
    if s == "()" {
        return "Unit".to_string();
    }
    if let Some(inner) = s.strip_prefix("&[").and_then(|t| t.strip_suffix(']')) {
        return format!("Slice{}", sanitize_enum_type_name(inner));
    }
    if let Some(inner) = s.strip_prefix("&mut [").and_then(|t| t.strip_suffix(']')) {
        return format!("MutSlice{}", sanitize_enum_type_name(inner));
    }
    if let Some(inner) = s.strip_prefix("&mut ") {
        return format!("MutRef{}", sanitize_enum_type_name(inner));
    }
    if let Some(inner) = s.strip_prefix('&') {
        return format!("Ref{}", sanitize_enum_type_name(inner));
    }
    if let Some(inner) = s
        .strip_prefix("*const ")
        .or_else(|| s.strip_prefix("*mut "))
        .or_else(|| s.strip_prefix('*'))
    {
        return format!("Ptr{}", sanitize_enum_type_name(inner));
    }

    let (head, args) = if let Some(lt) = s.find('<')
        && s.ends_with('>')
    {
        (&s[..lt], Some(&s[lt + 1..s.len() - 1]))
    } else {
        (s, None)
    };

    let leaf = head.rsplit("::").next().unwrap_or(head).trim();
    let mut out = pascal_words(leaf);
    if let Some(arg_str) = args {
        for arg in split_top_level_commas(arg_str) {
            out.push_str(&sanitize_enum_type_name(arg));
        }
    }
    if out.is_empty() {
        return "Enum".to_string();
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, 'E');
    }
    if LEAN_CTOR_RESERVED.contains(&out.as_str()) {
        out.push_str("Enum");
    }
    out
}

fn sanitize_ctor_ident(raw: &str, idx: usize, used: &mut BTreeSet<String>) -> String {
    let leaf = raw.trim().rsplit("::").next().unwrap_or(raw.trim());
    let mut base = String::with_capacity(leaf.len() + 2);
    for ch in leaf.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            base.push(ch);
        } else {
            base.push('_');
        }
    }
    let trimmed = base.trim_start_matches('_');
    let mut cand = if trimmed.is_empty() {
        format!("v{idx}")
    } else {
        let mut chars = trimmed.chars();
        let first = chars.next().unwrap();
        let mut s = String::with_capacity(trimmed.len() + 2);
        if first.is_ascii_digit() {
            s.push_str("v_");
            s.push(first);
        } else {
            s.push(first.to_ascii_lowercase());
        }
        s.push_str(chars.as_str());
        s
    };
    if LEAN_CTOR_RESERVED.contains(&cand.as_str()) {
        cand.push_str("_v");
    }
    if used.insert(cand.clone()) {
        return cand;
    }
    let mut n = 1usize;
    loop {
        let next = format!("{cand}_{n}");
        if used.insert(next.clone()) {
            return next;
        }
        n += 1;
    }
}

fn scalar_mem_width(byte_size: u64) -> Option<&'static str> {
    match byte_size {
        1 => Some("Arm64.MemWidth.B8"),
        2 => Some("Arm64.MemWidth.H16"),
        4 => Some("Arm64.MemWidth.W32"),
        8 => Some("Arm64.MemWidth.X64"),
        _ => None,
    }
}

fn scalar_field_lens_ctor(byte_size: u64) -> Option<&'static str> {
    match byte_size {
        1 => Some("VDec.High.FieldLens.u8"),
        2 => Some("VDec.High.FieldLens.u16"),
        4 => Some("VDec.High.FieldLens.u32"),
        8 => Some("VDec.High.FieldLens.u64"),
        _ => None,
    }
}

fn scalar_array_lens_ctor(byte_size: u64) -> Option<(&'static str, u32)> {
    match byte_size {
        1 => Some(("VDec.High.ArrayLens.u8", 8)),
        2 => Some(("VDec.High.ArrayLens.u16", 16)),
        4 => Some(("VDec.High.ArrayLens.u32", 32)),
        8 => Some(("VDec.High.ArrayLens.u64", 64)),
        _ => None,
    }
}

// ============================================================================
// Lean 4 Emitters (`ProofLib.VDec.High.EnumLens`)
// ============================================================================

/// Emit a Lean 4 `inductive <EnumName>` declaration together with its verified `EnumCodec`
/// (`CEnumCodec`, `FlagEnumCodec`, `SingleWordNicheCodec`, `Packed2NicheCodec`, or
/// `TaggedEnumCodec`) targeting `ProofLib.VDec.High.EnumLens`.
pub fn emit_enum_codec_lean(eh: &EnumHint) -> String {
    let ename = sanitize_enum_type_name(&eh.name);
    let mut s = String::new();

    match &eh.repr {
        EnumReprKind::CEnum {
            tag_offset,
            tag_size,
        } => emit_c_enum_lean(&mut s, &ename, eh, *tag_offset, *tag_size),
        EnumReprKind::FlagEnum {
            tag_offset,
            tag_size,
        } => emit_flag_enum_lean(&mut s, &ename, eh, *tag_offset, *tag_size),
        EnumReprKind::SingleWordNiche {
            tag_offset,
            tag_size,
            niche_value,
            payload_variant,
            niche_variant,
        } => emit_single_word_niche_lean(
            &mut s,
            &ename,
            eh,
            *tag_offset,
            *tag_size,
            *niche_value,
            payload_variant,
            niche_variant,
        ),
        EnumReprKind::Packed2Niche {
            tag_offset,
            tag_size,
            niche_value,
            payload_variant,
            niche_variant,
        } => emit_packed2_niche_lean(
            &mut s,
            &ename,
            eh,
            *tag_offset,
            *tag_size,
            *niche_value,
            payload_variant,
            niche_variant,
        ),
        EnumReprKind::TaggedUnion {
            tag_offset,
            tag_size,
        } => emit_tagged_union_lean(&mut s, &ename, eh, *tag_offset, *tag_size),
    }

    s
}

fn emit_c_enum_lean(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
) {
    let tag_bits = tag_size.clamp(1, 8) * 8;
    let mut used = BTreeSet::new();
    let ctors: Vec<(String, u64)> = eh
        .variants
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let ctor = sanitize_ctor_ident(&v.name, i, &mut used);
            let discr = mask_to_byte_width(v.discr_value.unwrap_or(i as u64), tag_size.max(1));
            (ctor, discr)
        })
        .collect();

    writeln!(
        s,
        "/-- Typed C-style enum `{}` ({} bytes, {}-bit tag at offset {}). -/",
        eh.name, eh.size, tag_bits, tag_offset
    )
    .unwrap();
    writeln!(s, "inductive {ename} where").unwrap();
    for (ctor, _) in &ctors {
        writeln!(s, "  | {ctor}").unwrap();
    }
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    writeln!(
        s,
        "@[expose] def {ename}.codec : VDec.High.CEnumCodec {ename} {tag_bits} where"
    )
    .unwrap();
    writeln!(s, "  size := {}", eh.size).unwrap();
    writeln!(s, "  tagOffset := {tag_offset}").unwrap();
    writeln!(s, "  tagSize := {tag_size}").unwrap();

    // decode
    writeln!(s, "  decode := fun raw =>").unwrap();
    for (ctor, val) in &ctors {
        writeln!(s, "    if raw == {val}#{tag_bits} then some .{ctor} else").unwrap();
    }
    writeln!(s, "    none").unwrap();

    // encode
    writeln!(s, "  encode := fun").unwrap();
    for (ctor, val) in &ctors {
        writeln!(s, "    | .{ctor} => {val}#{tag_bits}").unwrap();
    }

    // valid
    let valid_expr = if ctors.is_empty() {
        "false".to_string()
    } else {
        ctors
            .iter()
            .map(|(_, val)| format!("raw == {val}#{tag_bits}"))
            .collect::<Vec<_>>()
            .join(" || ")
    };
    writeln!(s, "  valid := fun raw => {valid_expr}").unwrap();

    // decode_encode
    writeln!(s, "  decode_encode := fun v => by").unwrap();
    writeln!(s, "    cases v <;> decide").unwrap();
}

fn emit_flag_enum_lean(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
) {
    let tag_bits = tag_size.clamp(1, 8) * 8;
    let mut used = BTreeSet::new();

    // Order so discriminant 0 comes first and discriminant 1 comes second.
    let (v0, v1) = if eh.variants.len() >= 2 {
        if eh.variants[0].discr_value == Some(1) || eh.variants[1].discr_value == Some(0) {
            (&eh.variants[1], &eh.variants[0])
        } else {
            (&eh.variants[0], &eh.variants[1])
        }
    } else {
        let fallback = EnumVariantHint {
            name: "v0".to_string(),
            discr_value: Some(0),
            is_default_variant: false,
            fields: Vec::new(),
        };
        let c0 = sanitize_ctor_ident(
            eh.variants.first().map_or(&fallback.name, |v| &v.name),
            0,
            &mut used,
        );
        let c1 = sanitize_ctor_ident("v1", 1, &mut used);
        return emit_flag_enum_body(s, ename, eh, tag_offset, tag_size, tag_bits, &c0, &c1);
    };

    let c0 = sanitize_ctor_ident(&v0.name, 0, &mut used);
    let c1 = sanitize_ctor_ident(&v1.name, 1, &mut used);
    emit_flag_enum_body(s, ename, eh, tag_offset, tag_size, tag_bits, &c0, &c1);
}

#[allow(clippy::too_many_arguments)]
fn emit_flag_enum_body(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
    tag_bits: u64,
    c0: &str,
    c1: &str,
) {
    writeln!(
        s,
        "/-- Typed 2-variant flag enum `{}` ({} bytes, 0/1 {}-bit tag at offset {}). -/",
        eh.name, eh.size, tag_bits, tag_offset
    )
    .unwrap();
    writeln!(s, "inductive {ename} where").unwrap();
    writeln!(s, "  | {c0}").unwrap();
    writeln!(s, "  | {c1}").unwrap();
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    writeln!(
        s,
        "@[expose] def {ename}.codec : VDec.High.FlagEnumCodec {ename} {tag_bits} where"
    )
    .unwrap();
    writeln!(s, "  size := {}", eh.size).unwrap();
    writeln!(s, "  tagOffset := {tag_offset}").unwrap();
    writeln!(s, "  tagSize := {tag_size}").unwrap();
    writeln!(
        s,
        "  decode := fun raw => if raw == 0#{tag_bits} then some .{c0} else if raw == 1#{tag_bits} then some .{c1} else none"
    )
    .unwrap();
    writeln!(s, "  encode := fun").unwrap();
    writeln!(s, "    | .{c0} => 0#{tag_bits}").unwrap();
    writeln!(s, "    | .{c1} => 1#{tag_bits}").unwrap();
    writeln!(
        s,
        "  valid := fun raw => raw == 0#{tag_bits} || raw == 1#{tag_bits}"
    )
    .unwrap();
    writeln!(s, "  decode_encode := fun v => by").unwrap();
    writeln!(s, "    cases v <;> decide").unwrap();
}

#[allow(clippy::too_many_arguments)]
fn emit_single_word_niche_lean(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
    niche_value: u64,
    payload_variant: &str,
    niche_variant: &str,
) {
    let word_bits = eh.size.clamp(1, 8) * 8;
    let mut used = BTreeSet::new();
    let niche_ctor = sanitize_ctor_ident(niche_variant, 0, &mut used);
    let payload_ctor = sanitize_ctor_ident(payload_variant, 1, &mut used);

    writeln!(
        s,
        "/-- Typed single-word niche enum `{}` ({} bytes, niche `{}` at offset {}). -/",
        eh.name, eh.size, niche_value, tag_offset
    )
    .unwrap();
    writeln!(s, "inductive {ename} where").unwrap();
    writeln!(s, "  | {niche_ctor}").unwrap();
    writeln!(s, "  | {payload_ctor} (payload : BitVec {word_bits})").unwrap();
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    writeln!(
        s,
        "@[expose] def {ename}.codec : VDec.High.SingleWordNicheCodec {ename} {word_bits} where"
    )
    .unwrap();
    writeln!(s, "  size := {}", eh.size).unwrap();
    writeln!(s, "  tagOffset := {tag_offset}").unwrap();
    writeln!(s, "  tagSize := {tag_size}").unwrap();
    writeln!(s, "  nicheValue := {niche_value}#{word_bits}").unwrap();
    writeln!(
        s,
        "  decode := fun raw => if raw == {niche_value}#{word_bits} then .{niche_ctor} else .{payload_ctor} raw"
    )
    .unwrap();
    writeln!(s, "  encode := fun").unwrap();
    writeln!(s, "    | .{niche_ctor} => {niche_value}#{word_bits}").unwrap();
    writeln!(s, "    | .{payload_ctor} payload => payload").unwrap();
    writeln!(s, "  valid := fun").unwrap();
    writeln!(s, "    | .{niche_ctor} => true").unwrap();
    writeln!(
        s,
        "    | .{payload_ctor} payload => payload != {niche_value}#{word_bits}"
    )
    .unwrap();
    writeln!(s, "  decode_encode := fun v hv => by").unwrap();
    writeln!(s, "    cases v with").unwrap();
    writeln!(s, "    | {niche_ctor} => simp").unwrap();
    writeln!(s, "    | {payload_ctor} payload => simp_all").unwrap();
}

#[allow(clippy::too_many_arguments)]
fn emit_packed2_niche_lean(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
    niche_value: u64,
    payload_variant: &str,
    niche_variant: &str,
) {
    let tag_bits = tag_size.clamp(1, 8) * 8;
    let mut used = BTreeSet::new();
    let niche_ctor = sanitize_ctor_ident(niche_variant, 0, &mut used);
    let payload_ctor = sanitize_ctor_ident(payload_variant, 1, &mut used);

    let (tag_word_expr, niche_w0, niche_w1) = if tag_offset < 8 {
        let shift = tag_offset * 8;
        let expr = if shift == 0 && tag_bits == 64 {
            "w0".to_string()
        } else if shift == 0 {
            format!("w0.truncate {tag_bits}")
        } else {
            format!("(w0 >>> {shift}#64).truncate {tag_bits}")
        };
        let packed = niche_value.wrapping_shl(shift as u32);
        (expr, format!("{packed}#64"), "0#64".to_string())
    } else {
        let shift = (tag_offset - 8) * 8;
        let expr = if shift == 0 && tag_bits == 64 {
            "w1".to_string()
        } else if shift == 0 {
            format!("w1.truncate {tag_bits}")
        } else {
            format!("(w1 >>> {shift}#64).truncate {tag_bits}")
        };
        let packed = niche_value.wrapping_shl(shift as u32);
        (expr, "0#64".to_string(), format!("{packed}#64"))
    };

    writeln!(
        s,
        "/-- Typed 16-byte two-word niche enum `{}` (niche `{}` at offset {}, {} bytes). -/",
        eh.name, niche_value, tag_offset, tag_size
    )
    .unwrap();
    writeln!(s, "inductive {ename} where").unwrap();
    writeln!(s, "  | {niche_ctor}").unwrap();
    writeln!(
        s,
        "  | {payload_ctor} (w0 : BitVec 64) (w1 : BitVec 64)"
    )
    .unwrap();
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    writeln!(
        s,
        "@[expose] def {ename}.codec : VDec.High.Packed2NicheCodec {ename} where"
    )
    .unwrap();
    writeln!(s, "  size := {}", eh.size).unwrap();
    writeln!(s, "  tagOffset := {tag_offset}").unwrap();
    writeln!(s, "  tagSize := {tag_size}").unwrap();
    writeln!(s, "  nicheValue := {niche_value}#{tag_bits}").unwrap();
    writeln!(
        s,
        "  decode := fun (w0, w1) => if {tag_word_expr} == {niche_value}#{tag_bits} then .{niche_ctor} else .{payload_ctor} w0 w1"
    )
    .unwrap();
    writeln!(s, "  encode := fun").unwrap();
    writeln!(s, "    | .{niche_ctor} => ({niche_w0}, {niche_w1})").unwrap();
    writeln!(s, "    | .{payload_ctor} w0 w1 => (w0, w1)").unwrap();
    writeln!(s, "  valid := fun").unwrap();
    writeln!(s, "    | .{niche_ctor} => true").unwrap();
    writeln!(
        s,
        "    | .{payload_ctor} w0 w1 => {tag_word_expr} != {niche_value}#{tag_bits}"
    )
    .unwrap();
    writeln!(s, "  decode_encode := fun v hv => by").unwrap();
    writeln!(s, "    cases v with").unwrap();
    writeln!(s, "    | {niche_ctor} => decide").unwrap();
    writeln!(s, "    | {payload_ctor} w0 w1 => simp_all").unwrap();
}

fn emit_tagged_union_lean(
    s: &mut String,
    ename: &str,
    eh: &EnumHint,
    tag_offset: u64,
    tag_size: u64,
) {
    let tag_bits = tag_size.clamp(1, 8) * 8;
    let tag_lens = scalar_field_lens_ctor(tag_size.clamp(1, 8))
        .unwrap_or("VDec.High.FieldLens.u8");

    let mut used_ctors = BTreeSet::new();
    struct PreparedField {
        ident: String,
        offset: u64,
        size: u64,
    }
    struct PreparedVariant {
        ctor: String,
        discr: Option<u64>,
        is_default: bool,
        fields: Vec<PreparedField>,
    }

    let prepared: Vec<PreparedVariant> = eh
        .variants
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let ctor = sanitize_ctor_ident(&v.name, i, &mut used_ctors);
            let mut used_fields = BTreeSet::new();
            let fields = v
                .fields
                .iter()
                .enumerate()
                .filter(|(_, f)| f.size > 0)
                .map(|(fi, f)| {
                    let base = sanitize_lean_ident(&f.name, &format!("f{fi}"));
                    let ident = if used_fields.insert(base.clone()) {
                        base
                    } else {
                        let mut k = 1usize;
                        loop {
                            let cand = format!("{base}_{k}");
                            if used_fields.insert(cand.clone()) {
                                break cand;
                            }
                            k += 1;
                        }
                    };
                    PreparedField {
                        ident,
                        offset: f.offset,
                        size: f.size,
                    }
                })
                .collect();
            PreparedVariant {
                ctor,
                discr: v.discr_value.map(|d| mask_to_byte_width(d, tag_size.max(1))),
                is_default: v.is_default_variant,
                fields,
            }
        })
        .collect();

    writeln!(
        s,
        "/-- Typed tagged union `{}` ({} bytes, {}-bit discriminant at offset {}). -/",
        eh.name, eh.size, tag_bits, tag_offset
    )
    .unwrap();
    writeln!(s, "inductive {ename} where").unwrap();
    for v in &prepared {
        if v.fields.is_empty() {
            writeln!(s, "  | {}", v.ctor).unwrap();
        } else {
            let params: Vec<String> = v
                .fields
                .iter()
                .map(|f| match f.size {
                    1 | 2 | 4 | 8 => format!("({} : BitVec {})", f.ident, f.size * 8),
                    _ => format!("({} : List (BitVec 8))", f.ident),
                })
                .collect();
            writeln!(s, "  | {} {}", v.ctor, params.join(" ")).unwrap();
        }
    }
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    writeln!(
        s,
        "@[expose] def {ename}.codec : VDec.High.TaggedEnumCodec {ename} {tag_bits} where"
    )
    .unwrap();
    writeln!(s, "  size := {}", eh.size).unwrap();
    writeln!(s, "  tagOffset := {tag_offset}").unwrap();
    writeln!(s, "  tagSize := {tag_size}").unwrap();

    // decode
    writeln!(s, "  decode := fun obs => do").unwrap();
    writeln!(
        s,
        "    let tag ← VDec.High.readOptField ({tag_lens} {tag_offset}) obs"
    )
    .unwrap();

    let explicit_vars: Vec<&PreparedVariant> = prepared
        .iter()
        .filter(|v| !v.is_default && v.discr.is_some())
        .collect();
    let default_var = prepared.iter().find(|v| v.is_default);

    let emit_decode_arm = |s: &mut String, v: &PreparedVariant, indent: &str| {
        if v.fields.is_empty() {
            writeln!(s, "{indent}some .{}", v.ctor).unwrap();
        } else {
            writeln!(s, "{indent}do").unwrap();
            for f in &v.fields {
                if let Some(flens) = scalar_field_lens_ctor(f.size) {
                    writeln!(
                        s,
                        "{indent}  let {} ← VDec.High.readOptField ({flens} {}) obs",
                        f.ident, f.offset
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "{indent}  let {} ← VDec.High.readOptBytes obs {} {}",
                        f.ident, f.offset, f.size
                    )
                    .unwrap();
                }
            }
            let args: Vec<&str> = v.fields.iter().map(|f| f.ident.as_str()).collect();
            writeln!(s, "{indent}  some (.{} {})", v.ctor, args.join(" ")).unwrap();
        }
    };

    for v in &explicit_vars {
        let discr = v.discr.unwrap();
        writeln!(s, "    if tag == {discr}#{tag_bits} then").unwrap();
        emit_decode_arm(s, v, "      ");
        writeln!(s, "    else").unwrap();
    }
    if let Some(dv) = default_var {
        emit_decode_arm(s, dv, "      ");
    } else {
        writeln!(s, "      none").unwrap();
    }

    // Precompute discriminants and sorted patches per variant (shared by `encode` and `decode_encode`).
    enum PatchKind {
        Tag,
        ScalarField { ident: String, lens: &'static str },
        BytesField,
    }
    struct PatchEntry {
        offset: u64,
        size: u64,
        expr: String,
        kind: PatchKind,
    }
    let explicit_discrs: BTreeSet<u64> = explicit_vars.iter().filter_map(|v| v.discr).collect();
    let variant_plans: Vec<(u64, Vec<PatchEntry>)> = prepared
        .iter()
        .enumerate()
        .map(|(idx, v)| {
            let discr = v.discr.unwrap_or_else(|| {
                (0u64..)
                    .map(|d| mask_to_byte_width(d, tag_size.max(1)))
                    .find(|d| !explicit_discrs.contains(d))
                    .unwrap_or(idx as u64)
            });
            let mut patches: Vec<PatchEntry> = vec![PatchEntry {
                offset: tag_offset,
                size: tag_size.clamp(1, 8),
                expr: format!(
                    "VDec.High.FieldPatch.ofLens ({tag_lens} {tag_offset}) {discr}#{tag_bits}"
                ),
                kind: PatchKind::Tag,
            }];
            for f in &v.fields {
                if let Some(flens) = scalar_field_lens_ctor(f.size) {
                    patches.push(PatchEntry {
                        offset: f.offset,
                        size: f.size,
                        expr: format!(
                            "VDec.High.FieldPatch.ofLens ({flens} {}) {}",
                            f.offset, f.ident
                        ),
                        kind: PatchKind::ScalarField {
                            ident: f.ident.clone(),
                            lens: flens,
                        },
                    });
                } else {
                    patches.push(PatchEntry {
                        offset: f.offset,
                        size: f.size,
                        expr: format!("VDec.High.FieldPatch.ofBytes {} {}", f.offset, f.ident),
                        kind: PatchKind::BytesField,
                    });
                }
            }
            patches.sort_by_key(|p| p.offset);
            (discr, patches)
        })
        .collect();

    // encode
    writeln!(s, "  encode := fun").unwrap();
    for (v, (_, patches)) in prepared.iter().zip(&variant_plans) {
        let pat_args: Vec<&str> = v.fields.iter().map(|f| f.ident.as_str()).collect();
        let pat = if pat_args.is_empty() {
            format!(".{}", v.ctor)
        } else {
            format!(".{} {}", v.ctor, pat_args.join(" "))
        };
        writeln!(s, "    | {pat} =>").unwrap();
        writeln!(
            s,
            "      VDec.High.writeOptPatches (List.replicate {} (none : Option (BitVec 8))) [",
            eh.size
        )
        .unwrap();
        for (pi, p) in patches.iter().enumerate() {
            let comma = if pi + 1 < patches.len() { "," } else { "" };
            writeln!(s, "        {}{comma}", p.expr).unwrap();
        }
        writeln!(s, "      ]").unwrap();
    }

    // valid
    let valid_expr = if default_var.is_some() {
        "true".to_string()
    } else if explicit_vars.is_empty() {
        "false".to_string()
    } else {
        explicit_vars
            .iter()
            .map(|v| format!("tag == {}#{tag_bits}", v.discr.unwrap()))
            .collect::<Vec<_>>()
            .join(" || ")
    };
    writeln!(s, "  valid := fun tag => {valid_expr}").unwrap();

    // decode_encode
    writeln!(s, "  decode_encode := fun v => by").unwrap();
    let all_scalar = variant_plans
        .iter()
        .all(|(_, ps)| ps.iter().all(|p| !matches!(p.kind, PatchKind::BytesField)));
    if prepared.is_empty() || !all_scalar {
        writeln!(
            s,
            "    cases v <;> simp [VDec.High.writeOptPatches, VDec.High.readOptField]"
        )
        .unwrap();
    } else {
        writeln!(s, "    cases v with").unwrap();
        let explicit_discr_list: Vec<u64> = explicit_vars.iter().filter_map(|v| v.discr).collect();
        for (v, (discr, patches)) in prepared.iter().zip(&variant_plans) {
            let pat_args: Vec<&str> = v.fields.iter().map(|f| f.ident.as_str()).collect();
            let arm_hdr = if pat_args.is_empty() {
                v.ctor.clone()
            } else {
                format!("{} {}", v.ctor, pat_args.join(" "))
            };
            writeln!(s, "    | {arm_hdr} =>").unwrap();
            let spans_str = patches
                .iter()
                .map(|p| format!("⟨{}, {}⟩", p.offset, p.size))
                .collect::<Vec<_>>()
                .join(", ");
            let patches_str = patches
                .iter()
                .map(|p| p.expr.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            let schema_expr = format!("⟨[{spans_str}], {}⟩", eh.size);
            writeln!(
                s,
                "      have hschema : ({schema_expr} : VDec.High.StructSchema).isSortedNonOverlapping = true := by decide"
            )
            .unwrap();

            let mut read_hyps = Vec::new();
            for (pi, p) in patches.iter().enumerate() {
                match &p.kind {
                    PatchKind::Tag => {
                        writeln!(
                            s,
                            "      have htag := VDec.High.readOptField_writeOptPatches_at (List.replicate {} (none : Option (BitVec 8))) [{patches_str}] {schema_expr} hschema rfl (by simp) ({tag_lens} {tag_offset}) {discr}#{tag_bits} {pi} (by simp) rfl",
                            eh.size
                        )
                        .unwrap();
                        read_hyps.push("htag".to_string());
                    }
                    PatchKind::ScalarField { ident, lens } => {
                        let hname = format!("hf_{pi}");
                        writeln!(
                            s,
                            "      have {hname} := VDec.High.readOptField_writeOptPatches_at (List.replicate {} (none : Option (BitVec 8))) [{patches_str}] {schema_expr} hschema rfl (by simp) ({lens} {}) {ident} {pi} (by simp) rfl",
                            eh.size, p.offset
                        )
                        .unwrap();
                        read_hyps.push(hname);
                    }
                    PatchKind::BytesField => unreachable!(),
                }
            }

            let preceding_discrs: Vec<u64> = if v.is_default {
                explicit_discr_list.clone()
            } else {
                explicit_discr_list
                    .iter()
                    .copied()
                    .take_while(|&d| d != *discr)
                    .collect()
            };
            let mut ne_hyps = Vec::new();
            for (ni, prev_d) in preceding_discrs.iter().enumerate() {
                let hne = format!("hne_{ni}");
                writeln!(
                    s,
                    "      have {hne} : (({discr}#{tag_bits} == {prev_d}#{tag_bits}) : Bool) = false := by decide"
                )
                .unwrap();
                ne_hyps.push(hne);
            }

            let mut simp_items = read_hyps;
            simp_items.push("bind".to_string());
            simp_items.push("Option.bind_some".to_string());
            if !ne_hyps.is_empty() {
                simp_items.extend(ne_hyps);
                simp_items.push("Bool.false_eq_true".to_string());
            }
            if !v.is_default {
                simp_items.push("beq_self_eq_true".to_string());
            }
            if !v.is_default || !preceding_discrs.is_empty() {
                simp_items.push("↓reduceIte".to_string());
            }
            writeln!(s, "      dsimp only").unwrap();
            writeln!(s, "      simp only [{}]", simp_items.join(", ")).unwrap();
        }
    }
}

/// Emit a Lean 4 `VDec.High.ArrayFieldLens` definition (and, for scalar element widths, a typed
/// `VDec.High.ArrayLens` alias) for a fixed-length `[T; N]` struct field targeting
/// `ProofLib.VDec.High.EnumLens`.
pub fn emit_array_field_lens_lean(struct_name: &str, af: &ArrayFieldHint) -> String {
    let sname = sanitize_enum_type_name(struct_name);
    let fname = sanitize_lean_ident(&af.name, "arr");
    let elem_desc = af.elem_type_name.as_deref().unwrap_or("bytes");
    let elem_width = if !af.is_elem_struct {
        scalar_mem_width(af.elem_size)
            .map(|w| format!("some {w}"))
            .unwrap_or_else(|| "none".to_string())
    } else {
        "none".to_string()
    };

    let mut s = String::new();
    writeln!(
        s,
        "/-- Fixed-length array field lens for `{sname}.{fname}` (`[{elem_desc}; {}]`, {}-byte stride at offset {}). -/",
        af.elem_count, af.elem_size, af.offset
    )
    .unwrap();
    writeln!(
        s,
        "@[expose] def {sname}.{fname}ArrayLens : VDec.High.ArrayFieldLens where"
    )
    .unwrap();
    writeln!(s, "  baseOff := {}", af.offset).unwrap();
    writeln!(s, "  stride := {}", af.elem_size).unwrap();
    writeln!(s, "  count := {}", af.elem_count).unwrap();
    writeln!(s, "  elemWidth := {elem_width}").unwrap();

    if !af.is_elem_struct
        && let Some((arr_ctor, bits)) = scalar_array_lens_ctor(af.elem_size)
    {
        writeln!(
            s,
            "\n@[expose] def {sname}.{fname}Lens : VDec.High.ArrayLens (BitVec {bits}) :=\n  {arr_ctor} {} {}",
            af.offset, af.elem_count
        )
        .unwrap();
    }

    s
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::process::Command;

    #[test]
    fn classify_and_emit_c_enum() {
        let variants = vec![
            EnumVariantHint {
                name: "Red".into(),
                discr_value: Some(0),
                is_default_variant: false,
                fields: vec![],
            },
            EnumVariantHint {
                name: "Green".into(),
                discr_value: Some(1),
                is_default_variant: false,
                fields: vec![],
            },
            EnumVariantHint {
                name: "Blue".into(),
                discr_value: Some(2),
                is_default_variant: false,
                fields: vec![],
            },
        ];
        let repr = classify_enum_repr(1, 0, 1, &variants);
        assert_eq!(
            repr,
            EnumReprKind::CEnum {
                tag_offset: 0,
                tag_size: 1
            }
        );

        let eh = EnumHint {
            name: "my_mod::Color".into(),
            size: 1,
            repr,
            variants,
        };
        let lean = emit_enum_codec_lean(&eh);
        assert!(lean.contains("inductive Color where"), "{lean}");
        assert!(lean.contains("  | red"), "{lean}");
        assert!(lean.contains("  | green"), "{lean}");
        assert!(lean.contains("  | blue"), "{lean}");
        assert!(
            lean.contains("def Color.codec : VDec.High.CEnumCodec Color 8 where"),
            "{lean}"
        );
        assert!(lean.contains("decode :="), "{lean}");
        assert!(lean.contains("encode :="), "{lean}");
        assert!(lean.contains("valid :="), "{lean}");
        assert!(lean.contains("decode_encode :="), "{lean}");
    }

    #[test]
    fn classify_and_emit_flag_enum() {
        let variants = vec![
            EnumVariantHint {
                name: "Off".into(),
                discr_value: Some(0),
                is_default_variant: false,
                fields: vec![],
            },
            EnumVariantHint {
                name: "On".into(),
                discr_value: Some(1),
                is_default_variant: false,
                fields: vec![],
            },
        ];
        let repr = classify_enum_repr(1, 0, 1, &variants);
        assert_eq!(
            repr,
            EnumReprKind::FlagEnum {
                tag_offset: 0,
                tag_size: 1
            }
        );

        let eh = EnumHint {
            name: "Flag".into(),
            size: 1,
            repr,
            variants,
        };
        let lean = emit_enum_codec_lean(&eh);
        assert!(lean.contains("inductive Flag where"), "{lean}");
        assert!(lean.contains("  | off"), "{lean}");
        assert!(lean.contains("  | on"), "{lean}");
        assert!(
            lean.contains("def Flag.codec : VDec.High.FlagEnumCodec Flag 8 where"),
            "{lean}"
        );
        assert!(lean.contains("raw == 0#8 || raw == 1#8"), "{lean}");
        assert!(lean.contains("decode_encode :="), "{lean}");
    }

    #[test]
    fn classify_and_emit_single_word_niche_option_nonzero_u64() {
        let variants = vec![
            EnumVariantHint {
                name: "None".into(),
                discr_value: Some(0),
                is_default_variant: false,
                fields: vec![],
            },
            EnumVariantHint {
                name: "Some".into(),
                discr_value: None,
                is_default_variant: true,
                fields: vec![EnumVariantField {
                    name: "__0".into(),
                    offset: 0,
                    size: 8,
                    type_name: Some("core::num::nonzero::NonZero<u64>".into()),
                }],
            },
        ];
        let repr = classify_enum_repr(8, 0, 8, &variants);
        assert_eq!(
            repr,
            EnumReprKind::SingleWordNiche {
                tag_offset: 0,
                tag_size: 8,
                niche_value: 0,
                payload_variant: "Some".into(),
                niche_variant: "None".into(),
            }
        );

        let eh = EnumHint {
            name: "core::option::Option<core::num::nonzero::NonZeroU64>".into(),
            size: 8,
            repr,
            variants,
        };
        let lean = emit_enum_codec_lean(&eh);
        assert!(lean.contains("inductive OptionNonZeroU64 where"), "{lean}");
        assert!(lean.contains("  | none"), "{lean}");
        assert!(lean.contains("  | some (payload : BitVec 64)"), "{lean}");
        assert!(
            lean.contains(
                "def OptionNonZeroU64.codec : VDec.High.SingleWordNicheCodec OptionNonZeroU64 64 where"
            ),
            "{lean}"
        );
        assert!(lean.contains("nicheValue := 0#64"), "{lean}");
        assert!(lean.contains("payload != 0#64"), "{lean}");
        assert!(lean.contains("decode_encode :="), "{lean}");
    }

    #[test]
    fn classify_and_emit_packed2_niche_option_str_ref() {
        let variants = vec![
            EnumVariantHint {
                name: "None".into(),
                discr_value: Some(0),
                is_default_variant: false,
                fields: vec![],
            },
            EnumVariantHint {
                name: "Some".into(),
                discr_value: None,
                is_default_variant: true,
                fields: vec![EnumVariantField {
                    name: "__0".into(),
                    offset: 0,
                    size: 16,
                    type_name: Some("StrRef".into()),
                }],
            },
        ];
        let repr = classify_enum_repr(16, 0, 8, &variants);
        assert_eq!(
            repr,
            EnumReprKind::Packed2Niche {
                tag_offset: 0,
                tag_size: 8,
                niche_value: 0,
                payload_variant: "Some".into(),
                niche_variant: "None".into(),
            }
        );

        let eh = EnumHint {
            name: "Option<StrRef>".into(),
            size: 16,
            repr,
            variants,
        };
        let lean = emit_enum_codec_lean(&eh);
        assert!(lean.contains("inductive OptionStrRef where"), "{lean}");
        assert!(lean.contains("  | none"), "{lean}");
        assert!(
            lean.contains("  | some (w0 : BitVec 64) (w1 : BitVec 64)"),
            "{lean}"
        );
        assert!(
            lean.contains("def OptionStrRef.codec : VDec.High.Packed2NicheCodec OptionStrRef where"),
            "{lean}"
        );
        assert!(lean.contains("nicheValue := 0#64"), "{lean}");
        assert!(lean.contains("w0 == 0#64"), "{lean}");
        assert!(lean.contains("w0 != 0#64"), "{lean}");
        assert!(lean.contains("decode_encode :="), "{lean}");
    }

    #[test]
    fn classify_and_emit_tagged_union_result_u64_u32() {
        let variants = vec![
            EnumVariantHint {
                name: "Ok".into(),
                discr_value: Some(0),
                is_default_variant: false,
                fields: vec![EnumVariantField {
                    name: "__0".into(),
                    offset: 8,
                    size: 8,
                    type_name: Some("u64".into()),
                }],
            },
            EnumVariantHint {
                name: "Err".into(),
                discr_value: Some(1),
                is_default_variant: false,
                fields: vec![EnumVariantField {
                    name: "__0".into(),
                    offset: 8,
                    size: 4,
                    type_name: Some("u32".into()),
                }],
            },
        ];
        let repr = classify_enum_repr(16, 0, 4, &variants);
        assert_eq!(
            repr,
            EnumReprKind::TaggedUnion {
                tag_offset: 0,
                tag_size: 4
            }
        );

        let eh = EnumHint {
            name: "core::result::Result<u64, u32>".into(),
            size: 16,
            repr,
            variants,
        };
        let lean = emit_enum_codec_lean(&eh);
        assert!(lean.contains("inductive ResultU64U32 where"), "{lean}");
        assert!(lean.contains("  | ok (p__0 : BitVec 64)"), "{lean}");
        assert!(lean.contains("  | err (p__0 : BitVec 32)"), "{lean}");
        assert!(
            lean.contains(
                "def ResultU64U32.codec : VDec.High.TaggedEnumCodec ResultU64U32 32 where"
            ),
            "{lean}"
        );
        assert!(lean.contains("tagOffset := 0"), "{lean}");
        assert!(lean.contains("tagSize := 4"), "{lean}");
        assert!(lean.contains("decode :="), "{lean}");
        assert!(lean.contains("encode :="), "{lean}");
        assert!(lean.contains("valid :="), "{lean}");
        assert!(lean.contains("decode_encode :="), "{lean}");
    }

    #[test]
    fn emit_fixed_u32_array_field_lens() {
        let af = ArrayFieldHint {
            name: "words".into(),
            offset: 16,
            elem_size: 4,
            elem_count: 8,
            elem_type_name: Some("u32".into()),
            is_elem_struct: false,
        };
        let lean = emit_array_field_lens_lean("crate::Packet", &af);
        assert!(
            lean.contains("def Packet.wordsArrayLens : VDec.High.ArrayFieldLens where"),
            "{lean}"
        );
        assert!(lean.contains("baseOff := 16"), "{lean}");
        assert!(lean.contains("stride := 4"), "{lean}");
        assert!(lean.contains("count := 8"), "{lean}");
        assert!(lean.contains("elemWidth := some Arm64.MemWidth.W32"), "{lean}");
        assert!(
            lean.contains("def Packet.wordsLens : VDec.High.ArrayLens (BitVec 32) :="),
            "{lean}"
        );
        assert!(lean.contains("VDec.High.ArrayLens.u32 16 8"), "{lean}");
    }

    #[test]
    fn emit_struct_array_field_lens_has_none_scalar_width() {
        let af = ArrayFieldHint {
            name: "entries".into(),
            offset: 8,
            elem_size: 24,
            elem_count: 4,
            elem_type_name: Some("Entry".into()),
            is_elem_struct: true,
        };
        let lean = emit_array_field_lens_lean("Table", &af);
        assert!(
            lean.contains("def Table.entriesArrayLens : VDec.High.ArrayFieldLens where"),
            "{lean}"
        );
        assert!(lean.contains("baseOff := 8"), "{lean}");
        assert!(lean.contains("stride := 24"), "{lean}");
        assert!(lean.contains("count := 4"), "{lean}");
        assert!(lean.contains("elemWidth := none"), "{lean}");
        assert!(!lean.contains("VDec.High.ArrayLens."), "{lean}");
    }

    #[test]
    fn invalid_bytes_return_empty() {
        let res = extract_extended_dwarf_from_bytes(b"not an elf or archive");
        assert!(res.enums.is_empty());
        assert!(res.struct_arrays.is_empty());
        assert!(res.unwrapped_maybe_uninit.is_empty());
    }

    #[test]
    fn real_rustc_dwarf5_round_trip() {
        if Command::new("rustc").arg("--version").output().is_err() {
            // Skip gracefully if rustc is unavailable in the test environment.
            return;
        }

        let tmp_base: PathBuf = std::env::var_os("CARGO_TARGET_TMPDIR")
            .map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        let work_dir = tmp_base.join(format!("arm64_decompile_dwarf_enum_{}", std::process::id()));
        std::fs::create_dir_all(&work_dir).expect("create test work dir");

        let rs_path = work_dir.join("fixture.rs");
        let obj_path = work_dir.join("fixture.o");
        let ar_path = work_dir.join("libfixture.a");

        let src = r#"
#![no_std]
use core::mem::MaybeUninit;
use core::num::NonZeroU64;

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum Color {
    Red = 0,
    Green = 1,
    Blue = 2,
}

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum Switch {
    Off = 0,
    On = 1,
}

#[repr(C)]
pub struct Holder {
    pub tag: u64,
    pub vals: [u32; 4],
    pub slot: MaybeUninit<u64>,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn use_types(
    c: Color,
    sw: Switch,
    opt_ref: Option<&u64>,
    opt_nz: Option<NonZeroU64>,
    opt_slice: Option<&[u8]>,
    res: Result<u64, u32>,
    holder: &Holder,
) -> u64 {
    let mut acc = c as u64 + sw as u64 + holder.tag + holder.vals[0] as u64;
    if let Some(p) = opt_ref {
        acc = acc.wrapping_add(*p);
    }
    if let Some(nz) = opt_nz {
        acc = acc.wrapping_add(nz.get());
    }
    if let Some(sl) = opt_slice {
        acc = acc.wrapping_add(sl.len() as u64);
    }
    match res {
        Ok(v) => acc.wrapping_add(v),
        Err(e) => acc.wrapping_add(e as u64),
    }
}
"#;
        std::fs::write(&rs_path, src).expect("write rust fixture");

        let status = Command::new("rustc")
            .args([
                "--crate-type=lib",
                "--crate-name=dwarf_enum_fixture",
                "--edition=2024",
                "-C",
                "debuginfo=2",
                "-C",
                "opt-level=0",
                "--emit=obj",
                "-o",
            ])
            .arg(&obj_path)
            .arg(&rs_path)
            .status()
            .expect("invoke rustc");
        assert!(status.success(), "rustc failed to compile DWARF5 fixture");

        let obj_bytes = std::fs::read(&obj_path).expect("read compiled object");
        let ext = extract_extended_dwarf_from_bytes(&obj_bytes);

        // 1. C-style enum `Color`
        let color = ext
            .find_enum("Color")
            .unwrap_or_else(|| panic!("missing Color enum; found: {:?}", ext.enums.keys().collect::<Vec<_>>()));
        assert_eq!(color.size, 1);
        assert_eq!(color.variants.len(), 3);
        assert!(matches!(color.repr, EnumReprKind::CEnum { tag_size: 1, .. }));

        // 2. 2-variant 0/1 `Switch` -> `FlagEnum`
        let sw = ext
            .find_enum("Switch")
            .unwrap_or_else(|| panic!("missing Switch enum; found: {:?}", ext.enums.keys().collect::<Vec<_>>()));
        assert_eq!(sw.size, 1);
        assert_eq!(sw.variants.len(), 2);
        assert!(matches!(sw.repr, EnumReprKind::FlagEnum { tag_size: 1, .. }));

        // 3. Single-word niche `Option<&u64>` and `Option<NonZeroU64>`
        let opt_ref = ext
            .enums
            .values()
            .find(|e| e.name.contains("Option<&u64>"))
            .unwrap_or_else(|| {
                panic!(
                    "missing Option<&u64>; found: {:?}",
                    ext.enums.keys().collect::<Vec<_>>()
                )
            });
        assert_eq!(opt_ref.size, 8);
        assert!(
            matches!(
                opt_ref.repr,
                EnumReprKind::SingleWordNiche {
                    tag_offset: 0,
                    tag_size: 8,
                    niche_value: 0,
                    ..
                }
            ),
            "unexpected repr for {}: {:?}",
            opt_ref.name,
            opt_ref.repr
        );

        let opt_nz = ext
            .enums
            .values()
            .find(|e| e.name.contains("Option<") && e.name.contains("NonZero"))
            .unwrap_or_else(|| {
                panic!(
                    "missing Option<NonZeroU64>; found: {:?}",
                    ext.enums.keys().collect::<Vec<_>>()
                )
            });
        assert_eq!(opt_nz.size, 8);
        assert!(
            matches!(
                opt_nz.repr,
                EnumReprKind::SingleWordNiche {
                    tag_offset: 0,
                    tag_size: 8,
                    niche_value: 0,
                    ..
                }
            ),
            "unexpected repr for {}: {:?}",
            opt_nz.name,
            opt_nz.repr
        );

        // 4. 16-byte two-word niche `Option<&[u8]>`
        let opt_slice = ext
            .enums
            .values()
            .find(|e| e.name.contains("Option<&[u8]>"))
            .unwrap_or_else(|| {
                panic!(
                    "missing Option<&[u8]>; found: {:?}",
                    ext.enums.keys().collect::<Vec<_>>()
                )
            });
        assert_eq!(opt_slice.size, 16);
        assert!(
            matches!(
                opt_slice.repr,
                EnumReprKind::Packed2Niche {
                    tag_offset: 0,
                    tag_size: 8,
                    niche_value: 0,
                    ..
                }
            ),
            "unexpected repr for {}: {:?}",
            opt_slice.name,
            opt_slice.repr
        );

        // 5. Tagged union `Result<u64, u32>`
        let res_u64_u32 = ext
            .enums
            .values()
            .find(|e| e.name.contains("Result<u64, u32>"))
            .unwrap_or_else(|| {
                panic!(
                    "missing Result<u64, u32>; found: {:?}",
                    ext.enums.keys().collect::<Vec<_>>()
                )
            });
        assert!(
            matches!(res_u64_u32.repr, EnumReprKind::TaggedUnion { .. }),
            "unexpected repr for {}: {:?}",
            res_u64_u32.name,
            res_u64_u32.repr
        );
        assert_eq!(res_u64_u32.variants.len(), 2);

        // 6. Struct fixed array `Holder.vals: [u32; 4]`
        let holder_arrays = ext
            .find_struct_arrays("Holder")
            .unwrap_or_else(|| {
                panic!(
                    "missing Holder struct_arrays; found: {:?}",
                    ext.struct_arrays.keys().collect::<Vec<_>>()
                )
            });
        let vals_arr = holder_arrays
            .iter()
            .find(|a| a.name == "vals")
            .expect("missing vals array field on Holder");
        assert_eq!(vals_arr.offset, 8);
        assert_eq!(vals_arr.elem_size, 4);
        assert_eq!(vals_arr.elem_count, 4);
        assert!(!vals_arr.is_elem_struct);

        // 7. `MaybeUninit<u64>` unwrapped to `u64`
        assert!(
            ext.unwrapped_maybe_uninit
                .iter()
                .any(|(k, v)| k.contains("MaybeUninit<u64>") && v == "u64"),
            "missing MaybeUninit<u64> -> u64; found: {:?}",
            ext.unwrapped_maybe_uninit
        );

        // 8. Static archive `.a` wrapper round-trip (if `ar` is available)
        if Command::new("ar")
            .args(["rcs"])
            .arg(&ar_path)
            .arg(&obj_path)
            .status()
            .is_ok_and(|s| s.success())
        {
            let ar_bytes = std::fs::read(&ar_path).expect("read static archive");
            let ar_ext = extract_extended_dwarf_from_bytes(&ar_bytes);
            assert!(ar_ext.find_enum("Color").is_some());
            assert!(ar_ext.find_struct_arrays("Holder").is_some());
            assert!(!ar_ext.unwrapped_maybe_uninit.is_empty());
        }

        // 9. Smoke-check Lean 4 emission on all real DWARF5-recovered hints.
        for eh in [color, sw, opt_ref, opt_nz, opt_slice, res_u64_u32] {
            let emitted = emit_enum_codec_lean(eh);
            assert!(emitted.contains("inductive "), "{emitted}");
            assert!(emitted.contains("decode_encode :="), "{emitted}");
        }
        let arr_lean = emit_array_field_lens_lean("Holder", vals_arr);
        assert!(arr_lean.contains("VDec.High.ArrayFieldLens"), "{arr_lean}");

        let _ = std::fs::remove_dir_all(&work_dir);
    }

    #[test]
    fn merge_prefers_definition_over_declaration_in_both_orders() {
        let decl = EnumHint {
            name: "Status".into(),
            size: 0,
            repr: EnumReprKind::CEnum {
                tag_offset: 0,
                tag_size: 0,
            },
            variants: vec![],
        };
        let defn = EnumHint {
            name: "Status".into(),
            size: 4,
            repr: EnumReprKind::CEnum {
                tag_offset: 0,
                tag_size: 4,
            },
            variants: vec![
                EnumVariantHint {
                    name: "Ok".into(),
                    discr_value: Some(0),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "Busy".into(),
                    discr_value: Some(1),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "Fail".into(),
                    discr_value: Some(2),
                    is_default_variant: false,
                    fields: vec![],
                },
            ],
        };

        let mut a = DwarfExtendedTypes::default();
        a.enums.insert("Status".into(), decl.clone());
        let mut b = DwarfExtendedTypes::default();
        b.enums.insert("Status".into(), defn.clone());
        a.merge(b);
        assert_eq!(a.enums["Status"], defn);

        let mut c = DwarfExtendedTypes::default();
        c.enums.insert("Status".into(), defn.clone());
        let mut d = DwarfExtendedTypes::default();
        d.enums.insert("Status".into(), decl);
        c.merge(d);
        assert_eq!(c.enums["Status"], defn);
        assert_eq!(MAX_TYPE_DEPTH, 48);
    }
}
