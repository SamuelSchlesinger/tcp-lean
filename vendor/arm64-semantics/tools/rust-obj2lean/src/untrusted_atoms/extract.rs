// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Per-section `CodeAtom` / `ObjDataAtom` / `ExportDef` extraction from `ObjObject`s
//! (`[OUTSIDE TCB]`).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};

use crate::trusted_common::{
    ObjObject, ObjReloc, ObjSection, ObjSymbol, RelocKind, RelocType, SecKind, SymBind, SymKind,
    SymSection, is_relro_data,
};
use crate::untrusted_atoms::{
    AtomBundle, AtomIdIr, CodeAtomIr, DataAtomIr, DataKindIr, ExportDefIr, RelocSiteIr,
    SkippedTlsSection, TargetRefIr, cxx_demangle,
};

/// Maximum character length for demangled C++ identifier stems so verbose template instantiations
/// stay compact as Lean declaration names.
const MAX_CPP_IDENT_STEM_LEN: usize = 64;

fn is_weak_bind(bind: SymBind) -> bool {
    matches!(bind, SymBind::Weak | SymBind::GnuUnique)
}

fn matches_extern_boundary(boundary: &BTreeSet<String>, sym: &ObjSymbol) -> bool {
    if boundary.is_empty() {
        return false;
    }
    boundary.contains(&sym.raw_name)
        || boundary.contains(&sym.name)
        || cxx_demangle::demangle_cpp_full(&sym.raw_name)
            .is_some_and(|d| boundary.contains(&d))
}

/// Options controlling per-section atom extraction.
#[derive(Clone, Debug, Default)]
pub struct ExtractOptions {
    /// Rewrite non-weak `TargetRef::Sym` references matching a strong `ExportDef` in the bundle
    /// directly to `TargetRef::Atom` (`ObjUnit.bindCodeAtom` / `ObjUnit.bindDataAtom`).
    pub bind_strong_exports: bool,
    /// Defined function/object raw names treated as external call/reference boundaries: their
    /// defining sections and `ExportDef`s are omitted from the extracted bundle so references
    /// remain `TargetRef::Sym`.
    pub extern_boundary: BTreeSet<String>,
}

/// Extract fine-grained per-section atoms from `objs`, using each `ObjObject::name` as its
/// `AtomId.unit`.
pub fn extract_atoms_from_objects(objs: &[ObjObject], opts: &ExtractOptions) -> Result<AtomBundle> {
    let pairs: Vec<(String, &ObjObject)> = objs.iter().map(|o| (o.name.clone(), o)).collect();
    extract_atoms(&pairs, opts)
}

/// Extract fine-grained per-section atoms and exports from `(unit_name, obj)` pairs.
pub fn extract_atoms(units: &[(String, &ObjObject)], opts: &ExtractOptions) -> Result<AtomBundle> {
    let mut seen_units = BTreeSet::new();
    for (unit_name, _) in units {
        if unit_name.is_empty() {
            bail!("atom unit name must be non-empty");
        }
        if !seen_units.insert(unit_name.as_str()) {
            bail!("duplicate atom unit name `{unit_name}`");
        }
    }

    let mut bundle = AtomBundle::default();
    let mut atom_sizes: BTreeMap<AtomIdIr, u64> = BTreeMap::new();
    let mut skipped_tls_ids: BTreeSet<AtomIdIr> = BTreeSet::new();
    let mut used_atom_idents: BTreeSet<String> = BTreeSet::new();
    let mut used_export_idents: BTreeSet<String> = BTreeSet::new();

    // First pass: identify kept code/data sections, skipped TLS sections, and boundary sections.
    let mut unit_boundary_secs: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
    for (unit_name, obj) in units {
        validate_object_symbols(unit_name, obj)?;
        let mut bsecs = BTreeSet::new();
        if !opts.extern_boundary.is_empty() {
            for sym in &obj.symbols {
                if let SymSection::Sec(sec_idx) = sym.sec
                    && sym.bind != SymBind::Local
                    && matches_extern_boundary(&opts.extern_boundary, sym)
                {
                    bsecs.insert(sec_idx);
                }
            }
        }
        for (sec_idx, sec) in obj.sections.iter().enumerate() {
            if bsecs.contains(&sec_idx) {
                continue;
            }
            let Some(sec_kind) = atom_sec_kind(sec) else {
                continue;
            };
            if sec.is_rel && !sec.relocs.is_empty() {
                bail!(
                    "unit `{unit_name}` section `{}` (#{sec_idx}) uses unsupported `SHT_REL` implicit addends",
                    sec.name
                );
            }
            let id = AtomIdIr {
                unit: unit_name.clone(),
                idx: sec_idx,
            };
            match sec_kind {
                SecKind::Tdata | SecKind::Tbss => {
                    skipped_tls_ids.insert(id);
                    bundle.skipped_tls.push(SkippedTlsSection {
                        unit: unit_name.clone(),
                        idx: sec_idx,
                        name: sec.name.clone(),
                        size: sec.size,
                    });
                }
                SecKind::Text | SecKind::Rodata | SecKind::Data | SecKind::Bss => {
                    atom_sizes.insert(id, sec.size);
                }
            }
        }
        unit_boundary_secs.insert(unit_name.as_str(), bsecs);
    }

    // Collect merged `SHN_COMMON` symbols across the bundle (for GCC/prebuilt archives compiled
    // without `-fno-common`), assigning each common block not overridden by a strong section
    // definition to the first unit declaring it with `idx = obj.sections.len() + ord`.
    #[derive(Clone)]
    struct CommonSymbolDef {
        raw_name: String,
        owner_unit: String,
        sec_idx: usize,
        size: u64,
        align: u64,
        weak: bool,
    }
    let mut strong_sec_syms: BTreeSet<String> = BTreeSet::new();
    for (unit_name, obj) in units {
        let bsecs = &unit_boundary_secs[unit_name.as_str()];
        for sym in &obj.symbols {
            if let SymSection::Sec(sec_idx) = sym.sec
                && !bsecs.contains(&sec_idx)
                && sym.bind == SymBind::Global
                && !sym.raw_name.is_empty()
            {
                strong_sec_syms.insert(sym.raw_name.clone());
            }
        }
    }
    let mut common_order: Vec<String> = Vec::new();
    let mut common_by_name: BTreeMap<String, CommonSymbolDef> = BTreeMap::new();
    let mut unit_common_count: BTreeMap<&str, usize> = BTreeMap::new();
    for (unit_name, obj) in units {
        for sym in &obj.symbols {
            if sym.sec != SymSection::Common
                || strong_sec_syms.contains(&sym.raw_name)
                || matches_extern_boundary(&opts.extern_boundary, sym)
            {
                continue;
            }
            let align = sym.value.max(1);
            if let Some(existing) = common_by_name.get_mut(&sym.raw_name) {
                existing.size = existing.size.max(sym.size);
                existing.align = existing.align.max(align);
                existing.weak &= is_weak_bind(sym.bind);
            } else {
                let ord = *unit_common_count.entry(unit_name.as_str()).or_insert(0);
                *unit_common_count.get_mut(unit_name.as_str()).unwrap() += 1;
                let sec_idx = obj.sections.len() + ord;
                common_order.push(sym.raw_name.clone());
                common_by_name.insert(
                    sym.raw_name.clone(),
                    CommonSymbolDef {
                        raw_name: sym.raw_name.clone(),
                        owner_unit: unit_name.clone(),
                        sec_idx,
                        size: sym.size,
                        align,
                        weak: is_weak_bind(sym.bind),
                    },
                );
            }
        }
    }
    let mut unit_commons: BTreeMap<&str, Vec<CommonSymbolDef>> = BTreeMap::new();
    for raw_name in &common_order {
        let cdef = &common_by_name[raw_name];
        atom_sizes.insert(
            AtomIdIr {
                unit: cdef.owner_unit.clone(),
                idx: cdef.sec_idx,
            },
            cdef.size,
        );
        unit_commons
            .entry(cdef.owner_unit.as_str())
            .or_default()
            .push(cdef.clone());
    }

    let merge_splits = collect_unit_merge_splits(
        units,
        &unit_boundary_secs,
        &unit_common_count,
        &mut atom_sizes,
    );

    // Second pass: convert relocations, build `CodeAtomIr` / `DataAtomIr`, and collect `ExportDefIr`.
    for (unit_name, obj) in units {
        let bsecs = &unit_boundary_secs[unit_name.as_str()];
        for (sec_idx, sec) in obj.sections.iter().enumerate() {
            if bsecs.contains(&sec_idx) {
                continue;
            }
            let Some(sec_kind) = atom_sec_kind(sec) else {
                continue;
            };
            if matches!(sec_kind, SecKind::Tdata | SecKind::Tbss) {
                continue;
            }
            if let Some(pieces) = merge_splits.get(&(unit_name.clone(), sec_idx)) {
                for piece in pieces {
                    let is_whole =
                        pieces.len() == 1 && piece.start == 0 && piece.end == sec.size && piece.id.idx == sec_idx;
                    let (ident, debug_name) = if is_whole {
                        (
                            choose_atom_ident(unit_name, obj, sec_idx, &sec.name, &mut used_atom_idents),
                            sec.name.clone(),
                        )
                    } else {
                        let dname = format!("{}.off{:x}", sec.name, piece.start);
                        let id_name = choose_merge_piece_ident(
                            unit_name,
                            obj,
                            sec_idx,
                            piece,
                            &dname,
                            &mut used_atom_idents,
                        );
                        (id_name, dname)
                    };
                    bundle.data.push(DataAtomIr {
                        id: piece.id.clone(),
                        ident,
                        debug_name,
                        kind: DataKindIr::Rodata,
                        align: piece.align,
                        size: piece.end - piece.start,
                        bytes: sec.bytes[piece.start as usize..piece.end as usize].to_vec(),
                        relocs: Vec::new(),
                    });
                }
                continue;
            }
            let id = AtomIdIr {
                unit: unit_name.clone(),
                idx: sec_idx,
            };
            let ident = choose_atom_ident(unit_name, obj, sec_idx, &sec.name, &mut used_atom_idents);
            let relocs = convert_section_relocs(
                unit_name,
                obj,
                sec_idx,
                &sec.name,
                &sec.relocs,
                &atom_sizes,
                &skipped_tls_ids,
                bsecs,
                &merge_splits,
            )?;

            match sec_kind {
                SecKind::Text => {
                    if sec.bytes.len() % 4 != 0 || sec.bytes.len() as u64 != sec.size {
                        bail!(
                            "unit `{unit_name}` code section `{}` (#{sec_idx}) has non-word-aligned size {} (bytes {})",
                            sec.name,
                            sec.size,
                            sec.bytes.len()
                        );
                    }
                    validate_code_relocs(unit_name, &sec.name, sec.bytes.len(), &relocs)?;
                    bundle.code.push(CodeAtomIr {
                        id,
                        ident,
                        debug_name: sec.name.clone(),
                        align: sec.align.max(4),
                        bytes: sec.bytes.clone(),
                        relocs,
                    });
                }
                SecKind::Rodata | SecKind::Data | SecKind::Bss => {
                    let kind = match sec_kind {
                        SecKind::Bss => DataKindIr::Bss,
                        SecKind::Data => DataKindIr::WritableData,
                        SecKind::Rodata => {
                            let writable = (sec.sh_flags & (object::elf::SHF_WRITE as u64)) != 0;
                            if is_relro_data(&sec.name) || writable {
                                DataKindIr::DataRelRo
                            } else {
                                DataKindIr::Rodata
                            }
                        }
                        _ => unreachable!(),
                    };
                    if kind == DataKindIr::Bss {
                        if !sec.bytes.is_empty() || !relocs.is_empty() {
                            bail!(
                                "unit `{unit_name}` `.bss` section `{}` (#{sec_idx}) must have no file bytes or relocations",
                                sec.name
                            );
                        }
                    } else if sec.bytes.len() as u64 != sec.size {
                        bail!(
                            "unit `{unit_name}` data section `{}` (#{sec_idx}) byte length {} != section size {}",
                            sec.name,
                            sec.bytes.len(),
                            sec.size
                        );
                    }
                    validate_data_relocs(unit_name, &sec.name, sec.size, &relocs)?;
                    bundle.data.push(DataAtomIr {
                        id,
                        ident,
                        debug_name: sec.name.clone(),
                        kind,
                        align: sec.align.max(1),
                        size: sec.size,
                        bytes: if kind == DataKindIr::Bss {
                            Vec::new()
                        } else {
                            sec.bytes.clone()
                        },
                        relocs,
                    });
                }
                SecKind::Tdata | SecKind::Tbss => unreachable!(),
            }
        }

        let comdat_secs: BTreeSet<usize> = obj
            .groups
            .iter()
            .filter(|g| g.is_comdat)
            .flat_map(|g| g.sections.iter().copied())
            .collect();

        for sym in &obj.symbols {
            let SymSection::Sec(sec_idx) = sym.sec else {
                continue;
            };
            if bsecs.contains(&sec_idx) {
                continue;
            }
            if !matches!(sym.bind, SymBind::Global | SymBind::Weak | SymBind::GnuUnique) {
                continue;
            }
            if !matches!(sym.kind, SymKind::Func | SymKind::Object | SymKind::Notype) {
                continue;
            }
            if sym.raw_name.is_empty() {
                continue;
            }
            let (atom, export_off) =
                if let Some(pieces) = merge_splits.get(&(unit_name.clone(), sec_idx)) {
                    let idx = pieces.partition_point(|p| p.end <= sym.value);
                    let Some(piece) = pieces.get(idx).filter(|p| p.start <= sym.value) else {
                        continue;
                    };
                    (piece.id.clone(), sym.value - piece.start)
                } else {
                    (
                        AtomIdIr {
                            unit: unit_name.clone(),
                            idx: sec_idx,
                        },
                        sym.value,
                    )
                };
            if skipped_tls_ids.contains(&atom) {
                continue;
            }
            let Some(&atom_size) = atom_sizes.get(&atom) else {
                continue;
            };
            if export_off > atom_size {
                bail!(
                    "unit `{unit_name}` export `{}` has offset 0x{export_off:x} past section #{sec_idx} size 0x{atom_size:x}",
                    sym.raw_name,
                );
            }
            let ident = choose_export_ident(&sym.raw_name, unit_name, atom.idx, &mut used_export_idents);
            bundle.exports.push(ExportDefIr {
                name: sym.raw_name.clone(),
                ident,
                atom,
                offset: export_off,
                weak: is_weak_bind(sym.bind) || comdat_secs.contains(&sec_idx),
            });
        }

        if let Some(commons) = unit_commons.get(unit_name.as_str()) {
            for cdef in commons {
                let id = AtomIdIr {
                    unit: unit_name.clone(),
                    idx: cdef.sec_idx,
                };
                let stem = sanitize_symbol_ident_stem(&cdef.raw_name);
                let atom_ident = dedup_ident(&stem, unit_name, cdef.sec_idx, &mut used_atom_idents);
                bundle.data.push(DataAtomIr {
                    id: id.clone(),
                    ident: atom_ident,
                    debug_name: format!("COMMON.{}", cdef.raw_name),
                    kind: DataKindIr::Bss,
                    align: cdef.align,
                    size: cdef.size,
                    bytes: Vec::new(),
                    relocs: Vec::new(),
                });
                let exp_ident = choose_export_ident(
                    &cdef.raw_name,
                    unit_name,
                    cdef.sec_idx,
                    &mut used_export_idents,
                );
                bundle.exports.push(ExportDefIr {
                    name: cdef.raw_name.clone(),
                    ident: exp_ident,
                    atom: id,
                    offset: 0,
                    weak: cdef.weak,
                });
            }
        }
    }

    if opts.bind_strong_exports {
        bundle.bind_strong_exports();
    }

    Ok(bundle)
}

fn validate_object_symbols(unit_name: &str, obj: &ObjObject) -> Result<()> {
    for sym in &obj.symbols {
        if sym.sec == SymSection::Common || sym.kind == SymKind::Common {
            if sym.sec != SymSection::Common
                || sym.bind == SymBind::Local
                || sym.raw_name.is_empty()
                || sym.size == 0
                || (sym.value != 0 && !sym.value.is_power_of_two())
            {
                bail!(
                    "unit `{unit_name}` symbol `{}` has malformed `SHN_COMMON` entry (size={}, align={})",
                    sym.raw_name,
                    sym.size,
                    sym.value
                );
            }
        }
        if sym.kind == SymKind::GnuIfunc {
            bail!(
                "unit `{unit_name}` symbol `{}` uses unsupported `STT_GNU_IFUNC`",
                sym.raw_name
            );
        }
        if matches!(sym.bind, SymBind::Other(_)) {
            bail!(
                "unit `{unit_name}` symbol `{}` has unsupported ELF binding {:?}",
                sym.raw_name,
                sym.bind
            );
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn convert_section_relocs(
    unit_name: &str,
    obj: &ObjObject,
    sec_idx: usize,
    sec_name: &str,
    raw_relocs: &[ObjReloc],
    atom_sizes: &BTreeMap<AtomIdIr, u64>,
    skipped_tls_ids: &BTreeSet<AtomIdIr>,
    boundary_secs: &BTreeSet<usize>,
    merge_splits: &BTreeMap<(String, usize), Vec<MergeSplitPiece>>,
) -> Result<Vec<RelocSiteIr>> {
    let mut out = Vec::with_capacity(raw_relocs.len());
    for r in raw_relocs {
        if r.rtype == RelocType::None {
            continue;
        }
        let Some(kind) = RelocKind::from_reloc_type(r.rtype) else {
            bail!(
                "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} has unsupported relocation {:?}",
                r.offset,
                r.rtype
            );
        };
        let sym = obj.symbols.get(r.sym).ok_or_else(|| {
            anyhow::anyhow!(
                "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) relocation at +0x{:x} references out-of-bounds symbol #{}",
                r.offset,
                r.sym
            )
        })?;
        let mut addend = r.addend;
        let target = match sym.sec {
            SymSection::Sec(target_sec)
                if !boundary_secs.contains(&target_sec)
                    && (sym.bind == SymBind::Local || sym.kind == SymKind::Section) =>
            {
                let target_id = AtomIdIr {
                    unit: unit_name.to_string(),
                    idx: target_sec,
                };
                if let Some(pieces) = merge_splits.get(&(unit_name.to_string(), target_sec)) {
                    let tot_i128 = (sym.value as i128) + (addend as i128);
                    let tot = u64::try_from(tot_i128).map_err(|_| {
                        anyhow::anyhow!("negative merge-section target offset at +0x{:x}", r.offset)
                    })?;
                    let idx = pieces.partition_point(|p| p.end <= tot);
                    let piece = pieces.get(idx).filter(|p| p.start <= tot).ok_or_else(|| {
                        anyhow::anyhow!("unmapped merge-section target offset 0x{tot:x} at +0x{:x}", r.offset)
                    })?;
                    let rel_off = tot - piece.start;
                    if kind.is_got_or_tls_ie() {
                        addend = 0;
                        TargetRefIr::Atom {
                            id: piece.id.clone(),
                            sec_off: rel_off,
                        }
                    } else {
                        addend = rel_off as i64;
                        TargetRefIr::Atom {
                            id: piece.id.clone(),
                            sec_off: 0,
                        }
                    }
                } else if skipped_tls_ids.contains(&target_id) {
                    if r.rtype.is_tls() && !sym.raw_name.is_empty() && sym.kind != SymKind::Section {
                        TargetRefIr::Sym {
                            name: sym.raw_name.clone(),
                            weak: is_weak_bind(sym.bind),
                        }
                    } else {
                        bail!(
                            "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} references skipped local TLS section #{target_sec}",
                            r.offset
                        );
                    }
                } else {
                    if !atom_sizes.contains_key(&target_id) {
                        bail!(
                            "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} references non-extracted section #{target_sec}",
                            r.offset
                        );
                    }
                    let mut sec_off = sym.value;
                    if kind.is_got_or_tls_ie() && addend != 0 {
                        if addend < 0 {
                            bail!(
                                "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} has negative GOT/TLS addend {addend}",
                                r.offset
                            );
                        }
                        sec_off = sec_off.checked_add(addend as u64).ok_or_else(|| {
                            anyhow::anyhow!("section offset overflow at +0x{:x}", r.offset)
                        })?;
                        addend = 0;
                    }
                    TargetRefIr::Atom {
                        id: target_id,
                        sec_off,
                    }
                }
            }
            SymSection::Undef | SymSection::Common | SymSection::Sec(_) => {
                if sym.raw_name.is_empty() {
                    bail!(
                        "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} references unnamed external/boundary symbol #{}",
                        r.offset,
                        r.sym
                    );
                }
                TargetRefIr::Sym {
                    name: sym.raw_name.clone(),
                    weak: is_weak_bind(sym.bind),
                }
            }
            SymSection::Other => {
                let ext_name = if !sym.raw_name.is_empty() {
                    Some(sym.raw_name.clone())
                } else if sym.kind == SymKind::Section {
                    let base = sym.name.split_whitespace().next().unwrap_or("");
                    if !base.is_empty() {
                        let off_i64 = i64::try_from(sym.value).map_err(|_| {
                            anyhow::anyhow!("section symbol offset overflow at +0x{:x}", r.offset)
                        })?;
                        addend = addend.checked_add(off_i64).ok_or_else(|| {
                            anyhow::anyhow!("section addend overflow at +0x{:x}", r.offset)
                        })?;
                        Some(base.to_string())
                    } else {
                        None
                    }
                } else {
                    None
                };
                let Some(name) = ext_name else {
                    bail!(
                        "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} references symbol `{}` in unsupported section Other",
                        r.offset,
                        sym.raw_name
                    );
                };
                TargetRefIr::Sym {
                    name,
                    weak: is_weak_bind(sym.bind),
                }
            }
            other => {
                bail!(
                    "unit `{unit_name}` section `{sec_name}` (#{sec_idx}) at +0x{:x} references symbol `{}` in unsupported section {:?}",
                    r.offset,
                    sym.raw_name,
                    other
                );
            }
        };
        out.push(RelocSiteIr {
            offset: r.offset,
            kind,
            target,
            addend,
        });
    }
    out.sort_by_key(|r| r.offset);
    Ok(out)
}

fn validate_code_relocs(
    unit_name: &str,
    sec_name: &str,
    byte_len: usize,
    relocs: &[RelocSiteIr],
) -> Result<()> {
    let mut prev_off: Option<u64> = None;
    for r in relocs {
        if r.offset % 4 != 0 || r.offset + 4 > byte_len as u64 {
            bail!(
                "unit `{unit_name}` code section `{sec_name}` relocation at +0x{:x} is misaligned or out of bounds (len {byte_len})",
                r.offset
            );
        }
        if matches!(r.kind, RelocKind::Abs64 | RelocKind::Abs32) {
            bail!(
                "unit `{unit_name}` code section `{sec_name}` has data relocation {:?} at +0x{:x}",
                r.kind,
                r.offset
            );
        }
        if prev_off == Some(r.offset) {
            bail!(
                "unit `{unit_name}` code section `{sec_name}` has multiple relocations at +0x{:x}",
                r.offset
            );
        }
        prev_off = Some(r.offset);
    }
    Ok(())
}

fn validate_data_relocs(
    unit_name: &str,
    sec_name: &str,
    sec_size: u64,
    relocs: &[RelocSiteIr],
) -> Result<()> {
    let mut next_allowed_off = 0u64;
    for r in relocs {
        let width = match r.kind {
            RelocKind::Abs64 => 8u64,
            RelocKind::Abs32 | RelocKind::Prel32 => 4u64,
            other => {
                bail!(
                    "unit `{unit_name}` data section `{sec_name}` has unsupported relocation {:?} at +0x{:x}",
                    other,
                    r.offset
                )
            }
        };
        if r.offset < next_allowed_off || r.offset + width > sec_size {
            bail!(
                "unit `{unit_name}` data section `{sec_name}` relocation at +0x{:x}..+0x{:x} overlaps or exceeds size 0x{sec_size:x}",
                r.offset,
                r.offset + width
            );
        }
        next_allowed_off = r.offset + width;
    }
    Ok(())
}

fn choose_atom_ident(
    unit_name: &str,
    obj: &ObjObject,
    sec_idx: usize,
    sec_name: &str,
    used: &mut BTreeSet<String>,
) -> String {
    let primary_sym = obj
        .symbols
        .iter()
        .filter(|s| {
            s.sec == SymSection::Sec(sec_idx)
                && matches!(s.kind, SymKind::Func | SymKind::Object)
                && !s.raw_name.is_empty()
        })
        .min_by_key(|s| (s.bind == SymBind::Local, s.value, &s.raw_name));

    let raw_stem = if let Some(sym) = primary_sym.filter(|s| s.value == 0) {
        sanitize_symbol_ident_stem(&sym.raw_name)
    } else if let Some(rest) = strip_section_prefix(sec_name) {
        sanitize_symbol_ident_stem(rest)
    } else if let Some(sym) = primary_sym {
        sanitize_symbol_ident_stem(&sym.raw_name)
    } else {
        format!("{}_{}_s{sec_idx}", sanitize_ident_stem(unit_name), sanitize_ident_stem(sec_name))
    };

    dedup_ident(&raw_stem, unit_name, sec_idx, used)
}

fn choose_export_ident(
    raw_name: &str,
    unit_name: &str,
    sec_idx: usize,
    used: &mut BTreeSet<String>,
) -> String {
    let stem = sanitize_symbol_ident_stem(raw_name);
    dedup_ident(&stem, unit_name, sec_idx, used)
}

pub(crate) fn strip_section_prefix(sec_name: &str) -> Option<&str> {
    for pfx in [
        ".data.rel.ro.",
        ".rodata.",
        ".text.",
        ".data.",
        ".bss.",
        ".init_array.",
        ".fini_array.",
    ] {
        if let Some(rest) = sec_name.strip_prefix(pfx)
            && !rest.is_empty()
        {
            return Some(rest);
        }
    }
    None
}

fn sanitize_symbol_ident_stem(raw: &str) -> String {
    if let Some(short) = cxx_demangle::demangle_cpp_short(raw) {
        let stem = sanitize_ident_stem(&short);
        if stem.len() <= MAX_CPP_IDENT_STEM_LEN {
            return stem;
        }
        let collapsed = cxx_demangle::strip_template_args(&short);
        let compact = sanitize_ident_stem(&collapsed);
        if compact.len() <= MAX_CPP_IDENT_STEM_LEN {
            return compact;
        }
        let mut truncated: String = compact.chars().take(MAX_CPP_IDENT_STEM_LEN).collect();
        while truncated.ends_with('_') {
            truncated.pop();
        }
        if truncated.is_empty() {
            "sec".to_string()
        } else {
            truncated
        }
    } else {
        sanitize_ident_stem(raw)
    }
}

pub(crate) fn sanitize_ident_stem(raw: &str) -> String {
    let mut out = String::new();
    let mut prev_underscore = false;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if out.is_empty() {
                if ch.is_ascii_digit() {
                    out.push('s');
                    out.push('_');
                    out.push(ch);
                } else {
                    out.push(ch.to_ascii_lowercase());
                }
            } else {
                out.push(ch);
            }
            prev_underscore = false;
        } else if !out.is_empty() && !prev_underscore {
            out.push('_');
            prev_underscore = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() {
        "sec".to_string()
    } else {
        out
    }
}

fn dedup_ident(stem: &str, unit_name: &str, sec_idx: usize, used: &mut BTreeSet<String>) -> String {
    if used.insert(stem.to_string()) {
        return stem.to_string();
    }
    let with_unit = format!("{}_{stem}", sanitize_ident_stem(unit_name));
    if used.insert(with_unit.clone()) {
        return with_unit;
    }
    let mut k = 0usize;
    loop {
        let cand = if k == 0 {
            format!("{with_unit}_s{sec_idx}")
        } else {
            format!("{with_unit}_s{sec_idx}_{k}")
        };
        if used.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

#[derive(Clone, Debug)]
struct MergeSplitPiece {
    start: u64,
    end: u64,
    align: u64,
    id: AtomIdIr,
}

fn collect_unit_merge_splits(
    units: &[(String, &ObjObject)],
    unit_boundary_secs: &BTreeMap<&str, BTreeSet<usize>>,
    unit_common_count: &BTreeMap<&str, usize>,
    atom_sizes: &mut BTreeMap<AtomIdIr, u64>,
) -> BTreeMap<(String, usize), Vec<MergeSplitPiece>> {
    let mut out = BTreeMap::new();
    for (unit_name, obj) in units {
        let bsecs = &unit_boundary_secs[unit_name.as_str()];
        let mut next_synth_idx =
            obj.sections.len() + unit_common_count.get(unit_name.as_str()).copied().unwrap_or(0);
        for (sec_idx, sec) in obj.sections.iter().enumerate() {
            if bsecs.contains(&sec_idx) {
                continue;
            }
            let Some(pieces) =
                plan_merge_split_for_section(unit_name, obj, sec_idx, sec, bsecs, &mut next_synth_idx)
            else {
                continue;
            };
            let is_whole =
                pieces.len() == 1 && pieces[0].start == 0 && pieces[0].end == sec.size && pieces[0].id.idx == sec_idx;
            if !is_whole {
                atom_sizes.remove(&AtomIdIr {
                    unit: unit_name.clone(),
                    idx: sec_idx,
                });
                for p in &pieces {
                    atom_sizes.insert(p.id.clone(), p.end - p.start);
                }
            }
            out.insert((unit_name.clone(), sec_idx), pieces);
        }
    }
    out
}

fn plan_merge_split_for_section(
    unit_name: &str,
    obj: &ObjObject,
    sec_idx: usize,
    sec: &ObjSection,
    bsecs: &BTreeSet<usize>,
    next_synth_idx: &mut usize,
) -> Option<Vec<MergeSplitPiece>> {
    let raw_pieces = compute_raw_merge_pieces(sec)?;
    let mut referenced = BTreeSet::new();
    for sym in &obj.symbols {
        if sym.sec == SymSection::Sec(sec_idx)
            && matches!(sym.bind, SymBind::Global | SymBind::Weak | SymBind::GnuUnique)
            && matches!(sym.kind, SymKind::Func | SymKind::Object | SymKind::Notype)
            && !sym.raw_name.is_empty()
        {
            if sym.value >= sec.size {
                return None;
            }
            referenced.insert(raw_pieces.partition_point(|&(_, end, _)| end <= sym.value));
        }
    }
    for (caller_idx, caller_sec) in obj.sections.iter().enumerate() {
        if bsecs.contains(&caller_idx) {
            continue;
        }
        let Some(ck) = atom_sec_kind(caller_sec) else {
            continue;
        };
        if matches!(ck, SecKind::Tdata | SecKind::Tbss) {
            continue;
        }
        for r in &caller_sec.relocs {
            if r.rtype == RelocType::None {
                continue;
            }
            let sym = obj.symbols.get(r.sym)?;
            if sym.sec != SymSection::Sec(sec_idx) {
                continue;
            }
            let tot = (sym.value as i128) + (r.addend as i128);
            if tot < 0 || (tot as u64) >= sec.size {
                return None;
            }
            let pidx = raw_pieces.partition_point(|&(_, end, _)| end <= tot as u64);
            if !(sym.bind == SymBind::Local || sym.kind == SymKind::Section) {
                if sym.value >= sec.size
                    || raw_pieces.partition_point(|&(_, end, _)| end <= sym.value) != pidx
                {
                    return None;
                }
            }
            referenced.insert(pidx);
        }
    }
    if referenced.len() == 1 {
        let &only = referenced.iter().next().unwrap();
        let (start, end, align) = raw_pieces[only];
        if start == 0 && end == sec.size {
            return Some(vec![MergeSplitPiece {
                start,
                end,
                align,
                id: AtomIdIr {
                    unit: unit_name.to_string(),
                    idx: sec_idx,
                },
            }]);
        }
    }
    let mut out = Vec::with_capacity(referenced.len());
    for pidx in referenced {
        let (start, end, align) = raw_pieces[pidx];
        let idx = *next_synth_idx;
        *next_synth_idx += 1;
        out.push(MergeSplitPiece {
            start,
            end,
            align,
            id: AtomIdIr {
                unit: unit_name.to_string(),
                idx,
            },
        });
    }
    Some(out)
}

/// Classify an allocated section for atom extraction, allowing `SHF_GROUP` on COMDAT/section-group
/// members (already validated into `ObjObject.groups` by `trusted_extractor`).
fn atom_sec_kind(sec: &ObjSection) -> Option<SecKind> {
    SecKind::classify(
        &sec.name,
        sec.sh_type,
        sec.sh_flags & !(object::elf::SHF_GROUP as u64),
    )
}

fn compute_raw_merge_pieces(sec: &ObjSection) -> Option<Vec<(u64, u64, u64)>> {
    if atom_sec_kind(sec) != Some(SecKind::Rodata)
        || (sec.sh_flags & (object::elf::SHF_WRITE as u64)) != 0
        || is_relro_data(&sec.name)
        || (sec.sh_flags & (object::elf::SHF_MERGE as u64)) == 0
        || !sec.relocs.is_empty()
        || sec.bytes.is_empty()
        || sec.bytes.len() as u64 != sec.size
    {
        return None;
    }
    let is_strings = (sec.sh_flags & (object::elf::SHF_STRINGS as u64)) != 0;
    if is_strings {
        let char_sz = match sec.entsize {
            2 => 2usize,
            4 => 4usize,
            _ => 1usize,
        };
        if sec.bytes.len() % char_sz != 0 {
            return None;
        }
        let mut pieces = Vec::new();
        let mut off = 0usize;
        while off < sec.bytes.len() {
            let mut pos = off;
            let mut found = false;
            while pos + char_sz <= sec.bytes.len() {
                if sec.bytes[pos..pos + char_sz].iter().all(|&b| b == 0) {
                    found = true;
                    break;
                }
                pos += char_sz;
            }
            if !found {
                return None;
            }
            pieces.push((off as u64, (pos + char_sz) as u64, char_sz as u64));
            off = pos + char_sz;
        }
        Some(pieces)
    } else {
        let entsize = sec.entsize as usize;
        if entsize == 0 || sec.bytes.len() % entsize != 0 {
            return None;
        }
        let piece_align = sec.entsize.min(sec.align.max(1)).max(1);
        let n = sec.bytes.len() / entsize;
        Some(
            (0..n)
                .map(|k| ((k * entsize) as u64, ((k + 1) * entsize) as u64, piece_align))
                .collect(),
        )
    }
}

fn choose_merge_piece_ident(
    unit_name: &str,
    obj: &ObjObject,
    sec_idx: usize,
    piece: &MergeSplitPiece,
    debug_name: &str,
    used: &mut BTreeSet<String>,
) -> String {
    let piece_sym = obj
        .symbols
        .iter()
        .filter(|s| {
            s.sec == SymSection::Sec(sec_idx)
                && matches!(s.kind, SymKind::Func | SymKind::Object)
                && !s.raw_name.is_empty()
                && piece.start <= s.value
                && s.value < piece.end
        })
        .min_by_key(|s| (s.bind == SymBind::Local, s.value, &s.raw_name));
    let raw_stem = if let Some(sym) = piece_sym.filter(|s| s.value == piece.start) {
        sanitize_symbol_ident_stem(&sym.raw_name)
    } else if let Some(rest) = strip_section_prefix(debug_name) {
        sanitize_symbol_ident_stem(rest)
    } else {
        format!(
            "{}_{}_s{}",
            sanitize_ident_stem(unit_name),
            sanitize_ident_stem(debug_name),
            piece.id.idx
        )
    };
    dedup_ident(&raw_stem, unit_name, piece.id.idx, used)
}
