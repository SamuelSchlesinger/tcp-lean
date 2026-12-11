// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Static AArch64 ELF64 binary atom matcher and `PT_LOAD` slice witness emitter
//! (`[OUTSIDE TCB]`).
//!
//! Matches surviving [`AtomBundle`] sections in a linked static AArch64 `ET_EXEC` ELF64 binary,
//! handling `--gc-sections` dead-atom stripping, `STB_LOCAL` / duplicate symbol names, anonymous
//! `.rodata` constants via relocation propagation, `__AArch64AbsLongThunk` 16-byte veneers and
//! 4-byte `B` trampolines, GOT slots and `GOT -> ADRP+ADD / NOP+ADR` / `ADRP+ADD -> NOP+ADR` /
//! `TLSIE -> TLSLE (MOVZ+MOVK)` relaxations, undefined weak symbols, and scattered/reversed `.bss` globals.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Result, bail};
use object::Endianness;
use object::elf;
use object::read::elf::{
    ElfFile64, FileHeader as _, ProgramHeader as _, SectionHeader as _, Sym as _,
};

use crate::trusted_common::{
    ObjObject, RelocKind, SymBind, SymKind, SymSection, lean_string_lit, upper_camel,
};
use crate::untrusted_atoms::aarch64_reloc::{
    NOP, abs_long_thunk_bytes, adr_in_range, adr_template, adr_word, adrp_in_range, adrp_word,
    branch_in_range, branch_word, decode_adr_target, decode_adrp_page, decode_branch26_target,
    decode_lo12_scaled, imm19_in_range, imm19_word, is_add_imm64, is_adr, is_adrp,
    is_ldr64_unsigned, ldr_to_add_word, lo12_aligned, lo12_word, patch_reloc_word, prel32_in_range,
    tls_ie_in_range, tlsie_movk_word, tlsie_movz_word, tstbr14_in_range, tstbr14_word,
    u64_of_bytes_le, word_of_bytes_le,
};
use crate::untrusted_atoms::emit::{
    default_apache_header_lines, include_bytes_heartbeats, render_inline_bytes,
    render_module_preamble, render_target_ref,
};
use crate::untrusted_atoms::{
    AtomBundle, AtomIdIr, CodeAtomIr, DataAtomIr, DataKindIr, RelocSiteIr, TargetRefIr,
    cxx_demangle,
};

fn is_weak_bind(bind: SymBind) -> bool {
    matches!(bind, SymBind::Weak | SymBind::GnuUnique)
}

fn export_matches_req(exp_name: &str, req: &str) -> bool {
    exp_name == req || cxx_demangle::demangle_cpp_full(exp_name).as_deref() == Some(req)
}

/// Classification of how a placed atom's ELF realization is discharged in Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElfAtomSliceKind {
    /// `checkPhdrSliceCodeAtom <hdr> <file_off> <atom> <pl> <slice> = true`
    CodePhdrSlice { file_off: u64 },
    /// Code atom using veneers or non-zero-offset GOT relaxation: emits `phdrMapsFileSlice` +
    /// `codeAtomRealizesSlice`.
    CodePhdrAndRealizes { file_off: u64 },
    /// `checkPhdrSliceRODataAtom <hdr> <file_off> <atom> <pl> <slice> = true`
    RoDataPhdrSlice { file_off: u64 },
    /// Writable data atom (or `.data.rel.ro` / zero-filled `.bss` inside a `PF_R | PF_W` file
    /// slice): emits `phdrMapsFileSlice` + `dataAtomRealizesSlice`.
    RwDataPhdrAndRealizes { file_off: u64 },
    /// `checkPhdrBssDataAtom <hdr> <atom> <pl> = true` (`O(1)`, no byte slice).
    BssPhdrRange,
}

/// Verified ELF placement and slice metadata for one surviving atom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfAtomWitness {
    pub id: AtomIdIr,
    pub ident: String,
    pub is_code: bool,
    pub data_kind: Option<DataKindIr>,
    pub vaddr: u64,
    pub size: u64,
    pub slice_kind: ElfAtomSliceKind,
    pub slice_bytes: Vec<u8>,
    pub in_static_entries: bool,
}

/// Verified ELF `PT_LOAD` slice metadata for one `.got` slot referenced by placed code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfGotWitness {
    pub target: TargetRefIr,
    pub vaddr: u64,
    pub file_off: u64,
    pub seg_flags: u32,
    pub slice_bytes: Vec<u8>,
}

/// Verified ELF `PT_LOAD` slice metadata for the `PT_TLS` `.tdata` initializer image (`p_filesz > 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfTlsInitWitness {
    pub vaddr: u64,
    pub file_off: u64,
    pub size: u64,
    pub is_rw: bool,
    pub slice_bytes: Vec<u8>,
}

/// Verified `PT_LOAD` section/sub-section slice carved verbatim from the linked ELF
/// (e.g. `.eh_frame_hdr`, `.eh_frame`, `.gcc_except_table`, and anonymous `.data` indirect
/// unwind-table pointer slots).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfRawRoSliceWitness {
    /// UpperCamel Lean identifier stem (e.g. `"EhFrameHdr"`, `"EhFrame"`, `"GccExceptTable"`).
    pub lean_stem: String,
    /// Snake-case theorem stem (e.g. `"eh_frame_hdr"`, `"eh_frame"`, `"gcc_except_table"`).
    pub thm_stem: String,
    /// Linked ELF section name (e.g. `".eh_frame_hdr"`).
    pub section_name: String,
    pub vaddr: u64,
    pub file_off: u64,
    pub size: u64,
    /// `true` when the slice lies in a writable `PF_R | PF_W` segment (emitted as `.rawRelroSlice`
    /// and frozen once to `.discarded` during static carving), `false` for read-only `.rawRoSlice`.
    pub is_rw: bool,
    pub slice_bytes: Vec<u8>,
}

/// Complete verified ELF64 placement witness for an [`AtomBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfPlacementWitness {
    pub e_entry: u64,
    pub phdr_vaddr: u64,
    pub phdr_mapped_ro: bool,
    pub pt_tls_init: Option<ElfTlsInitWitness>,
    pub unwind_slices: Vec<ElfRawRoSliceWitness>,
    pub elf_file_size: usize,
    pub e_phnum: usize,
    pub hdr_len: usize,
    pub hdr_bytes: Vec<u8>,
    pub data_kinds: BTreeMap<AtomIdIr, DataKindIr>,
    pub atom_addr: BTreeMap<AtomIdIr, u64>,
    pub sym_addr: BTreeMap<String, u64>,
    pub undef_weak: BTreeSet<String>,
    pub got_slot: BTreeMap<TargetRefIr, u64>,
    pub got_slots: Vec<ElfGotWitness>,
    pub veneer_at: BTreeMap<(AtomIdIr, u64), u64>,
    pub placed_atoms: Vec<ElfAtomWitness>,
    pub stripped_atoms: Vec<AtomIdIr>,
}

/// Configuration for [`emit_elf_placement_module`].
#[derive(Clone, Debug)]
pub struct ElfPlacementOptions {
    pub license_header: Vec<String>,
    pub title: String,
    pub provenance: Vec<(String, String)>,
    /// Lean module(s) defining the `<ident>Atom` / `<ident>AtomId` constants to import.
    pub atoms_imports: Vec<String>,
    /// Optional per-atom Lean namespace prefix (`<ns>`) qualifying `<ns>.<ident>Atom` / `<ns>.<ident>AtomId`.
    pub atom_qualifiers: BTreeMap<AtomIdIr, String>,
    /// Optional Lean namespace wrapping the emitted witness definitions and theorems.
    pub namespace: Option<String>,
    /// Identifier prefix `<p>` for `<p>HdrBytes`, `<p>Pl`, `<p><Atom>Slice`, `<p>_<atom>_slice_ok`.
    pub prefix: String,
    /// Relative path from the generated `.lean` file's directory to the `.elf` file for
    /// `include_bytes%`. When `None`, header and slice bytes are emitted as inline byte lists.
    pub elf_rel_path: Option<String>,
}

impl Default for ElfPlacementOptions {
    fn default() -> Self {
        Self {
            license_header: default_apache_header_lines(),
            title: "ELF64 Placement Witness".to_string(),
            provenance: Vec::new(),
            atoms_imports: Vec::new(),
            atom_qualifiers: BTreeMap::new(),
            namespace: None,
            prefix: "elf".to_string(),
            elf_rel_path: None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct LoadSeg {
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

#[derive(Clone, Copy, Debug)]
struct TlsSeg {
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_align: u64,
}

#[derive(Clone, Debug)]
struct ElfSymEntry {
    addr: u64,
    is_tls: bool,
    vis: u8,
}

struct ParsedStaticElf<'a> {
    bytes: &'a [u8],
    e_entry: u64,
    phdr_vaddr: u64,
    e_phnum: usize,
    hdr_len: usize,
    segs: Vec<LoadSeg>,
    pt_tls: Option<TlsSeg>,
    sec_ranges: BTreeMap<String, (u64, u64)>,
    syms_by_name: BTreeMap<String, Vec<ElfSymEntry>>,
    global_sym_addr: BTreeMap<String, u64>,
}

/// Match surviving atoms in `bundle` against `elf_bytes` (with optional `.o` symbol tables `units`
/// for `STB_LOCAL` symbol anchoring) and verify all `PT_LOAD` + relocation realization predicates.
pub fn match_elf_placement(
    bundle: &AtomBundle,
    units: &[(String, &ObjObject)],
    elf_bytes: &[u8],
    required_exports: &[String],
) -> Result<ElfPlacementWitness> {
    match_elf_placement_with_opts(bundle, units, elf_bytes, required_exports, false)
}

/// Like [`match_elf_placement`], with opt-in `carve_unwind_tables` to carve read-only linked
/// `.eh_frame_hdr`, `.eh_frame`, and `.gcc_except_table` slices as `StaticAtomKind.rawRoSlice`.
pub fn match_elf_placement_with_opts(
    bundle: &AtomBundle,
    units: &[(String, &ObjObject)],
    elf_bytes: &[u8],
    required_exports: &[String],
    carve_unwind_tables: bool,
) -> Result<ElfPlacementWitness> {
    let parsed = parse_static_elf(elf_bytes)?;
    let unit_map: BTreeMap<&str, &ObjObject> =
        units.iter().map(|(u, o)| (u.as_str(), *o)).collect();
    let incoming_atom_refs: BTreeSet<AtomIdIr> = bundle
        .code
        .iter()
        .flat_map(|c| c.relocs.iter())
        .chain(bundle.data.iter().flat_map(|d| d.relocs.iter()))
        .filter_map(|r| match &r.target {
            TargetRefIr::Atom { id, .. } => Some(id.clone()),
            TargetRefIr::Sym { .. } => None,
        })
        .collect();

    // 1. Enumerate initial candidate virtual addresses for each atom from `.symtab` symbols.
    let mut candidates: BTreeMap<AtomIdIr, BTreeSet<u64>> = BTreeMap::new();
    for c in &bundle.code {
        let cands = initial_atom_candidates_code(
            c,
            unit_map.get(c.id.unit.as_str()).copied(),
            bundle,
            &incoming_atom_refs,
            &parsed,
        );
        candidates.insert(c.id.clone(), cands);
    }
    for d in &bundle.data {
        let cands = initial_atom_candidates_data(
            d,
            unit_map.get(d.id.unit.as_str()).copied(),
            bundle,
            &incoming_atom_refs,
            &parsed,
        );
        candidates.insert(d.id.clone(), cands);
    }

    // 2. Fixed-point propagation along intra-bundle relocations from uniquely placed atoms:
    //    discovers anonymous `.rodata.str*` / `.rodata.cst*` / `.init_array*` atoms and narrows
    //    duplicate `STB_LOCAL` candidates.
    loop {
        let mut changed = false;
        let unique_addrs: BTreeMap<AtomIdIr, u64> = candidates
            .iter()
            .filter_map(|(id, set)| (set.len() == 1).then(|| (id.clone(), *set.iter().next().unwrap())))
            .collect();

        for c in &bundle.code {
            let Some(&src_base) = unique_addrs.get(&c.id) else {
                continue;
            };
            let Some((_, slice)) = find_rx_file_slice(&parsed, src_base, c.bytes.len()) else {
                continue;
            };
            for (dst_id, implied_base) in
                decode_code_implied_atom_targets(c, src_base, slice, bundle, &parsed)
            {
                if apply_implied_candidate(&dst_id, implied_base, bundle, &parsed, &mut candidates) {
                    changed = true;
                }
            }
        }

        for d in &bundle.data {
            if d.kind == DataKindIr::Bss {
                continue;
            }
            if candidates[&d.id].is_empty()
                && d.size > 0
                && !d.relocs.is_empty()
                && let Some(arr_sec) = init_or_fini_array_sec(&d.debug_name)
                && let Some(arr_cands) =
                    discover_init_fini_array_candidates(d, arr_sec, &unique_addrs, bundle, &parsed)
                && !arr_cands.is_empty()
            {
                candidates.insert(d.id.clone(), arr_cands);
                changed = true;
                continue;
            }
            let Some(&src_base) = unique_addrs.get(&d.id) else {
                continue;
            };
            let Some((_, slice)) = find_data_file_slice(&parsed, d.kind, src_base, d.size as usize) else {
                continue;
            };
            for (dst_id, implied_base) in decode_data_implied_atom_targets(d, src_base, slice, bundle) {
                if apply_implied_candidate(&dst_id, implied_base, bundle, &parsed, &mut candidates) {
                    changed = true;
                }
            }
        }

        if !changed {
            break;
        }
    }

    // 2b. Backward pruning: if a uniquely-addressed candidate atom has a direct `TargetRefIr::Atom`
    //     relocation to an atom whose candidate set is still empty after forward propagation (e.g.
    //     a discarded COMDAT copy whose companion section had different bytes/size from the kept
    //     winner), drop the unrealizable candidate and repeat to a fixed point.
    loop {
        let mut pruned = false;
        for c in &bundle.code {
            if candidates[&c.id].len() == 1
                && c.relocs.iter().any(|r| match &r.target {
                    TargetRefIr::Atom { id, .. } => {
                        candidates.get(id).is_some_and(BTreeSet::is_empty)
                    }
                    TargetRefIr::Sym { .. } => false,
                })
            {
                candidates.get_mut(&c.id).unwrap().clear();
                pruned = true;
            }
        }
        for d in &bundle.data {
            if candidates[&d.id].len() == 1
                && d.relocs.iter().any(|r| match &r.target {
                    TargetRefIr::Atom { id, .. } => {
                        candidates.get(id).is_some_and(BTreeSet::is_empty)
                    }
                    TargetRefIr::Sym { .. } => false,
                })
            {
                candidates.get_mut(&d.id).unwrap().clear();
                pruned = true;
            }
        }
        if !pruned {
            break;
        }
    }

    // 3. Finalize `atom_addr` in priority order (strong/referenced atoms first, then weak/local)
    //    so duplicate weak/COMDAT losers or GC-stripped local twins do not steal surviving addresses.
    let surviving_incoming_refs: BTreeSet<AtomIdIr> = bundle
        .code
        .iter()
        .filter(|c| !candidates[&c.id].is_empty())
        .flat_map(|c| c.relocs.iter())
        .chain(
            bundle
                .data
                .iter()
                .filter(|d| !candidates[&d.id].is_empty())
                .flat_map(|d| d.relocs.iter()),
        )
        .filter_map(|r| match &r.target {
            TargetRefIr::Atom { id, .. } => Some(id.clone()),
            TargetRefIr::Sym { .. } => None,
        })
        .collect();
    let (atom_addr, stripped_atoms) = finalize_atom_addresses(
        bundle,
        &unit_map,
        &candidates,
        &surviving_incoming_refs,
        required_exports,
    )?;

    // Check required exports were not stripped (allowing any surviving COMDAT/weak provider).
    for req in required_exports {
        let matching_exps: Vec<_> = bundle
            .exports
            .iter()
            .filter(|e| export_matches_req(&e.name, req))
            .collect();
        if matching_exps.is_empty() {
            bail!("required export `{req}` is not defined in the extracted atom bundle");
        }
        if !matching_exps.iter().any(|e| atom_addr.contains_key(&e.atom)) {
            let exp = matching_exps
                .iter()
                .find(|e| !e.weak)
                .copied()
                .unwrap_or(matching_exps[0]);
            bail!(
                "required export `{req}` (atom `{}` #{}) was not found in ELF",
                exp.atom.unit,
                exp.atom.idx
            );
        }
    }

    // 4. Resolve `sym_addr` and `undef_weak` for all referenced `TargetRefIr::Sym` targets and placed exports.
    let mut sym_addr: BTreeMap<String, u64> = BTreeMap::new();
    let mut undef_weak: BTreeSet<String> = BTreeSet::new();
    for exp in &bundle.exports {
        if !exp.weak
            && let Some(&base) = atom_addr.get(&exp.atom)
        {
            sym_addr.insert(exp.name.clone(), base.wrapping_add(exp.offset));
        }
    }
    for exp in &bundle.exports {
        if exp.weak
            && !sym_addr.contains_key(&exp.name)
            && let Some(&base) = atom_addr.get(&exp.atom)
        {
            if let Some(&elf_a) = parsed.global_sym_addr.get(&exp.name) {
                sym_addr.insert(exp.name.clone(), elf_a);
            } else if let Some(list) = parsed.syms_by_name.get(&exp.name)
                && list.len() == 1
                && !list[0].is_tls
            {
                sym_addr.insert(exp.name.clone(), list[0].addr);
            } else {
                sym_addr.insert(exp.name.clone(), base.wrapping_add(exp.offset));
            }
        }
    }

    let all_placed_relocs = bundle
        .code
        .iter()
        .filter(|c| atom_addr.contains_key(&c.id))
        .flat_map(|c| c.relocs.iter())
        .chain(
            bundle
                .data
                .iter()
                .filter(|d| atom_addr.contains_key(&d.id))
                .flat_map(|d| d.relocs.iter()),
        );
    for r in all_placed_relocs {
        match &r.target {
            TargetRefIr::Atom { id, .. } => {
                if !atom_addr.contains_key(id) {
                    bail!(
                        "placed atom relocation targets stripped atom `{}` #{}",
                        id.unit,
                        id.idx
                    );
                }
            }
            TargetRefIr::Sym { name, weak } => {
                if sym_addr.contains_key(name) || undef_weak.contains(name) {
                    continue;
                }
                if let Some(&addr) = parsed.global_sym_addr.get(name) {
                    sym_addr.insert(name.clone(), addr);
                } else if let Some(list) = parsed.syms_by_name.get(name)
                    && list.len() == 1
                {
                    sym_addr.insert(name.clone(), list[0].addr);
                } else if let Some(&(sec_vaddr, _)) = parsed.sec_ranges.get(name) {
                    sym_addr.insert(name.clone(), sec_vaddr);
                } else if name == ".eh_frame" {
                    // When a linker script `/DISCARD/`s `.eh_frame`, `ld.lld` resolves
                    // `STT_SECTION` references to `.eh_frame` (e.g. from CRT startup/teardown
                    // objects) to `0`; slice realization verifies the linked bytes below.
                    sym_addr.insert(name.clone(), 0);
                } else if *weak {
                    undef_weak.insert(name.clone());
                } else {
                    bail!("unresolved external symbol `{name}` in ELF `.symtab`");
                }
            }
        }
    }

    // 4b. Also populate `sym_addr` for globally unique non-TLS `.symtab` symbols anchored at
    // placed atom bases (e.g., non-colliding `STB_LOCAL` C/Rust helpers referenced by library
    // `*Placement` contracts via `pl.symAddr`).
    let placed_vaddrs: BTreeSet<u64> = atom_addr.values().copied().collect();
    for (name, list) in &parsed.syms_by_name {
        if !name.is_empty()
            && !name.starts_with('$')
            && !name.starts_with(".L")
            && !sym_addr.contains_key(name)
            && !undef_weak.contains(name)
            && list.len() == 1
            && !list[0].is_tls
            && placed_vaddrs.contains(&list[0].addr)
        {
            sym_addr.insert(name.clone(), list[0].addr);
        }
    }

    // 5. Extract veneers (`veneer_at`) and unrelaxed GOT slots (`got_slot`) for placed code atoms.
    let mut got_slot: BTreeMap<TargetRefIr, u64> = BTreeMap::new();
    let mut veneer_at: BTreeMap<(AtomIdIr, u64), u64> = BTreeMap::new();

    for c in &bundle.code {
        let Some(&base) = atom_addr.get(&c.id) else {
            continue;
        };
        let Some((_, slice)) = find_rx_file_slice(&parsed, base, c.bytes.len()) else {
            bail!(
                "code atom `{}` at 0x{base:x} is not backed by an RX PT_LOAD file slice",
                c.debug_name
            );
        };
        for r in &c.relocs {
            let off = r.offset as usize;
            let pc = base.wrapping_add(r.offset);
            let w_elf = word_of_bytes_le(slice, off);
            match r.kind {
                RelocKind::Call26 | RelocKind::Jump26 => {
                    if is_undef_weak_target(&r.target, &undef_weak) {
                        continue;
                    }
                    let target_addr = resolve_target(&r.target, r.addend, &atom_addr, &sym_addr);
                    let Some(dest) = decode_branch26_target(pc, w_elf) else {
                        bail!(
                            "code atom `{}` at +0x{:x} does not contain a `B`/`BL` instruction in ELF (0x{w_elf:08x})",
                            c.debug_name,
                            r.offset
                        );
                    };
                    if dest != target_addr {
                        verify_veneer_in_elf(&parsed, dest, target_addr, &c.debug_name, r.offset)?;
                        veneer_at.insert((c.id.clone(), r.offset), dest);
                    }
                }
                RelocKind::AdrGotPage => {
                    if w_elf == NOP {
                        continue;
                    }
                    if let Some((_, w_elf1)) =
                        check_got_relaxed_to_adrp_add(c, slice, off)
                        && (w_elf1 & 0xffc0_0000) == 0x9100_0000
                    {
                        continue;
                    }
                    let Some(page) = decode_adrp_page(pc, w_elf) else {
                        bail!(
                            "code atom `{}` GOT page reloc at +0x{:x} is neither ADRP nor NOP (0x{w_elf:08x})",
                            c.debug_name,
                            r.offset
                        );
                    };
                    let lo_reloc = c
                        .relocs
                        .iter()
                        .find(|r2| {
                            r2.kind == RelocKind::Ld64GotLo12Nc
                                && r2.target == r.target
                                && r2.offset >= r.offset
                        })
                        .or_else(|| {
                            c.relocs.iter().find(|r2| {
                                r2.kind == RelocKind::Ld64GotLo12Nc && r2.target == r.target
                            })
                        })
                        .ok_or_else(|| {
                            anyhow::anyhow!(
                                "code atom `{}` has `AdrGotPage` at +0x{:x} without matching `Ld64GotLo12Nc`",
                                c.debug_name,
                                r.offset
                            )
                        })?;
                    let w_lo = word_of_bytes_le(slice, lo_reloc.offset as usize);
                    if !is_ldr64_unsigned(w_lo) {
                        continue;
                    }
                    let g_addr = page.wrapping_add(decode_lo12_scaled(w_lo, 3));
                    let s_addr = target_base(&r.target, &atom_addr, &sym_addr);
                    verify_got_slot_in_elf(&parsed, g_addr, s_addr, &c.debug_name, r.offset)?;
                    got_slot.insert(r.target.clone(), g_addr);
                }
                RelocKind::TlsieAdrGottprelPage21 => {
                    if (w_elf & 0xffe0_0000) == 0xd2a0_0000 {
                        continue;
                    }
                    let Some(page) = decode_adrp_page(pc, w_elf) else {
                        bail!(
                            "code atom `{}` TLSIE page reloc at +0x{:x} is neither ADRP nor MOVZ (0x{w_elf:08x})",
                            c.debug_name,
                            r.offset
                        );
                    };
                    let lo_reloc = c
                        .relocs
                        .iter()
                        .find(|r2| {
                            r2.kind == RelocKind::TlsieLd64GottprelLo12Nc
                                && r2.target == r.target
                                && r2.offset >= r.offset
                        })
                        .or_else(|| {
                            c.relocs.iter().find(|r2| {
                                r2.kind == RelocKind::TlsieLd64GottprelLo12Nc
                                    && r2.target == r.target
                            })
                        })
                        .ok_or_else(|| {
                            anyhow::anyhow!(
                                "code atom `{}` has `TlsieAdrGottprelPage21` at +0x{:x} without matching `TlsieLd64GottprelLo12Nc`",
                                c.debug_name,
                                r.offset
                            )
                        })?;
                    let w_lo = word_of_bytes_le(slice, lo_reloc.offset as usize);
                    if !is_ldr64_unsigned(w_lo) {
                        continue;
                    }
                    let g_addr = page.wrapping_add(decode_lo12_scaled(w_lo, 3));
                    let s_addr = target_base(&r.target, &atom_addr, &sym_addr);
                    verify_got_slot_in_elf(&parsed, g_addr, s_addr, &c.debug_name, r.offset)?;
                    got_slot.insert(r.target.clone(), g_addr);
                }
                _ => {}
            }
        }
    }

    // 6. Verify exact Lean `checkPhdrSlice*` / `*AtomRealizesSlice` predicates on every placed atom!
    let mut placed_atoms = Vec::new();
    for c in &bundle.code {
        let Some(&vaddr) = atom_addr.get(&c.id) else {
            continue;
        };
        let Some((file_off, slice)) = find_rx_file_slice(&parsed, vaddr, c.bytes.len()) else {
            bail!(
                "code atom `{}` at 0x{vaddr:x} failed RX PT_LOAD file-slice lookup",
                c.debug_name
            );
        };
        if !code_atom_realizes_slice(
            c,
            vaddr,
            slice,
            &atom_addr,
            &sym_addr,
            &undef_weak,
            &got_slot,
            &veneer_at,
        ) {
            bail!(
                "code atom `{}` (`{}` #{}) at 0x{vaddr:x} failed `codeAtomRealizesSlice` verification",
                c.debug_name,
                c.id.unit,
                c.id.idx
            );
        }
        let no_veneers = !c.relocs.iter().any(|r| {
            matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26)
                && !is_undef_weak_target(&r.target, &undef_weak)
                && veneer_at.contains_key(&(c.id.clone(), r.offset))
        });
        let slice_kind = if no_veneers {
            ElfAtomSliceKind::CodePhdrSlice { file_off }
        } else {
            ElfAtomSliceKind::CodePhdrAndRealizes { file_off }
        };
        placed_atoms.push(ElfAtomWitness {
            id: c.id.clone(),
            ident: c.ident.clone(),
            is_code: true,
            data_kind: None,
            vaddr,
            size: c.bytes.len() as u64,
            slice_kind,
            slice_bytes: slice.to_vec(),
            in_static_entries: true,
        });
    }

    let mut data_kinds: BTreeMap<AtomIdIr, DataKindIr> = BTreeMap::new();
    for d in &bundle.data {
        data_kinds.insert(d.id.clone(), d.kind);
        let Some(&vaddr) = atom_addr.get(&d.id) else {
            continue;
        };
        if d.kind == DataKindIr::Bss && phdr_maps_bss_range(&parsed, vaddr, d.size) {
            let align = d.align.max(1);
            if vaddr % align != 0 || (vaddr as u128) + (d.size as u128) > (1u128 << 48) {
                bail!(
                    "`.bss` atom `{}` at 0x{vaddr:x} violates alignment/48-bit range",
                    d.debug_name
                );
            }
            placed_atoms.push(ElfAtomWitness {
                id: d.id.clone(),
                ident: d.ident.clone(),
                is_code: false,
                data_kind: Some(d.kind),
                vaddr,
                size: d.size,
                slice_kind: ElfAtomSliceKind::BssPhdrRange,
                slice_bytes: Vec::new(),
                in_static_entries: true,
            });
            continue;
        }
        let Some((file_off, seg_flags, slice)) =
            find_data_file_slice_with_flags(&parsed, d.kind, vaddr, d.size as usize)
        else {
            bail!(
                "data atom `{}` ({:?}) at 0x{vaddr:x} (size 0x{:x}) failed PT_LOAD slice lookup",
                d.debug_name,
                d.kind,
                d.size
            );
        };
        if !data_atom_realizes_slice(d, vaddr, slice, &atom_addr, &sym_addr) {
            bail!(
                "data atom `{}` (`{}` #{}) at 0x{vaddr:x} failed `dataAtomRealizesSlice` verification",
                d.debug_name,
                d.id.unit,
                d.id.idx
            );
        }
        let slice_kind = if d.kind.is_read_only() && (seg_flags & elf::PF_W) == 0 {
            ElfAtomSliceKind::RoDataPhdrSlice { file_off }
        } else {
            ElfAtomSliceKind::RwDataPhdrAndRealizes { file_off }
        };
        placed_atoms.push(ElfAtomWitness {
            id: d.id.clone(),
            ident: d.ident.clone(),
            is_code: false,
            data_kind: Some(d.kind),
            vaddr,
            size: d.size,
            slice_kind,
            slice_bytes: slice.to_vec(),
            in_static_entries: true,
        });
    }
    mark_disjoint_rodata_static_entries(&mut placed_atoms);

    let mut got_slots = Vec::new();
    for (target, &g_addr) in &got_slot {
        let Some((file_off, seg_flags, slice)) =
            find_data_file_slice_with_flags(&parsed, DataKindIr::DataRelRo, g_addr, 8)
        else {
            bail!("GOT slot at 0x{g_addr:x} failed PT_LOAD file-slice lookup");
        };
        got_slots.push(ElfGotWitness {
            target: target.clone(),
            vaddr: g_addr,
            file_off,
            seg_flags,
            slice_bytes: slice.to_vec(),
        });
    }

    let phdr_len = (56 * parsed.e_phnum) as u64;
    let phdr_mapped_ro = parsed.e_phnum > 0
        && parsed.phdr_vaddr != 0
        && parsed
            .phdr_vaddr
            .checked_add(phdr_len)
            .is_some_and(|phdr_end| {
                phdr_end <= 0x0000_7000_0000_0000
                    && parsed.segs.iter().any(|seg| {
                        (seg.p_flags & 4) == 4
                            && (seg.p_flags & 2) == 0
                            && seg.p_memsz > 0
                            && seg.p_vaddr <= parsed.phdr_vaddr
                            && (parsed.phdr_vaddr - seg.p_vaddr).saturating_add(phdr_len)
                                <= seg.p_filesz
                            && seg.p_filesz <= seg.p_memsz
                            && 64 == seg.p_offset.saturating_add(parsed.phdr_vaddr - seg.p_vaddr)
                    })
                    && placed_atoms
                        .iter()
                        .filter(|aw| aw.size > 0 && aw.in_static_entries)
                        .all(|aw| {
                            phdr_end <= aw.vaddr
                                || aw.vaddr.saturating_add(aw.size) <= parsed.phdr_vaddr
                        })
                    && got_slots.iter().all(|gw| {
                        phdr_end <= gw.vaddr || gw.vaddr.saturating_add(8) <= parsed.phdr_vaddr
                    })
            });

    let pt_tls_init = extract_pt_tls_init_witness(
        &parsed,
        phdr_mapped_ro,
        phdr_len,
        &placed_atoms,
        &got_slots,
    );
    let unwind_slices = if carve_unwind_tables {
        extract_unwind_slice_witnesses(&parsed, &placed_atoms, &got_slots, pt_tls_init.as_ref())?
    } else {
        Vec::new()
    };
    verify_disjoint_static_intervals(
        phdr_mapped_ro,
        parsed.phdr_vaddr,
        phdr_len,
        &placed_atoms,
        &got_slots,
        pt_tls_init.as_ref(),
        &unwind_slices,
    )?;

    Ok(ElfPlacementWitness {
        e_entry: parsed.e_entry,
        phdr_vaddr: parsed.phdr_vaddr,
        phdr_mapped_ro,
        pt_tls_init,
        unwind_slices,
        elf_file_size: elf_bytes.len(),
        e_phnum: parsed.e_phnum,
        hdr_len: parsed.hdr_len,
        hdr_bytes: parsed.bytes[..parsed.hdr_len].to_vec(),
        data_kinds,
        atom_addr,
        sym_addr,
        undef_weak,
        got_slot,
        got_slots,
        veneer_at,
        placed_atoms,
        stripped_atoms,
    })
}

/// Paired lightweight `BasePlacement` (`<p>Pl` + pure scalar metadata, zero byte slices) and
/// `Placement` (importing `base_import`, holding `PT_LOAD` byte slices, `FastElf` WHNF-guarded
/// slice theorems, and `<p>StaticConfig`) Lean 4 module sources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitElfPlacementEmission {
    pub base_module: String,
    pub placement_module: String,
}

fn qualify_atom_ident(opts: &ElfPlacementOptions, id: &AtomIdIr, base: &str) -> String {
    match opts
        .atom_qualifiers
        .get(id)
        .map(String::as_str)
        .filter(|s| !s.is_empty())
    {
        Some(q) if Some(q) != opts.namespace.as_deref() => format!("{q}.{base}"),
        _ => base.to_string(),
    }
}

fn build_id_expr_map(opts: &ElfPlacementOptions, bundle: &AtomBundle) -> BTreeMap<AtomIdIr, String> {
    let mut id_expr_map: BTreeMap<AtomIdIr, String> = BTreeMap::new();
    for c in &bundle.code {
        id_expr_map.insert(
            c.id.clone(),
            qualify_atom_ident(opts, &c.id, &format!("{}AtomId", c.ident)),
        );
    }
    for d in &bundle.data {
        id_expr_map.insert(
            d.id.clone(),
            qualify_atom_ident(opts, &d.id, &format!("{}AtomId", d.ident)),
        );
    }
    id_expr_map
}

/// Emit a lightweight Lean 4 `BasePlacement` module defining pure scalar ELF64 metadata
/// (`<p>EntryVaddr`, `<p>PhdrVaddr`, `<p>EPhnum`, `<p>ElfFileSize`) and
/// `<p>Pl : AtomSep.ObjLink.LinkPlacement`, with zero `include_bytes%` or heavy byte slices.
pub fn emit_base_placement_module(
    opts: &ElfPlacementOptions,
    bundle: &AtomBundle,
    witness: &ElfPlacementWitness,
) -> String {
    let id_expr_map = build_id_expr_map(opts, bundle);
    let p = &opts.prefix;
    let mut imports: Vec<&str> = vec!["ProofLib.Core.ObjUnit", "ProofLib.Object.StaticTypes"];
    for imp in &opts.atoms_imports {
        imports.push(imp.as_str());
    }
    let mut out = String::new();
    render_module_preamble(
        &mut out,
        &opts.license_header,
        &opts.title,
        &opts.provenance,
        &imports,
        false,
        opts.namespace.as_deref(),
    );
    let _ = writeln!(
        out,
        "@[expose] def {p}EntryVaddr : BitVec 64 := 0x{:x}#64\n\n\
         @[expose] def {p}PhdrVaddr : BitVec 64 := 0x{:x}#64\n\n\
         @[expose] def {p}EPhnum : Nat := {}\n\n\
         @[expose] def {p}ElfFileSize : Nat := {}\n",
        witness.e_entry, witness.phdr_vaddr, witness.e_phnum, witness.elf_file_size
    );
    render_link_placement_def(&mut out, p, witness, &id_expr_map);
    if let Some(ns) = opts.namespace.as_deref().filter(|s| !s.is_empty()) {
        let _ = writeln!(out, "end {ns}");
    }
    out.push_str("end\n");
    out
}

/// Emit a single-file Lean 4 placement module defining `<p>HdrBytes`, `<p><Atom>Slice`,
/// `<p>Pl : AtomSep.ObjLink.LinkPlacement`, WHNF-guarded `FastElf` `PT_LOAD` slice realization
/// theorems, and `<p>StaticConfig`.
pub fn emit_elf_placement_module(
    opts: &ElfPlacementOptions,
    bundle: &AtomBundle,
    witness: &ElfPlacementWitness,
) -> String {
    emit_elf_placement_module_impl(opts, None, bundle, witness)
}

/// Emit a Lean 4 placement module importing `base_import` (for `<p>Pl` and pure scalar metadata)
/// and defining `<p>HdrBytes`, `<p><Atom>Slice`, WHNF-guarded `FastElf` `PT_LOAD` slice
/// realization theorems, `<p>StaticEntries`, and `<p>StaticConfig`.
pub fn emit_elf_placement_module_with_base(
    opts: &ElfPlacementOptions,
    base_import: &str,
    bundle: &AtomBundle,
    witness: &ElfPlacementWitness,
) -> String {
    emit_elf_placement_module_impl(opts, Some(base_import), bundle, witness)
}

/// Emit paired `BasePlacement` (`base_module`) and `Placement` (`placement_module`, importing
/// `base_import`) Lean 4 modules.
pub fn emit_split_elf_placement_modules(
    opts: &ElfPlacementOptions,
    base_import: &str,
    bundle: &AtomBundle,
    witness: &ElfPlacementWitness,
) -> SplitElfPlacementEmission {
    let mut base_opts = opts.clone();
    base_opts.title = format!("{} (Base Placement)", opts.title);
    SplitElfPlacementEmission {
        base_module: emit_base_placement_module(&base_opts, bundle, witness),
        placement_module: emit_elf_placement_module_with_base(opts, base_import, bundle, witness),
    }
}

fn emit_elf_placement_module_impl(
    opts: &ElfPlacementOptions,
    base_import: Option<&str>,
    bundle: &AtomBundle,
    witness: &ElfPlacementWitness,
) -> String {
    let id_expr_map = build_id_expr_map(opts, bundle);

    let p = &opts.prefix;
    let use_inc = opts.elf_rel_path.is_some();
    let mut imports: Vec<&str> = vec![
        "ProofLib.Core.ObjUnit",
        "ProofLib.Object.StaticTypes",
        "ProofLib.Process.FastElf",
    ];
    if let Some(base_imp) = base_import.filter(|s| !s.is_empty()) {
        imports.push(base_imp);
    }
    for imp in &opts.atoms_imports {
        imports.push(imp.as_str());
    }

    let mut out = String::new();
    render_module_preamble(
        &mut out,
        &opts.license_header,
        &opts.title,
        &opts.provenance,
        &imports,
        use_inc,
        opts.namespace.as_deref(),
    );

    // 1. ELF64 header prefix (`0 .. 64 + 56 * e_phnum`) and optional mapped `AT_PHDR` table
    let hdr_expr = match &opts.elf_rel_path {
        Some(rel) => format!("include_bytes% {} 0 {}", lean_string_lit(rel), witness.hdr_len),
        None => render_inline_bytes(&witness.hdr_bytes),
    };
    let _ = writeln!(out, "@[expose] def {p}HdrBytes : List (BitVec 8) :=\n  {hdr_expr}\n");

    if witness.phdr_mapped_ro {
        let phdr_len = 56 * witness.e_phnum;
        let phdr_expr = match &opts.elf_rel_path {
            Some(rel) => format!("include_bytes% {} 64 {phdr_len}", lean_string_lit(rel)),
            None => format!("({p}HdrBytes.drop 64).take {phdr_len}"),
        };
        let _ = writeln!(
            out,
            "@[expose] def {p}PhdrBytes : List (BitVec 8) :=\n  {phdr_expr}\n"
        );
    }

    // 2. Per-atom & GOT ELF file slices
    let mut atom_stems: BTreeMap<AtomIdIr, String> = BTreeMap::new();
    let mut used_stems: BTreeSet<String> = BTreeSet::new();
    let mut used_camel_stems: BTreeSet<String> = BTreeSet::new();
    for aw in &witness.placed_atoms {
        let mut stem = aw.ident.clone();
        if used_stems.contains(&stem) || used_camel_stems.contains(&upper_camel(&stem)) {
            stem = format!(
                "{}_{}",
                crate::untrusted_atoms::extract::sanitize_ident_stem(&aw.id.unit),
                aw.ident
            );
            let mut k = 2usize;
            while used_stems.contains(&stem) || used_camel_stems.contains(&upper_camel(&stem)) {
                stem = format!("{}_{k}", aw.ident);
                k += 1;
            }
        }
        used_stems.insert(stem.clone());
        used_camel_stems.insert(upper_camel(&stem));
        atom_stems.insert(aw.id.clone(), stem.clone());

        let file_off_opt = match aw.slice_kind {
            ElfAtomSliceKind::CodePhdrSlice { file_off }
            | ElfAtomSliceKind::CodePhdrAndRealizes { file_off }
            | ElfAtomSliceKind::RoDataPhdrSlice { file_off }
            | ElfAtomSliceKind::RwDataPhdrAndRealizes { file_off } => Some(file_off),
            ElfAtomSliceKind::BssPhdrRange => None,
        };
        if let Some(file_off) = file_off_opt {
            let slice_name = slice_def_name(p, &stem);
            let slice_expr = match &opts.elf_rel_path {
                Some(rel) => format!(
                    "include_bytes% {} 0x{file_off:x} {}",
                    lean_string_lit(rel),
                    aw.slice_bytes.len()
                ),
                None => render_inline_bytes(&aw.slice_bytes),
            };
            if opts.elf_rel_path.is_some()
                && let Some(hb) = include_bytes_heartbeats(aw.slice_bytes.len())
            {
                let _ = writeln!(out, "set_option maxHeartbeats {hb} in");
            }
            let _ = writeln!(
                out,
                "@[expose] noncomputable def {slice_name} : List (BitVec 8) :=\n  {slice_expr}\n"
            );
        }
    }
    for (gi, gw) in witness.got_slots.iter().enumerate() {
        let slice_expr = match &opts.elf_rel_path {
            Some(rel) => format!(
                "include_bytes% {} 0x{:x} 8",
                lean_string_lit(rel),
                gw.file_off
            ),
            None => render_inline_bytes(&gw.slice_bytes),
        };
        let _ = writeln!(
            out,
            "@[expose] noncomputable def {p}GotSlot{gi}Slice : List (BitVec 8) :=\n  {slice_expr}\n"
        );
    }
    if let Some(tls) = &witness.pt_tls_init {
        let slice_expr = match &opts.elf_rel_path {
            Some(rel) => format!(
                "include_bytes% {} 0x{:x} {}",
                lean_string_lit(rel),
                tls.file_off,
                tls.size
            ),
            None => render_inline_bytes(&tls.slice_bytes),
        };
        if opts.elf_rel_path.is_some()
            && let Some(hb) = include_bytes_heartbeats(tls.size as usize)
        {
            let _ = writeln!(out, "set_option maxHeartbeats {hb} in");
        }
        let _ = writeln!(
            out,
            "@[expose] def {p}PtTlsInitBytes : List (BitVec 8) :=\n  {slice_expr}\n"
        );
    }
    for uw in &witness.unwind_slices {
        let slice_expr = match &opts.elf_rel_path {
            Some(rel) => format!(
                "include_bytes% {} 0x{:x} {}",
                lean_string_lit(rel),
                uw.file_off,
                uw.size
            ),
            None => render_inline_bytes(&uw.slice_bytes),
        };
        let _ = writeln!(
            out,
            "@[expose] def {p}{}Vaddr : BitVec 64 := 0x{:x}#64\n",
            uw.lean_stem, uw.vaddr
        );
        if opts.elf_rel_path.is_some()
            && let Some(hb) = include_bytes_heartbeats(uw.size as usize)
        {
            let _ = writeln!(out, "set_option maxHeartbeats {hb} in");
        }
        let _ = writeln!(
            out,
            "@[expose] def {p}{}Bytes : List (BitVec 8) :=\n  {slice_expr}\n",
            uw.lean_stem
        );
    }

    // 3. `LinkPlacement` witness (omitted when imported from `base_import`)
    if base_import.filter(|s| !s.is_empty()).is_none() {
        render_link_placement_def(&mut out, p, witness, &id_expr_map);
    }

    // 4. Per-atom & GOT WHNF-guarded `FastElf` slice theorems
    if witness.phdr_mapped_ro
        || witness.pt_tls_init.is_some()
        || !witness.unwind_slices.is_empty()
        || !witness.placed_atoms.is_empty()
        || !witness.got_slots.is_empty()
    {
        out.push_str("section\nset_option Elab.async true\nset_option maxRecDepth 65536\nset_option maxHeartbeats 1000000\n\n");
        let pt_loads_opt = extract_valid_elf64_pt_loads(&witness.hdr_bytes, witness.e_phnum);
        if let Some(pt_loads) = &pt_loads_opt {
            let _ = writeln!(
                out,
                "@[expose] def {p}PtLoads : List AtomSep.ObjLink.ParsedPtLoad := ["
            );
            for (idx, &(p_flags, p_offset, p_vaddr, p_filesz, p_memsz)) in
                pt_loads.iter().enumerate()
            {
                let sep = if idx + 1 < pt_loads.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{ pFlags := {p_flags}, pOffset := 0x{p_offset:x}, pVaddr := 0x{p_vaddr:x}, pFilesz := 0x{p_filesz:x}, pMemsz := 0x{p_memsz:x} }}{sep}"
                );
            }
            out.push_str("]\n\n");
            let _ = writeln!(
                out,
                "theorem {p}_phdr_valid :\n    AtomSep.ObjLink.ParsedPhdrValid {p}HdrBytes {} {p}PtLoads := by\n  exact AtomSep.ObjLink.fastParsedPhdrValid_sound (by exact_refl_true)\n",
                witness.e_phnum
            );
        }
        let (phdr_maps_proof, code_slice_proof, ro_slice_proof, bss_proof) =
            if pt_loads_opt.is_some() {
                (
                    format!("AtomSep.ObjLink.fastPhdrMapsWithLoads_sound {p}_phdr_valid (by exact_refl_true)"),
                    format!("AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound {p}_phdr_valid (by exact_refl_true)"),
                    format!("AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound {p}_phdr_valid (by exact_refl_true)"),
                    format!("AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound {p}_phdr_valid (by exact_refl_true)"),
                )
            } else {
                (
                    "AtomSep.ObjLink.fastPhdrMapsFileSlice_sound (by exact_refl_true)".to_string(),
                    "AtomSep.ObjLink.fastCheckPhdrSliceCodeAtom_sound (by exact_refl_true)".to_string(),
                    "AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound (by exact_refl_true)".to_string(),
                    "AtomSep.ObjLink.fastCheckPhdrBssDataAtom_sound (by exact_refl_true)".to_string(),
                )
            };
        if witness.phdr_mapped_ro {
            let phdr_len = 56 * witness.e_phnum;
            let _ = writeln!(
                out,
                "theorem {p}_phdr_maps_ro :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 64 0x{:x}#64 {phdr_len} 4 2 = true := by\n  exact {phdr_maps_proof}\n",
                witness.e_phnum, witness.phdr_vaddr
            );
        }
        if let Some(tls) = &witness.pt_tls_init {
            let (want_flags, forbid_flags) = if tls.is_rw { (6u32, 1u32) } else { (4u32, 2u32) };
            let _ = writeln!(
                out,
                "theorem {p}_pt_tls_init_phdr_ok :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 0x{:x} 0x{:x}#64 {} {want_flags} {forbid_flags} = true := by\n  exact {phdr_maps_proof}\n",
                witness.e_phnum, tls.file_off, tls.vaddr, tls.size
            );
        }
        for uw in &witness.unwind_slices {
            let (want_flags, forbid_flags) = if uw.is_rw { (6u32, 1u32) } else { (4u32, 2u32) };
            let _ = writeln!(
                out,
                "theorem {p}_{}_phdr_ok :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 0x{:x} 0x{:x}#64 {} {want_flags} {forbid_flags} = true := by\n  exact {phdr_maps_proof}\n",
                uw.thm_stem, witness.e_phnum, uw.file_off, uw.vaddr, uw.size
            );
        }
        let reloc_free_full_data: BTreeSet<&AtomIdIr> = bundle
            .data
            .iter()
            .filter(|d| d.relocs.is_empty() && d.bytes.len() as u64 == d.size)
            .map(|d| &d.id)
            .collect();
        for aw in &witness.placed_atoms {
            let stem = &atom_stems[&aw.id];
            let atom_def = qualify_atom_ident(opts, &aw.id, &format!("{}Atom", aw.ident));
            let slice_name = slice_def_name(p, stem);
            let uses_fast_match_bytes = reloc_free_full_data.contains(&aw.id);
            match aw.slice_kind {
                ElfAtomSliceKind::CodePhdrSlice { file_off } => {
                    render_large_slice_thm_opts(&mut out, aw.size, false, true);
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_slice_ok :\n    AtomSep.ObjLink.checkPhdrSliceCodeAtom {p}HdrBytes 0x{file_off:x} {atom_def} {p}Pl {slice_name} = true := by\n  exact {code_slice_proof}\n"
                    );
                }
                ElfAtomSliceKind::CodePhdrAndRealizes { file_off } => {
                    render_large_slice_thm_opts(&mut out, aw.size, false, true);
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_phdr_ok :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 0x{file_off:x} ({p}Pl.atomAddr {atom_def}.id) {atom_def}.bytes.length 5 2 = true := by\n  exact {phdr_maps_proof}\n",
                        witness.e_phnum
                    );
                    render_large_slice_thm_opts(&mut out, aw.size, false, true);
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_realizes_ok :\n    AtomSep.ObjLink.codeAtomRealizesSlice {atom_def} {p}Pl {slice_name} = true := by\n  exact AtomSep.ObjLink.fastCodeAtomRealizesSlice_sound (by exact_refl_true)\n"
                    );
                }
                ElfAtomSliceKind::RoDataPhdrSlice { file_off } => {
                    render_large_slice_thm_opts(&mut out, aw.size, uses_fast_match_bytes, false);
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_slice_ok :\n    AtomSep.ObjLink.checkPhdrSliceRODataAtom {p}HdrBytes 0x{file_off:x} {atom_def} {p}Pl {slice_name} = true := by\n  exact {ro_slice_proof}\n"
                    );
                }
                ElfAtomSliceKind::RwDataPhdrAndRealizes { file_off } => {
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_phdr_ok :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 0x{file_off:x} ({p}Pl.atomAddr {atom_def}.id) {atom_def}.size 6 1 = true := by\n  exact {phdr_maps_proof}\n",
                        witness.e_phnum
                    );
                    render_large_slice_thm_opts(&mut out, aw.size, uses_fast_match_bytes, false);
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_realizes_ok :\n    AtomSep.ObjLink.dataAtomRealizesSlice {atom_def} {p}Pl {slice_name} = true := by\n  exact AtomSep.ObjLink.fastDataAtomRealizesSlice_sound (by exact_refl_true)\n"
                    );
                }
                ElfAtomSliceKind::BssPhdrRange => {
                    let _ = writeln!(
                        out,
                        "theorem {p}_{stem}_bss_ok :\n    AtomSep.ObjLink.checkPhdrBssDataAtom {p}HdrBytes {atom_def} {p}Pl = true := by\n  exact {bss_proof}\n"
                    );
                }
            }
        }
        for (gi, gw) in witness.got_slots.iter().enumerate() {
            let (want_flags, forbid_flags) = if (gw.seg_flags & elf::PF_W) != 0 {
                (6u32, 1u32)
            } else {
                (4u32, 2u32)
            };
            let tgt = render_target_ref(&gw.target, &id_expr_map);
            let _ = writeln!(
                out,
                "theorem {p}_got_slot_{gi}_phdr_ok :\n    AtomSep.ObjLink.phdrMapsFileSlice {p}HdrBytes {} 0x{:x} ({p}Pl.gotSlot ({tgt})) 8 {want_flags} {forbid_flags} = true := by\n  exact {phdr_maps_proof}\n",
                witness.e_phnum, gw.file_off
            );
            let _ = writeln!(
                out,
                "theorem {p}_got_slot_{gi}_bytes_ok :\n    {p}GotSlot{gi}Slice = Arm64.Obj.bytesLE 8 ({p}Pl.targetBase ({tgt})) :=\n  Eq.refl {p}GotSlot{gi}Slice\n"
            );
        }
        out.push_str("end\n\n");
    }

    // 5. Declarative `StaticEntries` and `StaticConfig`
    struct RenderedStaticEntry {
        vaddr: u64,
        size: u64,
        kind_expr: String,
    }
    let mut static_entries: Vec<RenderedStaticEntry> = Vec::new();
    if witness.phdr_mapped_ro {
        static_entries.push(RenderedStaticEntry {
            vaddr: witness.phdr_vaddr,
            size: (56 * witness.e_phnum) as u64,
            kind_expr: format!(".rawRoSlice 64 ``{p}PhdrBytes ``{p}_phdr_maps_ro"),
        });
    }
    if let Some(tls) = &witness.pt_tls_init {
        let ctor = if tls.is_rw { "rawRelroSlice" } else { "rawRoSlice" };
        static_entries.push(RenderedStaticEntry {
            vaddr: tls.vaddr,
            size: tls.size,
            kind_expr: format!(
                ".{ctor} 0x{:x} ``{p}PtTlsInitBytes ``{p}_pt_tls_init_phdr_ok",
                tls.file_off
            ),
        });
    }
    for uw in &witness.unwind_slices {
        let ctor = if uw.is_rw { "rawRelroSlice" } else { "rawRoSlice" };
        static_entries.push(RenderedStaticEntry {
            vaddr: uw.vaddr,
            size: uw.size,
            kind_expr: format!(
                ".{ctor} 0x{:x} ``{p}{}Bytes ``{p}_{}_phdr_ok",
                uw.file_off, uw.lean_stem, uw.thm_stem
            ),
        });
    }
    for aw in &witness.placed_atoms {
        if aw.size == 0 || !aw.in_static_entries {
            continue;
        }
        let stem = &atom_stems[&aw.id];
        let atom_def = qualify_atom_ident(opts, &aw.id, &format!("{}Atom", aw.ident));
        let slice_name = slice_def_name(p, stem);
        let kind_expr = match aw.slice_kind {
            ElfAtomSliceKind::CodePhdrSlice { file_off } => {
                format!(".codeSlice 0x{file_off:x} ``{atom_def} ``{slice_name} ``{p}_{stem}_slice_ok")
            }
            ElfAtomSliceKind::CodePhdrAndRealizes { file_off } => format!(
                ".codePhdrAndRealizes 0x{file_off:x} ``{atom_def} ``{slice_name} ``{p}_{stem}_phdr_ok ``{p}_{stem}_realizes_ok"
            ),
            ElfAtomSliceKind::RoDataPhdrSlice { file_off } => format!(
                ".roDataSlice 0x{file_off:x} ``{atom_def} ``{slice_name} ``{p}_{stem}_slice_ok"
            ),
            ElfAtomSliceKind::RwDataPhdrAndRealizes { file_off } => {
                let dk = aw
                    .data_kind
                    .or_else(|| witness.data_kinds.get(&aw.id).copied())
                    .unwrap_or(DataKindIr::WritableData);
                let ctor = match dk {
                    DataKindIr::Rodata | DataKindIr::DataRelRo => "relroDataAtom",
                    DataKindIr::Bss => "bssInFileSlice",
                    DataKindIr::WritableData => "rwDataAtom",
                };
                format!(
                    ".{ctor} 0x{file_off:x} ``{atom_def} ``{slice_name} ``{p}_{stem}_phdr_ok ``{p}_{stem}_realizes_ok"
                )
            }
            ElfAtomSliceKind::BssPhdrRange => {
                format!(".bssDataAtom ``{atom_def} ``{p}_{stem}_bss_ok")
            }
        };
        static_entries.push(RenderedStaticEntry {
            vaddr: aw.vaddr,
            size: aw.size,
            kind_expr,
        });
    }
    for (gi, gw) in witness.got_slots.iter().enumerate() {
        let is_rw = (gw.seg_flags & elf::PF_W) != 0;
        let tgt = render_target_ref(&gw.target, &id_expr_map);
        static_entries.push(RenderedStaticEntry {
            vaddr: gw.vaddr,
            size: 8,
            kind_expr: format!(
                ".gotSlot 0x{:x} {is_rw} ({tgt}) ``{p}GotSlot{gi}Slice ``{p}_got_slot_{gi}_phdr_ok ``{p}_got_slot_{gi}_bytes_ok",
                gw.file_off
            ),
        });
    }
    static_entries.sort_by_key(|e| (e.vaddr, e.size));

    if static_entries.is_empty() {
        let _ = writeln!(
            out,
            "@[expose] def {p}StaticEntries : Array AtomSep.ObjLink.StaticAtomEntry := #[]\n"
        );
    } else {
        let _ = writeln!(
            out,
            "@[expose] def {p}StaticEntries : Array AtomSep.ObjLink.StaticAtomEntry := #["
        );
        for (i, e) in static_entries.iter().enumerate() {
            let comma = if i + 1 < static_entries.len() { "," } else { "" };
            let _ = writeln!(
                out,
                "  {{ vaddr := 0x{:x}#64, size := {}, kind := {} }}{comma}",
                e.vaddr, e.size, e.kind_expr
            );
        }
        out.push_str("]\n\n");
    }

    let phdr_const_expr = if witness.phdr_mapped_ro {
        format!("some ``{p}PhdrBytes")
    } else {
        "none".to_string()
    };
    let elf_rel_expr = match &opts.elf_rel_path {
        Some(rel) => format!("some {}", lean_string_lit(rel)),
        None => "none".to_string(),
    };
    let _ = writeln!(
        out,
        "@[expose] def {p}StaticConfig : AtomSep.ObjLink.StaticElfConfig where\n  \
         placementConst := ``{p}Pl\n  \
         hdrBytesConst := ``{p}HdrBytes\n  \
         phdrBytesConst? := {phdr_const_expr}\n  \
         phdrVaddr := 0x{:x}#64\n  \
         entryVaddr := 0x{:x}#64\n  \
         ePhnum := {}\n  \
         elfFileSize := {}\n  \
         elfRelPath := {elf_rel_expr}\n  \
         entries := {p}StaticEntries\n",
        witness.phdr_vaddr,
        witness.e_entry,
        witness.e_phnum,
        witness.elf_file_size
    );

    if let Some(ns) = opts.namespace.as_deref().filter(|s| !s.is_empty()) {
        let _ = writeln!(out, "end {ns}");
    }
    out.push_str("end\n");
    out
}

fn slice_def_name(prefix: &str, ident: &str) -> String {
    format!("{prefix}{}Slice", upper_camel(ident))
}

/// Emit per-theorem `set_option` guards only when an oversized atom could exceed the section's
/// default `maxRecDepth 65536` / `maxHeartbeats 1000000` budget:
/// - Relocation-free full data atoms use `FastElf.fastLenBytes` (strided up to 16 MiB) and
///   `FastElf.fastMatchBytes` (`O(log N)` up to 64 MiB), so they only raise `maxHeartbeats` above
///   256 KiB and `maxRecDepth` beyond 16 MiB.
/// - Relocated / zero-padded data atoms (`fastDataBytesLoop`) and very large code atoms
///   (`List.length` in `_phdr_ok` and `fastCodeWordsSorted`) scale `maxRecDepth` proportionally
///   when they exceed safe thresholds.
fn render_large_slice_thm_opts(
    out: &mut String,
    atom_size: u64,
    uses_fast_match_bytes: bool,
    is_code: bool,
) {
    let rec_depth: Option<u64> = if uses_fast_match_bytes {
        (atom_size > 16 * 1024 * 1024)
            .then(|| atom_size.saturating_sub(16 * 1024 * 1024) * 4 + 65_536)
    } else if is_code {
        (atom_size > 65_536).then(|| atom_size * 2 + 65_536)
    } else {
        (atom_size > 16_384).then(|| atom_size * 4 + 65_536)
    };
    if let Some(d) = rec_depth.filter(|&d| d > 65_536) {
        let _ = writeln!(out, "set_option maxRecDepth {d} in");
    }
    if atom_size > 262_144 {
        let hb = (atom_size * 4).max(1_000_000);
        let _ = writeln!(out, "set_option maxHeartbeats {hb} in");
    }
}

fn extract_valid_elf64_pt_loads(
    hdr_bytes: &[u8],
    e_phnum: usize,
) -> Option<Vec<(u32, u64, u64, u64, u64)>> {
    if e_phnum == 0 {
        return None;
    }
    let need = 64usize.checked_add(56usize.checked_mul(e_phnum)?)?;
    if hdr_bytes.len() < need {
        return None;
    }
    if &hdr_bytes[0..6] != &[0x7f, 0x45, 0x4c, 0x46, 2, 1] {
        return None;
    }
    if u16::from_le_bytes([hdr_bytes[16], hdr_bytes[17]]) != 2
        || u16::from_le_bytes([hdr_bytes[18], hdr_bytes[19]]) != 183
        || u64::from_le_bytes(hdr_bytes[32..40].try_into().ok()?) != 64
        || u16::from_le_bytes([hdr_bytes[54], hdr_bytes[55]]) != 56
        || usize::from(u16::from_le_bytes([hdr_bytes[56], hdr_bytes[57]])) != e_phnum
    {
        return None;
    }
    let mut loads = Vec::new();
    for i in 0..e_phnum {
        let ph = &hdr_bytes[64 + 56 * i..64 + 56 * (i + 1)];
        let p_type = u32::from_le_bytes(ph[0..4].try_into().ok()?);
        if p_type == 1 {
            let p_flags = u32::from_le_bytes(ph[4..8].try_into().ok()?);
            let p_offset = u64::from_le_bytes(ph[8..16].try_into().ok()?);
            let p_vaddr = u64::from_le_bytes(ph[16..24].try_into().ok()?);
            let p_filesz = u64::from_le_bytes(ph[32..40].try_into().ok()?);
            let p_memsz = u64::from_le_bytes(ph[40..48].try_into().ok()?);
            loads.push((p_flags, p_offset, p_vaddr, p_filesz, p_memsz));
        }
    }
    Some(loads)
}

fn render_link_placement_def(
    out: &mut String,
    p: &str,
    witness: &ElfPlacementWitness,
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    let needs_helpers = !witness.atom_addr.is_empty()
        || !witness.sym_addr.is_empty()
        || !witness.undef_weak.is_empty()
        || !witness.got_slot.is_empty()
        || !witness.veneer_at.is_empty();
    if needs_helpers {
        out.push_str("section\nset_option maxRecDepth 65536\nset_option maxHeartbeats 4000000\n\n");
        let _ = writeln!(
            out,
            "@[expose] def _{p}_pl_d4 (bs : List UInt8) : List UInt8 :=\n  \
               List.casesOn bs [] fun _ bs1 =>\n  \
               List.casesOn bs1 [] fun _ bs2 =>\n  \
               List.casesOn bs2 [] fun _ bs3 =>\n  \
               List.casesOn bs3 [] fun _ bs4 => bs4\n\n\
             @[expose] def _{p}_pl_d16 (bs : List UInt8) : List UInt8 :=\n  \
               _{p}_pl_d4 (_{p}_pl_d4 (_{p}_pl_d4 (_{p}_pl_d4 bs)))\n\n\
             @[expose] def _{p}_pl_hcode (bs : List UInt8) : Nat :=\n  \
               List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val\n\n\
             @[expose] def _{p}_pl_withNat {{α : Type}} (n : Nat) (k : Nat → α) : α :=\n  \
               Nat.casesOn n (k 0) fun m => k (Nat.succ m)\n\n\
             @[expose] def _{p}_pl_withU8 {{α : Type}} (bs : List UInt8) (k : List UInt8 → α) : α :=\n  \
               List.casesOn bs (k []) fun b rest => k (b :: rest)\n\n\
             @[expose] def _{p}_pl_eqBytes : List UInt8 → List Nat → Bool\n  \
               | [], [] => true\n  \
               | b :: bs, c :: cs => bif Nat.beq b.toBitVec.toFin.val c then _{p}_pl_eqBytes bs cs else false\n  \
               | _, _ => false\n\n\
             @[expose] def _{p}_pl_matchPfx {{α : Type}} : List UInt8 → List Nat → (List UInt8 → α) → α → α\n  \
               | bs, [], k, _ => k bs\n  \
               | [], _ :: _, _, d => d\n  \
               | b :: bs, c :: cs, k, d =>\n    \
                 bif Nat.beq b.toBitVec.toFin.val c then _{p}_pl_matchPfx bs cs k d else d\n"
        );
    }
    let _ = writeln!(out, "@[expose] def {p}Pl : AtomSep.ObjLink.LinkPlacement where");
    render_atom_addr_field(out, p, &witness.atom_addr, id_expr_map);
    render_sym_addr_field(out, p, &witness.sym_addr, &witness.undef_weak);

    if !witness.undef_weak.is_empty() {
        render_undef_weak_field(out, p, &witness.undef_weak);
    }

    if !witness.got_slot.is_empty() {
        render_got_slot_field(out, p, &witness.got_slot, id_expr_map);
    }

    if !witness.veneer_at.is_empty() {
        render_veneer_at_field(out, p, &witness.veneer_at, id_expr_map);
    }
    if needs_helpers {
        out.push_str("\nend\n\n");
    } else {
        out.push('\n');
    }
}

// ---------------------------------------------------------------------------
// Internal ELF64 parser & candidate/realization verifiers
// ---------------------------------------------------------------------------

fn parse_static_elf(bytes: &[u8]) -> Result<ParsedStaticElf<'_>> {
    if bytes.len() < 64 {
        bail!("ELF file is shorter than 64-byte ELF64 header ({} bytes)", bytes.len());
    }
    if bytes[0..6] != [0x7f, b'E', b'L', b'F', 2, 1] {
        bail!("ELF file is not a 64-bit little-endian ELF image");
    }
    let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
    let e_machine = u16::from_le_bytes([bytes[18], bytes[19]]);
    let e_phoff = u64::from_le_bytes(bytes[32..40].try_into().unwrap());
    let e_phentsz = u16::from_le_bytes([bytes[54], bytes[55]]) as usize;
    let e_phnum = u16::from_le_bytes([bytes[56], bytes[57]]) as usize;
    if e_type != elf::ET_EXEC {
        bail!("expected static `ET_EXEC` ELF (e_type = 2), got e_type = {e_type}");
    }
    if e_machine != elf::EM_AARCH64 {
        bail!("expected `EM_AARCH64` ELF (e_machine = 183), got e_machine = {e_machine}");
    }
    if e_phoff != 64 || e_phentsz != 56 || e_phnum == 0 {
        bail!(
            "unsupported ELF64 program header layout (e_phoff={e_phoff}, e_phentsize={e_phentsz}, e_phnum={e_phnum})"
        );
    }
    let hdr_len = 64 + 56 * e_phnum;
    if hdr_len > bytes.len() {
        bail!("ELF64 program header table ({hdr_len} bytes) exceeds file size ({} bytes)", bytes.len());
    }

    let elf_file = ElfFile64::<Endianness>::parse(bytes)
        .map_err(|e| anyhow::anyhow!("failed to parse ELF64 binary: {e}"))?;
    let endian = elf_file.endian();
    let e_entry = elf_file.elf_header().e_entry(endian);
    let e_ph_bytes = (56 * e_phnum) as u64;

    let mut segs = Vec::new();
    let mut pt_tls: Option<TlsSeg> = None;
    let mut phdr_vaddr: u64 = 0;
    for ph in elf_file.elf_program_headers() {
        let p_type = ph.p_type(endian);
        if p_type == elf::PT_PHDR {
            phdr_vaddr = ph.p_vaddr(endian);
            continue;
        }
        if p_type == elf::PT_TLS {
            let p_offset = ph.p_offset(endian);
            let p_vaddr = ph.p_vaddr(endian);
            let p_filesz = ph.p_filesz(endian);
            let p_memsz = ph.p_memsz(endian);
            let p_align = ph.p_align(endian);
            if p_filesz > p_memsz || p_offset.saturating_add(p_filesz) > bytes.len() as u64 {
                bail!("malformed PT_TLS segment at vaddr 0x{p_vaddr:x}");
            }
            pt_tls = Some(TlsSeg {
                p_offset,
                p_vaddr,
                p_filesz,
                p_align,
            });
            continue;
        }
        if p_type != elf::PT_LOAD {
            continue;
        }
        let p_flags = ph.p_flags(endian);
        let p_offset = ph.p_offset(endian);
        let p_vaddr = ph.p_vaddr(endian);
        let p_filesz = ph.p_filesz(endian);
        let p_memsz = ph.p_memsz(endian);
        if p_filesz > p_memsz || p_offset.saturating_add(p_filesz) > bytes.len() as u64 {
            bail!("malformed PT_LOAD segment at vaddr 0x{p_vaddr:x}");
        }
        if p_memsz > 0 && phdr_vaddr == 0 {
            let page_start = p_vaddr & !0xfff;
            let lead = p_vaddr - page_start;
            let file_map_start = if p_offset >= lead && p_filesz > 0 {
                p_offset - lead
            } else {
                p_offset
            };
            let file_map_end = p_offset.saturating_add(p_filesz);
            if file_map_start <= e_phoff && e_phoff.saturating_add(e_ph_bytes) <= file_map_end {
                let extra = if file_map_start == p_offset { lead } else { 0 };
                phdr_vaddr = page_start
                    .wrapping_add(e_phoff - file_map_start)
                    .wrapping_add(extra);
            }
        }
        segs.push(LoadSeg {
            p_flags,
            p_offset,
            p_vaddr,
            p_filesz,
            p_memsz,
        });
    }

    let mut sec_ranges: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let sections = elf_file.elf_section_table();
    for sh in sections.iter() {
        let sh_flags = sh.sh_flags(endian) as u32;
        if (sh_flags & elf::SHF_ALLOC) == 0 {
            continue;
        }
        let Ok(raw_name) = sections.section_name(endian, sh) else {
            continue;
        };
        let Ok(sec_name) = std::str::from_utf8(raw_name) else {
            continue;
        };
        let sh_size = sh.sh_size(endian);
        if !sec_name.is_empty() && sh_size > 0 {
            sec_ranges.insert(sec_name.to_string(), (sh.sh_addr(endian), sh_size));
        }
    }

    let tls_tcb_size = pt_tls.map_or(16u64, |t| align_up_u64(16, t.p_align.max(1)));
    let mut syms_by_name: BTreeMap<String, Vec<ElfSymEntry>> = BTreeMap::new();
    let mut global_sym_addr: BTreeMap<String, u64> = BTreeMap::new();
    let mut hidden_local_addrs: BTreeMap<String, BTreeSet<u64>> = BTreeMap::new();
    let symtab = elf_file.elf_symbol_table();
    {
        let strings = symtab.strings();
        for sym in symtab.symbols() {
            let shndx = sym.st_shndx(endian);
            if shndx == elf::SHN_UNDEF || shndx == elf::SHN_COMMON {
                continue;
            }
            let Ok(raw) = sym.name(endian, strings) else {
                continue;
            };
            let Ok(name) = std::str::from_utf8(raw) else {
                continue;
            };
            if name.is_empty() {
                continue;
            }
            let is_tls = sym.st_type() == elf::STT_TLS;
            let addr = if is_tls {
                tls_tcb_size.wrapping_add(sym.st_value(endian))
            } else {
                sym.st_value(endian)
            };
            let bind = sym.st_bind();
            let vis = sym.st_visibility();
            syms_by_name
                .entry(name.to_string())
                .or_default()
                .push(ElfSymEntry { addr, is_tls, vis });
            if bind == elf::STB_GLOBAL {
                global_sym_addr.insert(name.to_string(), addr);
            } else if bind == elf::STB_WEAK || bind == elf::STB_GNU_UNIQUE {
                global_sym_addr.entry(name.to_string()).or_insert(addr);
            } else if bind == elf::STB_LOCAL
                && matches!(vis, elf::STV_HIDDEN | elf::STV_INTERNAL)
            {
                hidden_local_addrs
                    .entry(name.to_string())
                    .or_default()
                    .insert(addr);
            }
        }
    }
    // Static linkers (`ld.lld` / GNU `ld`) demote `STV_HIDDEN` / `STV_INTERNAL` global and weak
    // symbols to `STB_LOCAL` while preserving `st_other`. Record uniquely-addressed hidden symbols
    // in `global_sym_addr` when no `STB_GLOBAL`/`STB_WEAK`/`STB_GNU_UNIQUE` entry shadows them so
    // collisions with unrelated `STB_LOCAL`/`STV_DEFAULT` helpers do not break resolution.
    for (name, addrs) in hidden_local_addrs {
        if !global_sym_addr.contains_key(&name) && addrs.len() == 1 {
            global_sym_addr.insert(name, *addrs.iter().next().unwrap());
        }
    }

    Ok(ParsedStaticElf {
        bytes,
        e_entry,
        phdr_vaddr,
        e_phnum,
        hdr_len,
        segs,
        pt_tls,
        sec_ranges,
        syms_by_name,
        global_sym_addr,
    })
}

fn find_rx_file_slice<'a>(
    parsed: &'a ParsedStaticElf<'a>,
    vaddr: u64,
    len: usize,
) -> Option<(u64, &'a [u8])> {
    for seg in &parsed.segs {
        if (seg.p_flags & 5) == 5
            && (seg.p_flags & 2) == 0
            && seg.p_vaddr <= vaddr
            && (vaddr - seg.p_vaddr).saturating_add(len as u64) <= seg.p_filesz
        {
            let file_off = seg.p_offset + (vaddr - seg.p_vaddr);
            let start = file_off as usize;
            return Some((file_off, &parsed.bytes[start..start + len]));
        }
    }
    None
}

fn find_data_file_slice<'a>(
    parsed: &'a ParsedStaticElf<'a>,
    kind: DataKindIr,
    vaddr: u64,
    len: usize,
) -> Option<(u64, &'a [u8])> {
    find_data_file_slice_with_flags(parsed, kind, vaddr, len).map(|(off, _, s)| (off, s))
}

fn find_data_file_slice_with_flags<'a>(
    parsed: &'a ParsedStaticElf<'a>,
    kind: DataKindIr,
    vaddr: u64,
    len: usize,
) -> Option<(u64, u32, &'a [u8])> {
    for seg in &parsed.segs {
        let flags_ok = match kind {
            DataKindIr::Rodata => (seg.p_flags & 4) == 4 && (seg.p_flags & 2) == 0,
            DataKindIr::DataRelRo => {
                ((seg.p_flags & 4) == 4 && (seg.p_flags & 2) == 0)
                    || ((seg.p_flags & 6) == 6 && (seg.p_flags & 1) == 0)
            }
            DataKindIr::WritableData | DataKindIr::Bss => {
                (seg.p_flags & 6) == 6 && (seg.p_flags & 1) == 0
            }
        };
        if flags_ok
            && seg.p_vaddr <= vaddr
            && (vaddr - seg.p_vaddr).saturating_add(len as u64) <= seg.p_filesz
        {
            let file_off = seg.p_offset + (vaddr - seg.p_vaddr);
            let start = file_off as usize;
            return Some((file_off, seg.p_flags, &parsed.bytes[start..start + len]));
        }
    }
    None
}

fn find_any_load_slice<'a>(
    parsed: &'a ParsedStaticElf<'a>,
    vaddr: u64,
    len: usize,
) -> Option<&'a [u8]> {
    for seg in &parsed.segs {
        if seg.p_vaddr <= vaddr
            && (vaddr - seg.p_vaddr).saturating_add(len as u64) <= seg.p_filesz
        {
            let start = (seg.p_offset + (vaddr - seg.p_vaddr)) as usize;
            return Some(&parsed.bytes[start..start + len]);
        }
    }
    None
}

fn phdr_maps_bss_range(parsed: &ParsedStaticElf<'_>, vaddr: u64, len: u64) -> bool {
    parsed.segs.iter().any(|seg| {
        (seg.p_flags & 6) == 6
            && (seg.p_flags & 1) == 0
            && seg.p_vaddr.saturating_add(seg.p_filesz) <= vaddr
            && (vaddr - seg.p_vaddr).saturating_add(len) <= seg.p_memsz
    })
}

#[derive(Clone, Debug)]
struct AnchorInfo {
    name: String,
    offset: u64,
    bind: SymBind,
    vis: u8,
}

fn matching_anchor_entries<'a>(a: &AnchorInfo, elf_syms: &'a [ElfSymEntry]) -> Vec<&'a ElfSymEntry> {
    if a.bind != SymBind::Local && matches!(a.vis, elf::STV_HIDDEN | elf::STV_INTERNAL) {
        let vis_matched: Vec<&ElfSymEntry> = elf_syms
            .iter()
            .filter(|es| !es.is_tls && es.vis == a.vis)
            .collect();
        if !vis_matched.is_empty() {
            return vis_matched;
        }
    }
    elf_syms.iter().filter(|es| !es.is_tls).collect()
}

fn align_up_u64(val: u64, align: u64) -> u64 {
    if align <= 1 {
        val
    } else if align.is_power_of_two() {
        (val + align - 1) & !(align - 1)
    } else {
        val.div_ceil(align) * align
    }
}

fn is_aarch64_mapping_sym(name: &str) -> bool {
    matches!(name, "$x" | "$d") || name.starts_with("$x.") || name.starts_with("$d.")
}

fn collect_section_symbol_anchors(
    id: &AtomIdIr,
    obj_opt: Option<&ObjObject>,
    bundle: &AtomBundle,
) -> Vec<AnchorInfo> {
    let mut anchors = Vec::new();
    if let Some(obj) = obj_opt {
        for sym in &obj.symbols {
            if sym.sec == SymSection::Sec(id.idx)
                && sym.kind != SymKind::Section
                && !sym.raw_name.is_empty()
                && !is_aarch64_mapping_sym(&sym.raw_name)
            {
                anchors.push(AnchorInfo {
                    name: sym.raw_name.clone(),
                    offset: sym.value,
                    bind: sym.bind,
                    vis: sym.vis,
                });
            }
        }
    }
    for exp in &bundle.exports {
        if exp.atom == *id
            && !anchors
                .iter()
                .any(|a| a.name == exp.name && a.offset == exp.offset)
        {
            anchors.push(AnchorInfo {
                name: exp.name.clone(),
                offset: exp.offset,
                bind: if exp.weak {
                    SymBind::Weak
                } else {
                    SymBind::Global
                },
                vis: elf::STV_DEFAULT,
            });
        }
    }
    anchors
}

fn initial_atom_candidates_code(
    c: &CodeAtomIr,
    obj_opt: Option<&ObjObject>,
    bundle: &AtomBundle,
    incoming_atom_refs: &BTreeSet<AtomIdIr>,
    parsed: &ParsedStaticElf<'_>,
) -> BTreeSet<u64> {
    let anchors = collect_section_symbol_anchors(&c.id, obj_opt, bundle);
    let mut cands = BTreeSet::new();
    if anchors.is_empty() {
        if !c.bytes.is_empty() && (c.debug_name == ".init" || c.debug_name == ".fini") {
            let fallback_sym = if c.debug_name == ".init" { "_init" } else { "_fini" };
            let range_opt = parsed
                .sec_ranges
                .get(&c.debug_name)
                .copied()
                .or_else(|| parsed.global_sym_addr.get(fallback_sym).map(|&a| (a, 64)));
            if let Some((sec_start, sec_len)) = range_opt {
                let step = c.align.max(4);
                let mut addr = align_up_u64(sec_start, step);
                let sec_end = sec_start.saturating_add(sec_len);
                while addr.saturating_add(c.bytes.len() as u64) <= sec_end {
                    if code_template_matches(c, addr, parsed) {
                        cands.insert(addr);
                    }
                    let Some(next) = addr.checked_add(step) else {
                        break;
                    };
                    addr = next;
                }
            }
        }
        return cands;
    }
    let require_weak = !anchors.iter().any(|a| a.bind == SymBind::Global)
        && anchors.iter().any(|a| is_weak_bind(a.bind))
        && !incoming_atom_refs.contains(&c.id);
    for a in &anchors {
        let Some(elf_syms) = parsed.syms_by_name.get(&a.name) else {
            continue;
        };
        for es in matching_anchor_entries(a, elf_syms) {
            let Some(base) = es.addr.checked_sub(a.offset) else {
                continue;
            };
            if (!require_weak || weak_anchor_survived(base, &anchors, parsed))
                && all_strong_anchors_present(base, &anchors, parsed)
                && code_template_matches(c, base, parsed)
            {
                cands.insert(base);
            }
        }
    }
    cands
}

fn initial_atom_candidates_data(
    d: &DataAtomIr,
    obj_opt: Option<&ObjObject>,
    bundle: &AtomBundle,
    incoming_atom_refs: &BTreeSet<AtomIdIr>,
    parsed: &ParsedStaticElf<'_>,
) -> BTreeSet<u64> {
    let anchors = collect_section_symbol_anchors(&d.id, obj_opt, bundle);
    let mut cands = BTreeSet::new();
    let require_weak = !anchors.iter().any(|a| a.bind == SymBind::Global)
        && anchors.iter().any(|a| is_weak_bind(a.bind))
        && !incoming_atom_refs.contains(&d.id);
    for a in &anchors {
        let Some(elf_syms) = parsed.syms_by_name.get(&a.name) else {
            continue;
        };
        for es in matching_anchor_entries(a, elf_syms) {
            let Some(base) = es.addr.checked_sub(a.offset) else {
                continue;
            };
            if (!require_weak || weak_anchor_survived(base, &anchors, parsed))
                && all_strong_anchors_present(base, &anchors, parsed)
                && data_template_matches(d, base, parsed)
            {
                cands.insert(base);
            }
        }
    }
    cands
}

fn weak_anchor_survived(base: u64, anchors: &[AnchorInfo], parsed: &ParsedStaticElf<'_>) -> bool {
    anchors.iter().filter(|a| is_weak_bind(a.bind)).any(|a| {
        let want = base.wrapping_add(a.offset);
        parsed
            .syms_by_name
            .get(&a.name)
            .is_some_and(|list| matching_anchor_entries(a, list).iter().any(|e| e.addr == want))
    })
}

fn all_strong_anchors_present(
    base: u64,
    anchors: &[AnchorInfo],
    parsed: &ParsedStaticElf<'_>,
) -> bool {
    for a in anchors {
        if is_weak_bind(a.bind) {
            continue;
        }
        let want = base.wrapping_add(a.offset);
        let ok = parsed
            .syms_by_name
            .get(&a.name)
            .is_some_and(|list| matching_anchor_entries(a, list).iter().any(|e| e.addr == want));
        if !ok {
            return false;
        }
    }
    true
}

fn code_template_matches(c: &CodeAtomIr, base: u64, parsed: &ParsedStaticElf<'_>) -> bool {
    let align = c.align.max(4);
    if base % align != 0 || (base as u128) + (c.bytes.len() as u128) > (1u128 << 48) {
        return false;
    }
    let Some((_, slice)) = find_rx_file_slice(parsed, base, c.bytes.len()) else {
        return false;
    };
    let mut reloc_offs: BTreeSet<usize> = BTreeSet::new();
    for r in &c.relocs {
        reloc_offs.insert(r.offset as usize);
    }
    let mut off = 0usize;
    while off + 4 <= c.bytes.len() {
        if !reloc_offs.contains(&off) && word_of_bytes_le(slice, off) != word_of_bytes_le(&c.bytes, off)
        {
            return false;
        }
        off += 4;
    }
    true
}

fn data_template_matches(d: &DataAtomIr, base: u64, parsed: &ParsedStaticElf<'_>) -> bool {
    let align = d.align.max(1);
    if base % align != 0 || (base as u128) + (d.size as u128) > (1u128 << 48) {
        return false;
    }
    if d.kind == DataKindIr::Bss && phdr_maps_bss_range(parsed, base, d.size) {
        return true;
    }
    let Some((_, slice)) = find_data_file_slice(parsed, d.kind, base, d.size as usize) else {
        return false;
    };
    let mut reloc_covered = vec![false; d.size as usize];
    for r in &d.relocs {
        let w = match r.kind {
            RelocKind::Abs64 => 8usize,
            RelocKind::Abs32 | RelocKind::Prel32 => 4usize,
            _ => return false,
        };
        for slot in &mut reloc_covered[r.offset as usize..r.offset as usize + w] {
            *slot = true;
        }
    }
    for i in 0..d.size as usize {
        if !reloc_covered[i] {
            let expected = d.bytes.get(i).copied().unwrap_or(0);
            if slice[i] != expected {
                return false;
            }
        }
    }
    true
}

fn apply_implied_candidate(
    dst_id: &AtomIdIr,
    implied_base: u64,
    bundle: &AtomBundle,
    parsed: &ParsedStaticElf<'_>,
    candidates: &mut BTreeMap<AtomIdIr, BTreeSet<u64>>,
) -> bool {
    let template_ok = if let Some(c) = bundle.code.iter().find(|c| c.id == *dst_id) {
        code_template_matches(c, implied_base, parsed)
    } else if let Some(d) = bundle.data.iter().find(|d| d.id == *dst_id) {
        data_template_matches(d, implied_base, parsed)
    } else {
        false
    };
    if !template_ok {
        return false;
    }
    let Some(entry) = candidates.get_mut(dst_id) else {
        return false;
    };
    if entry.is_empty() {
        entry.insert(implied_base);
        return true;
    }
    if entry.len() > 1 && entry.contains(&implied_base) {
        entry.clear();
        entry.insert(implied_base);
        return true;
    }
    false
}

fn resolve_intra_target_atom(target: &TargetRefIr, bundle: &AtomBundle) -> Option<(AtomIdIr, u64)> {
    match target {
        TargetRefIr::Atom { id, sec_off } => Some((id.clone(), *sec_off)),
        TargetRefIr::Sym { name, weak: false } => bundle
            .find_strong_export(name)
            .map(|e| (e.atom.clone(), e.offset)),
        TargetRefIr::Sym { .. } => None,
    }
}

fn decode_code_implied_atom_targets(
    c: &CodeAtomIr,
    base: u64,
    slice: &[u8],
    bundle: &AtomBundle,
    parsed: &ParsedStaticElf<'_>,
) -> Vec<(AtomIdIr, u64)> {
    let mut out = Vec::new();
    for (idx, r) in c.relocs.iter().enumerate() {
        let Some((dst_id, sec_off)) = resolve_intra_target_atom(&r.target, bundle) else {
            continue;
        };
        let off = r.offset as usize;
        let pc = base.wrapping_add(r.offset);
        let w_elf0 = word_of_bytes_le(slice, off);

        let decoded_target: Option<(u64, bool)> = match r.kind {
            RelocKind::Call26 | RelocKind::Jump26 => decode_branch26_target(pc, w_elf0).map(|dest| {
                if let Some(thunk_bs) = find_rx_file_slice(parsed, dest, 16).map(|(_, s)| s)
                    && word_of_bytes_le(thunk_bs, 0) == 0x5800_0050
                    && word_of_bytes_le(thunk_bs, 4) == 0xd61f_0200
                {
                    (u64_of_bytes_le(thunk_bs, 8), true)
                } else {
                    (dest, true)
                }
            }),
            RelocKind::AdrPrelLo21 => decode_adr_target(pc, w_elf0).map(|t| (t, true)),
            RelocKind::Condbr19 | RelocKind::LdPrelLo19 => {
                let imm19 = ((w_elf0 >> 5) & 0x7ffff) as i64;
                let signed = ((imm19 << 45) >> 45) * 4;
                Some((pc.wrapping_add(signed as u64), true))
            }
            RelocKind::Prel32 => {
                let delta = (w_elf0 as i32) as i64;
                Some((pc.wrapping_add(delta as u64), true))
            }
            RelocKind::AdrpHi21 | RelocKind::AdrpHi21Nc => {
                if let Some(r2) = c.relocs.get(idx + 1)
                    && r2.target == r.target
                    && r2.addend == r.addend
                    && r2.offset == r.offset + 4
                    && w_elf0 == NOP
                    && is_adr(word_of_bytes_le(slice, r2.offset as usize))
                {
                    decode_adr_target(
                        pc.wrapping_add(4),
                        word_of_bytes_le(slice, r2.offset as usize),
                    )
                    .map(|t| (t, true))
                } else if let Some(page) = decode_adrp_page(pc, w_elf0) {
                    let rd = w_elf0 & 0x1f;
                    c.relocs[idx + 1..].iter().find_map(|r2| {
                        if r2.target != r.target || r2.addend != r.addend {
                            return None;
                        }
                        let scale = lo12_scale(r2.kind)?;
                        let w_elf1 = word_of_bytes_le(slice, r2.offset as usize);
                        if ((w_elf1 >> 5) & 0x1f) != rd {
                            return None;
                        }
                        Some((page.wrapping_add(decode_lo12_scaled(w_elf1, scale)), true))
                    })
                } else {
                    None
                }
            }
            RelocKind::AdrGotPage => {
                if let Some(r2) = c.relocs.get(idx + 1)
                    && r2.kind == RelocKind::Ld64GotLo12Nc
                    && r2.target == r.target
                    && r2.offset == r.offset + 4
                    && w_elf0 == NOP
                    && is_adr(word_of_bytes_le(slice, off + 4))
                {
                    decode_adr_target(pc.wrapping_add(4), word_of_bytes_le(slice, off + 4))
                        .map(|s| (s, false))
                } else if let Some(page) = decode_adrp_page(pc, w_elf0) {
                    let rd = w_elf0 & 0x1f;
                    c.relocs[idx + 1..].iter().find_map(|r2| {
                        if r2.kind != RelocKind::Ld64GotLo12Nc || r2.target != r.target {
                            return None;
                        }
                        let w_elf1 = word_of_bytes_le(slice, r2.offset as usize);
                        if ((w_elf1 >> 5) & 0x1f) != rd {
                            return None;
                        }
                        if is_add_imm64(w_elf1) {
                            Some((page.wrapping_add(decode_lo12_scaled(w_elf1, 0)), false))
                        } else if is_ldr64_unsigned(w_elf1) {
                            let g = page.wrapping_add(decode_lo12_scaled(w_elf1, 3));
                            find_any_load_slice(parsed, g, 8)
                                .map(|slot| (u64_of_bytes_le(slot, 0), false))
                        } else {
                            None
                        }
                    })
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some((addr, include_addend)) = decoded_target {
            let sym_base = if include_addend {
                addr.wrapping_sub(r.addend as u64)
            } else {
                addr
            };
            if let Some(implied_base) = sym_base.checked_sub(sec_off) {
                out.push((dst_id, implied_base));
            }
        }
    }
    out
}

fn decode_data_implied_atom_targets(
    d: &DataAtomIr,
    base: u64,
    slice: &[u8],
    bundle: &AtomBundle,
) -> Vec<(AtomIdIr, u64)> {
    let mut out = Vec::new();
    for r in &d.relocs {
        let Some((dst_id, sec_off)) = resolve_intra_target_atom(&r.target, bundle) else {
            continue;
        };
        let off = r.offset as usize;
        let pc = base.wrapping_add(r.offset);
        let t_opt = match r.kind {
            RelocKind::Abs64 => Some(u64_of_bytes_le(slice, off)),
            RelocKind::Prel32 => {
                let delta = (word_of_bytes_le(slice, off) as i32) as i64;
                Some(pc.wrapping_add(delta as u64))
            }
            _ => None,
        };
        if let Some(t) = t_opt {
            let sym_base = t.wrapping_sub(r.addend as u64);
            if let Some(implied_base) = sym_base.checked_sub(sec_off) {
                out.push((dst_id, implied_base));
            }
        }
    }
    out
}

fn lo12_scale(kind: RelocKind) -> Option<u32> {
    match kind {
        RelocKind::AddLo12 | RelocKind::Ldst8Lo12 => Some(0),
        RelocKind::Ldst16Lo12 => Some(1),
        RelocKind::Ldst32Lo12 => Some(2),
        RelocKind::Ldst64Lo12 => Some(3),
        RelocKind::Ldst128Lo12 => Some(4),
        _ => None,
    }
}

fn verify_veneer_in_elf(
    parsed: &ParsedStaticElf<'_>,
    veneer_addr: u64,
    target_addr: u64,
    atom_name: &str,
    reloc_off: u64,
) -> Result<()> {
    if veneer_addr % 8 == 0
        && let Some((_, bs)) = find_rx_file_slice(parsed, veneer_addr, 16)
        && bs == abs_long_thunk_bytes(target_addr)
    {
        return Ok(());
    }
    if branch_in_range(veneer_addr, target_addr)
        && let Some((_, bs)) = find_rx_file_slice(parsed, veneer_addr, 4)
        && bs == branch_word(0x1400_0000, veneer_addr, target_addr).to_le_bytes()
    {
        return Ok(());
    }
    bail!(
        "code atom `{atom_name}` branch at +0x{reloc_off:x} targets 0x{veneer_addr:x} (expected 0x{target_addr:x}), which is neither an `__AArch64AbsLongThunk` nor a 4-byte `B` veneer"
    )
}

fn verify_got_slot_in_elf(
    parsed: &ParsedStaticElf<'_>,
    g_addr: u64,
    s_addr: u64,
    atom_name: &str,
    reloc_off: u64,
) -> Result<()> {
    if g_addr % 8 != 0 {
        bail!("code atom `{atom_name}` at +0x{reloc_off:x} has misaligned GOT slot 0x{g_addr:x}");
    }
    let Some(bs) = find_any_load_slice(parsed, g_addr, 8) else {
        bail!("code atom `{atom_name}` at +0x{reloc_off:x} GOT slot 0x{g_addr:x} is outside PT_LOAD");
    };
    let got_val = u64_of_bytes_le(bs, 0);
    if got_val != s_addr {
        bail!(
            "code atom `{atom_name}` at +0x{reloc_off:x} GOT slot 0x{g_addr:x} holds 0x{got_val:x}, expected 0x{s_addr:x}"
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Exact Rust mirrors of `AtomSep.ObjLink` realization predicates
// ---------------------------------------------------------------------------

fn target_base(
    target: &TargetRefIr,
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
) -> u64 {
    match target {
        TargetRefIr::Atom { id, sec_off } => atom_addr
            .get(id)
            .copied()
            .unwrap_or(0)
            .wrapping_add(*sec_off),
        TargetRefIr::Sym { name, .. } => sym_addr.get(name).copied().unwrap_or(0),
    }
}

fn resolve_target(
    target: &TargetRefIr,
    addend: i64,
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
) -> u64 {
    target_base(target, atom_addr, sym_addr).wrapping_add(addend as u64)
}

fn is_undef_weak_target(target: &TargetRefIr, undef_weak: &BTreeSet<String>) -> bool {
    matches!(target, TargetRefIr::Sym { name, weak: true } if undef_weak.contains(name))
}

fn reloc_site_at(relocs: &[RelocSiteIr], off: u64) -> Option<&RelocSiteIr> {
    relocs.iter().find(|r| r.offset == off)
}

fn relaxable_adrp_add_at<'a>(c: &'a CodeAtomIr, off: usize) -> Option<(u32, &'a RelocSiteIr)> {
    let r1 = reloc_site_at(&c.relocs, off as u64)?;
    let r2 = reloc_site_at(&c.relocs, (off + 4) as u64)?;
    let w0 = word_of_bytes_le(&c.bytes, off);
    let w1 = word_of_bytes_le(&c.bytes, off + 4);
    let rd = w0 & 0x1f;
    if r1.kind == RelocKind::AdrpHi21
        && r2.kind == RelocKind::AddLo12
        && r1.target == r2.target
        && r1.addend == r2.addend
        && is_adrp(w0)
        && is_adrp(0x9000_0000 | rd)
        && is_add_imm64(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

fn relaxable_got_pair_at<'a>(c: &'a CodeAtomIr, off: usize) -> Option<(u32, &'a RelocSiteIr)> {
    let r1 = reloc_site_at(&c.relocs, off as u64)?;
    let r2 = reloc_site_at(&c.relocs, (off + 4) as u64)?;
    let w0 = word_of_bytes_le(&c.bytes, off);
    let w1 = word_of_bytes_le(&c.bytes, off + 4);
    let rd = w0 & 0x1f;
    if r1.kind == RelocKind::AdrGotPage
        && r2.kind == RelocKind::Ld64GotLo12Nc
        && r1.target == r2.target
        && r1.addend == 0
        && r2.addend == 0
        && is_adrp(w0)
        && is_ldr64_unsigned(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

fn relaxable_tlsie_pair_at(c: &CodeAtomIr, off: usize) -> Option<(u32, &RelocSiteIr)> {
    let r1 = reloc_site_at(&c.relocs, off as u64)?;
    let r2 = reloc_site_at(&c.relocs, (off + 4) as u64)?;
    let w0 = word_of_bytes_le(&c.bytes, off);
    let w1 = word_of_bytes_le(&c.bytes, off + 4);
    let rd = w0 & 0x1f;
    if r1.kind == RelocKind::TlsieAdrGottprelPage21
        && r2.kind == RelocKind::TlsieLd64GottprelLo12Nc
        && r1.target == r2.target
        && r1.addend == 0
        && r2.addend == 0
        && is_adrp(w0)
        && is_ldr64_unsigned(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

fn check_got_relaxed_to_adrp_add(
    c: &CodeAtomIr,
    elf_slice: &[u8],
    off: usize,
) -> Option<(u32, u32)> {
    let _ = relaxable_got_pair_at(c, off)?;
    let w1 = word_of_bytes_le(&c.bytes, off + 4);
    let w_elf1 = word_of_bytes_le(elf_slice, off + 4);
    Some((w1, w_elf1))
}

#[allow(clippy::too_many_arguments)]
fn code_atom_realizes_slice(
    c: &CodeAtomIr,
    base: u64,
    elf_slice: &[u8],
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
    undef_weak: &BTreeSet<String>,
    got_slot: &BTreeMap<TargetRefIr, u64>,
    veneer_at: &BTreeMap<(AtomIdIr, u64), u64>,
) -> bool {
    let align = c.align.max(4);
    if c.bytes.len() % 4 != 0
        || elf_slice.len() != c.bytes.len()
        || base % align != 0
        || (base as u128) + (c.bytes.len() as u128) > (1u128 << 48)
        || !c
            .relocs
            .iter()
            .all(|r| r.offset % 4 == 0 && r.offset + 4 <= c.bytes.len() as u64)
    {
        return false;
    }

    let mut off = 0usize;
    while off < c.bytes.len() {
        let pc = base.wrapping_add(off as u64);
        let w0 = word_of_bytes_le(&c.bytes, off);
        let w_elf0 = word_of_bytes_le(elf_slice, off);

        if off + 8 <= c.bytes.len() {
            if let Some((rd, r1)) = relaxable_adrp_add_at(c, off) {
                let w1 = word_of_bytes_le(&c.bytes, off + 4);
                let w_elf1 = word_of_bytes_le(elf_slice, off + 4);
                let t = resolve_target(&r1.target, r1.addend, atom_addr, sym_addr);
                let unrelaxed = adrp_in_range(pc, t)
                    && w_elf0 == adrp_word(w0, pc, t)
                    && w_elf1 == lo12_word(0, w1, t);
                let relaxed = adr_in_range(pc.wrapping_add(4), t)
                    && w_elf0 == NOP
                    && w_elf1 == adr_word(adr_template(rd), pc.wrapping_add(4), t);
                if !(unrelaxed || relaxed) {
                    return false;
                }
                off += 8;
                continue;
            }
            if let Some((rd, r1)) = relaxable_got_pair_at(c, off) {
                let w1 = word_of_bytes_le(&c.bytes, off + 4);
                let w_elf1 = word_of_bytes_le(elf_slice, off + 4);
                let s = target_base(&r1.target, atom_addr, sym_addr);
                let g = got_slot.get(&r1.target).copied().unwrap_or(0);
                let unrelaxed_got = adrp_in_range(pc, g)
                    && lo12_aligned(3, g)
                    && w_elf0 == adrp_word(w0, pc, g)
                    && w_elf1 == lo12_word(3, w1, g);
                let got_to_adrp_add = adrp_in_range(pc, s)
                    && w_elf0 == adrp_word(w0, pc, s)
                    && w_elf1 == lo12_word(0, ldr_to_add_word(w1), s);
                let got_to_nop_adr = adr_in_range(pc.wrapping_add(4), s)
                    && w_elf0 == NOP
                    && w_elf1 == adr_word(adr_template(rd), pc.wrapping_add(4), s);
                if !(unrelaxed_got || got_to_adrp_add || got_to_nop_adr) {
                    return false;
                }
                off += 8;
                continue;
            }
            if let Some((_rd, r1)) = relaxable_tlsie_pair_at(c, off) {
                let w1 = word_of_bytes_le(&c.bytes, off + 4);
                let w_elf1 = word_of_bytes_le(elf_slice, off + 4);
                let s = target_base(&r1.target, atom_addr, sym_addr);
                let g = got_slot.get(&r1.target).copied().unwrap_or(0);
                let unrelaxed_tlsie = g != 0
                    && adrp_in_range(pc, g)
                    && lo12_aligned(3, g)
                    && w_elf0 == adrp_word(w0, pc, g)
                    && w_elf1 == lo12_word(3, w1, g);
                let relaxed_tlsie = tls_ie_in_range(s)
                    && w_elf0 == tlsie_movz_word(w0, s)
                    && w_elf1 == tlsie_movk_word(w1, s);
                if !(unrelaxed_tlsie || relaxed_tlsie) {
                    return false;
                }
                off += 8;
                continue;
            }
        }

        let word_ok = match reloc_site_at(&c.relocs, off as u64) {
            None => w_elf0 == w0,
            Some(r) => single_reloc_realizes_word(
                &c.id,
                pc,
                off as u64,
                w0,
                w_elf0,
                r,
                atom_addr,
                sym_addr,
                undef_weak,
                got_slot,
                veneer_at,
            ),
        };
        if !word_ok {
            return false;
        }
        off += 4;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn single_reloc_realizes_word(
    atom_id: &AtomIdIr,
    pc: u64,
    off: u64,
    w0: u32,
    w_elf: u32,
    r: &RelocSiteIr,
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
    undef_weak: &BTreeSet<String>,
    got_slot: &BTreeMap<TargetRefIr, u64>,
    veneer_at: &BTreeMap<(AtomIdIr, u64), u64>,
) -> bool {
    let t = resolve_target(&r.target, r.addend, atom_addr, sym_addr);
    match r.kind {
        RelocKind::Call26 | RelocKind::Jump26 => {
            if is_undef_weak_target(&r.target, undef_weak) {
                w_elf == branch_word(w0, pc, pc.wrapping_add(4)) || w_elf == NOP
            } else {
                let dest = veneer_at
                    .get(&(atom_id.clone(), off))
                    .copied()
                    .unwrap_or(t);
                branch_in_range(pc, dest) && w_elf == branch_word(w0, pc, dest)
            }
        }
        RelocKind::AdrpHi21 => adrp_in_range(pc, t) && w_elf == adrp_word(w0, pc, t),
        RelocKind::AdrpHi21Nc => w_elf == adrp_word(w0, pc, t),
        RelocKind::AddLo12 | RelocKind::Ldst8Lo12 => w_elf == lo12_word(0, w0, t),
        RelocKind::Ldst16Lo12 => lo12_aligned(1, t) && w_elf == lo12_word(1, w0, t),
        RelocKind::Ldst32Lo12 => lo12_aligned(2, t) && w_elf == lo12_word(2, w0, t),
        RelocKind::Ldst64Lo12 => lo12_aligned(3, t) && w_elf == lo12_word(3, w0, t),
        RelocKind::Ldst128Lo12 => lo12_aligned(4, t) && w_elf == lo12_word(4, w0, t),
        RelocKind::Condbr19 | RelocKind::LdPrelLo19 => {
            imm19_in_range(pc, t) && w_elf == imm19_word(w0, pc, t)
        }
        RelocKind::Tstbr14 => tstbr14_in_range(pc, t) && w_elf == tstbr14_word(w0, pc, t),
        RelocKind::AdrPrelLo21 => adr_in_range(pc, t) && w_elf == adr_word(w0, pc, t),
        RelocKind::Prel32 => prel32_in_range(pc, t) && w_elf == (t.wrapping_sub(pc) as u32),
        RelocKind::AdrGotPage => {
            let g = got_slot.get(&r.target).copied().unwrap_or(0);
            adrp_in_range(pc, g) && w_elf == adrp_word(w0, pc, g)
        }
        RelocKind::Ld64GotLo12Nc => {
            let g = got_slot.get(&r.target).copied().unwrap_or(0);
            lo12_aligned(3, g) && w_elf == lo12_word(3, w0, g)
        }
        RelocKind::TlsieAdrGottprelPage21 => {
            let g = got_slot.get(&r.target).copied().unwrap_or(0);
            (g != 0 && adrp_in_range(pc, g) && w_elf == adrp_word(w0, pc, g))
                || (tls_ie_in_range(t) && w_elf == tlsie_movz_word(w0, t))
        }
        RelocKind::TlsieLd64GottprelLo12Nc => {
            let g = got_slot.get(&r.target).copied().unwrap_or(0);
            (g != 0 && lo12_aligned(3, g) && w_elf == lo12_word(3, w0, g))
                || (tls_ie_in_range(t) && w_elf == tlsie_movk_word(w0, t))
        }
        RelocKind::Abs64 | RelocKind::Abs32 => false,
        other => {
            let tp = match &r.target {
                TargetRefIr::Sym { .. } => t,
                TargetRefIr::Atom { .. } => r.addend as u64,
            };
            w_elf == patch_reloc_word(other, w0, pc, tp)
        }
    }
}

fn data_atom_realizes_slice(
    d: &DataAtomIr,
    base: u64,
    elf_slice: &[u8],
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
) -> bool {
    let align = d.align.max(1);
    if elf_slice.len() != d.size as usize
        || base % align != 0
        || (base as u128) + (d.size as u128) > (1u128 << 48)
    {
        return false;
    }
    let mut off = 0usize;
    while off < d.size as usize {
        if let Some(r) = reloc_site_at(&d.relocs, off as u64) {
            let t = resolve_target(&r.target, r.addend, atom_addr, sym_addr);
            let pc = base.wrapping_add(off as u64);
            match r.kind {
                RelocKind::Abs64 => {
                    if off + 8 > d.size as usize || elf_slice[off..off + 8] != t.to_le_bytes() {
                        return false;
                    }
                    off += 8;
                }
                RelocKind::Abs32 => {
                    if off + 4 > d.size as usize
                        || elf_slice[off..off + 4] != (t as u32).to_le_bytes()
                    {
                        return false;
                    }
                    off += 4;
                }
                RelocKind::Prel32 => {
                    if off + 4 > d.size as usize
                        || !prel32_in_range(pc, t)
                        || elf_slice[off..off + 4] != (t.wrapping_sub(pc) as u32).to_le_bytes()
                    {
                        return false;
                    }
                    off += 4;
                }
                _ => return false,
            }
        } else {
            let expected = d.bytes.get(off).copied().unwrap_or(0);
            if elf_slice[off] != expected {
                return false;
            }
            off += 1;
        }
    }
    true
}

fn init_or_fini_array_sec(sec_name: &str) -> Option<&'static str> {
    if sec_name == ".init_array" || sec_name.starts_with(".init_array.") {
        Some(".init_array")
    } else if sec_name == ".fini_array" || sec_name.starts_with(".fini_array.") {
        Some(".fini_array")
    } else {
        None
    }
}

fn discover_init_fini_array_candidates(
    d: &DataAtomIr,
    arr_sec: &str,
    unique_addrs: &BTreeMap<AtomIdIr, u64>,
    _bundle: &AtomBundle,
    parsed: &ParsedStaticElf<'_>,
) -> Option<BTreeSet<u64>> {
    let &(sec_start, sec_len) = parsed.sec_ranges.get(arr_sec)?;
    let mut temp_sym_addr: BTreeMap<String, u64> = BTreeMap::new();
    for r in &d.relocs {
        match &r.target {
            TargetRefIr::Atom { id, .. } => {
                if !unique_addrs.contains_key(id) {
                    return None;
                }
            }
            TargetRefIr::Sym { name, .. } => {
                if let Some(&a) = parsed.global_sym_addr.get(name) {
                    temp_sym_addr.insert(name.clone(), a);
                } else if let Some(list) = parsed.syms_by_name.get(name)
                    && list.len() == 1
                {
                    temp_sym_addr.insert(name.clone(), list[0].addr);
                } else if let Some(&(sec_vaddr, _)) = parsed.sec_ranges.get(name) {
                    temp_sym_addr.insert(name.clone(), sec_vaddr);
                } else if name == ".eh_frame" {
                    temp_sym_addr.insert(name.clone(), 0);
                } else {
                    return None;
                }
            }
        }
    }
    let step = d.align.max(8);
    let mut addr = align_up_u64(sec_start, d.align.max(1));
    let sec_end = sec_start.saturating_add(sec_len);
    let mut cands = BTreeSet::new();
    while addr.saturating_add(d.size) <= sec_end {
        if let Some((_, slice)) = find_data_file_slice(parsed, d.kind, addr, d.size as usize)
            && data_atom_realizes_slice(d, addr, slice, unique_addrs, &temp_sym_addr)
        {
            cands.insert(addr);
        }
        let Some(next) = addr.checked_add(step) else {
            break;
        };
        addr = next;
    }
    Some(cands)
}

fn finalize_atom_addresses(
    bundle: &AtomBundle,
    unit_map: &BTreeMap<&str, &ObjObject>,
    candidates: &BTreeMap<AtomIdIr, BTreeSet<u64>>,
    incoming_atom_refs: &BTreeSet<AtomIdIr>,
    required_exports: &[String],
) -> Result<(BTreeMap<AtomIdIr, u64>, Vec<AtomIdIr>)> {
    let req_set: BTreeSet<&str> = required_exports.iter().map(String::as_str).collect();
    let mut req_atoms: BTreeSet<AtomIdIr> = BTreeSet::new();
    for req in &req_set {
        let chosen_exp = bundle
            .exports
            .iter()
            .find(|e| {
                !e.weak
                    && export_matches_req(&e.name, req)
                    && candidates.get(&e.atom).is_some_and(|s| !s.is_empty())
            })
            .or_else(|| {
                bundle.exports.iter().find(|e| {
                    export_matches_req(&e.name, req)
                        && candidates.get(&e.atom).is_some_and(|s| !s.is_empty())
                })
            })
            .or_else(|| bundle.find_strong_export(req))
            .or_else(|| bundle.exports.iter().find(|e| export_matches_req(&e.name, req)));
        if let Some(exp) = chosen_exp {
            req_atoms.insert(exp.atom.clone());
        }
    }

    struct AtomPrio {
        id: AtomIdIr,
        debug_name: String,
        size: u64,
        is_code: bool,
        has_strong_global: bool,
        prio: (u8, u8, usize, String, usize),
    }

    let mut stripped_atoms: Vec<AtomIdIr> = Vec::new();
    let mut work: Vec<AtomPrio> = Vec::new();
    let code_ids: BTreeSet<AtomIdIr> = bundle.code.iter().map(|c| c.id.clone()).collect();
    let mut atom_sizes: BTreeMap<AtomIdIr, u64> = BTreeMap::new();
    let all_atoms = bundle
        .code
        .iter()
        .map(|c| (&c.id, &c.debug_name, c.bytes.len() as u64, true))
        .chain(
            bundle
                .data
                .iter()
                .map(|d| (&d.id, &d.debug_name, d.size, false)),
        );

    for (id, debug_name, size, is_code) in all_atoms {
        atom_sizes.insert(id.clone(), size);
        let cands = &candidates[id];
        if cands.is_empty() {
            stripped_atoms.push(id.clone());
            continue;
        }
        let obj_opt = unit_map.get(id.unit.as_str()).copied();
        let in_comdat = obj_opt.is_some_and(|obj| {
            obj.groups
                .iter()
                .any(|g| g.is_comdat && g.sections.contains(&id.idx))
        });
        let anchors = collect_section_symbol_anchors(id, obj_opt, bundle);
        let has_global = anchors.iter().any(|a| a.bind == SymBind::Global);
        let has_strong_global = !in_comdat && has_global;
        let has_weak_or_comdat =
            anchors.iter().any(|a| is_weak_bind(a.bind)) || (in_comdat && has_global);
        let tier = if has_strong_global {
            0
        } else if incoming_atom_refs.contains(id) {
            1
        } else if has_weak_or_comdat {
            2
        } else if !anchors.is_empty() {
            3
        } else {
            4
        };
        let req_rank = u8::from(!req_atoms.contains(id));
        work.push(AtomPrio {
            id: id.clone(),
            debug_name: debug_name.clone(),
            size,
            is_code,
            has_strong_global,
            prio: (req_rank, tier, cands.len(), id.unit.clone(), id.idx),
        });
    }
    work.sort_by(|a, b| a.prio.cmp(&b.prio));

    let shareable_rodata: BTreeSet<AtomIdIr> = bundle
        .data
        .iter()
        .filter(|d| d.kind == DataKindIr::Rodata && d.relocs.is_empty())
        .map(|d| d.id.clone())
        .collect();
    let mut atom_outgoing_refs: BTreeMap<AtomIdIr, Vec<AtomIdIr>> = BTreeMap::new();
    for c in &bundle.code {
        if !candidates[&c.id].is_empty() {
            let outs: Vec<AtomIdIr> = c
                .relocs
                .iter()
                .filter_map(|r| match &r.target {
                    TargetRefIr::Atom { id, .. } => Some(id.clone()),
                    TargetRefIr::Sym { .. } => None,
                })
                .collect();
            if !outs.is_empty() {
                atom_outgoing_refs.insert(c.id.clone(), outs);
            }
        }
    }
    for d in &bundle.data {
        if !candidates[&d.id].is_empty() {
            let outs: Vec<AtomIdIr> = d
                .relocs
                .iter()
                .filter_map(|r| match &r.target {
                    TargetRefIr::Atom { id, .. } => Some(id.clone()),
                    TargetRefIr::Sym { .. } => None,
                })
                .collect();
            if !outs.is_empty() {
                atom_outgoing_refs.insert(d.id.clone(), outs);
            }
        }
    }
    let mut remaining_work_ids: BTreeSet<AtomIdIr> = work.iter().map(|w| w.id.clone()).collect();
    let mut placed_incoming_refs: BTreeSet<AtomIdIr> = BTreeSet::new();
    let mut atom_addr: BTreeMap<AtomIdIr, u64> = BTreeMap::new();
    let mut claimed_exclusive: Vec<(u64, u64, bool)> = Vec::new();
    let mut claimed_rodata: Vec<(u64, u64)> = Vec::new();
    for item in work {
        remaining_work_ids.remove(&item.id);
        let is_live_referenced = req_atoms.contains(&item.id)
            || placed_incoming_refs.contains(&item.id)
            || remaining_work_ids.iter().any(|u| {
                atom_outgoing_refs
                    .get(u)
                    .is_some_and(|outs| outs.contains(&item.id))
            });
        let is_ro_shareable = shareable_rodata.contains(&item.id);
        let non_excl: Vec<u64> = candidates[&item.id]
            .iter()
            .copied()
            .filter(|&addr| {
                if item.size == 0 {
                    true
                } else {
                    let end = addr.saturating_add(item.size);
                    claimed_exclusive
                        .iter()
                        .all(|&(s, e, _)| end <= s || e <= addr)
                }
            })
            .collect();
        let disjoint: Vec<u64> = non_excl
            .iter()
            .copied()
            .filter(|&addr| {
                if item.size == 0 {
                    true
                } else {
                    let end = addr.saturating_add(item.size);
                    claimed_rodata.iter().all(|&(s, e)| end <= s || e <= addr)
                }
            })
            .collect();
        let exact_twins: Vec<u64> = if disjoint.is_empty()
            && !is_ro_shareable
            && item.size > 0
            && is_live_referenced
        {
            candidates[&item.id]
                .iter()
                .copied()
                .filter(|&addr| {
                    let end = addr.saturating_add(item.size);
                    claimed_exclusive
                        .iter()
                        .any(|&(s, e, k)| s == addr && e == end && k == item.is_code)
                })
                .collect()
        } else {
            Vec::new()
        };
        let mut is_exact_twin = false;
        let chosen = if disjoint.len() == 1 {
            Some(disjoint[0])
        } else if !disjoint.is_empty() {
            if is_live_referenced || item.has_strong_global {
                bail!(
                    "ambiguous ELF placement for atom `{}` (`{}` #{}) with {} candidates: {:x?}",
                    item.debug_name,
                    item.id.unit,
                    item.id.idx,
                    disjoint.len(),
                    disjoint
                );
            }
            None
        } else if is_ro_shareable && non_excl.len() == 1 {
            Some(non_excl[0])
        } else if is_ro_shareable && non_excl.len() > 1 {
            if is_live_referenced {
                bail!(
                    "ambiguous shared `.rodata` ELF placement for atom `{}` (`{}` #{}) with {} candidates: {:x?}",
                    item.debug_name,
                    item.id.unit,
                    item.id.idx,
                    non_excl.len(),
                    non_excl
                );
            }
            None
        } else if exact_twins.len() == 1 {
            is_exact_twin = true;
            Some(exact_twins[0])
        } else {
            None
        };
        match chosen {
            None => stripped_atoms.push(item.id),
            Some(addr) => {
                if let Some(outs) = atom_outgoing_refs.get(&item.id) {
                    placed_incoming_refs.extend(outs.iter().cloned());
                }
                atom_addr.insert(item.id, addr);
                if item.size > 0 && !is_exact_twin {
                    let end = addr.saturating_add(item.size);
                    if is_ro_shareable {
                        claimed_rodata.push((addr, end));
                    } else {
                        claimed_exclusive.push((addr, end, item.is_code));
                    }
                }
            }
        }
    }

    // Close `atom_addr` transitively over `TargetRefIr::Atom` edges from placed atoms so COMDAT
    // companions whose callers were placed later in `work` also receive their exact-twin addresses.
    let mut bfs: Vec<AtomIdIr> = atom_addr.keys().cloned().collect();
    while let Some(src_id) = bfs.pop() {
        let Some(outs) = atom_outgoing_refs.get(&src_id) else {
            continue;
        };
        for dst_id in outs {
            if atom_addr.contains_key(dst_id) {
                continue;
            }
            let Some(cands) = candidates.get(dst_id) else {
                continue;
            };
            let size = atom_sizes.get(dst_id).copied().unwrap_or(0);
            let is_code = code_ids.contains(dst_id);
            let is_ro_shareable = shareable_rodata.contains(dst_id);
            let matching: Vec<u64> = if cands.len() == 1 {
                vec![*cands.iter().next().unwrap()]
            } else if is_ro_shareable {
                cands
                    .iter()
                    .copied()
                    .filter(|&addr| {
                        size == 0 || {
                            let end = addr.saturating_add(size);
                            claimed_exclusive.iter().all(|&(s, e, _)| end <= s || e <= addr)
                        }
                    })
                    .collect()
            } else {
                cands
                    .iter()
                    .copied()
                    .filter(|&addr| {
                        let end = addr.saturating_add(size);
                        claimed_exclusive
                            .iter()
                            .any(|&(s, e, k)| s == addr && e == end && k == is_code)
                    })
                    .collect()
            };
            if matching.len() == 1 {
                atom_addr.insert(dst_id.clone(), matching[0]);
                bfs.push(dst_id.clone());
            }
        }
    }
    stripped_atoms.retain(|id| !atom_addr.contains_key(id));
    stripped_atoms.sort();
    stripped_atoms.dedup();
    Ok((atom_addr, stripped_atoms))
}

fn mark_disjoint_rodata_static_entries(placed_atoms: &mut [ElfAtomWitness]) {
    let mut fixed: Vec<(u64, u64)> = Vec::new();
    for aw in placed_atoms.iter_mut() {
        if aw.size > 0 && !matches!(aw.slice_kind, ElfAtomSliceKind::RoDataPhdrSlice { .. }) {
            let s = aw.vaddr;
            let e = s.saturating_add(aw.size);
            if fixed.iter().all(|&(fs, fe)| e <= fs || fe <= s) {
                aw.in_static_entries = true;
                fixed.push((s, e));
            } else {
                aw.in_static_entries = false;
            }
        }
    }
    let mut ro_indices: Vec<usize> = placed_atoms
        .iter()
        .enumerate()
        .filter(|(_, aw)| {
            aw.size > 0 && matches!(aw.slice_kind, ElfAtomSliceKind::RoDataPhdrSlice { .. })
        })
        .map(|(i, _)| i)
        .collect();
    ro_indices.sort_by(|&a, &b| {
        let aa = &placed_atoms[a];
        let bb = &placed_atoms[b];
        bb.size
            .cmp(&aa.size)
            .then_with(|| aa.vaddr.cmp(&bb.vaddr))
            .then_with(|| aa.id.cmp(&bb.id))
    });
    for idx in ro_indices {
        let s = placed_atoms[idx].vaddr;
        let e = s.saturating_add(placed_atoms[idx].size);
        if fixed.iter().all(|&(fs, fe)| e <= fs || fe <= s) {
            placed_atoms[idx].in_static_entries = true;
            fixed.push((s, e));
        } else {
            placed_atoms[idx].in_static_entries = false;
        }
    }
}

fn extract_pt_tls_init_witness(
    parsed: &ParsedStaticElf<'_>,
    phdr_mapped_ro: bool,
    phdr_len: u64,
    placed_atoms: &[ElfAtomWitness],
    got_slots: &[ElfGotWitness],
) -> Option<ElfTlsInitWitness> {
    let tls = parsed.pt_tls?;
    if tls.p_filesz == 0 {
        return None;
    }
    let tls_end = tls.p_vaddr.checked_add(tls.p_filesz)?;
    if tls_end > 0x0000_7000_0000_0000 {
        return None;
    }
    let seg = parsed.segs.iter().find(|seg| {
        let ro_ok = (seg.p_flags & 4) == 4 && (seg.p_flags & 2) == 0;
        let rw_ok = (seg.p_flags & 6) == 6 && (seg.p_flags & 1) == 0;
        (ro_ok || rw_ok)
            && seg.p_memsz > 0
            && seg.p_vaddr <= tls.p_vaddr
            && (tls.p_vaddr - seg.p_vaddr).saturating_add(tls.p_filesz) <= seg.p_filesz
            && seg.p_filesz <= seg.p_memsz
            && tls.p_offset == seg.p_offset.saturating_add(tls.p_vaddr - seg.p_vaddr)
    })?;
    let overlaps_phdr = phdr_mapped_ro && {
        let phdr_end = parsed.phdr_vaddr.saturating_add(phdr_len);
        !(tls_end <= parsed.phdr_vaddr || phdr_end <= tls.p_vaddr)
    };
    let overlaps_atom = placed_atoms
        .iter()
        .filter(|aw| aw.size > 0 && aw.in_static_entries)
        .any(|aw| !(tls_end <= aw.vaddr || aw.vaddr.saturating_add(aw.size) <= tls.p_vaddr));
    let overlaps_got = got_slots
        .iter()
        .any(|gw| !(tls_end <= gw.vaddr || gw.vaddr.saturating_add(8) <= tls.p_vaddr));
    if overlaps_phdr || overlaps_atom || overlaps_got {
        return None;
    }
    let start = tls.p_offset as usize;
    let end = start + (tls.p_filesz as usize);
    Some(ElfTlsInitWitness {
        vaddr: tls.p_vaddr,
        file_off: tls.p_offset,
        size: tls.p_filesz,
        is_rw: (seg.p_flags & elf::PF_W) != 0,
        slice_bytes: parsed.bytes[start..end].to_vec(),
    })
}

fn extract_unwind_slice_witnesses(
    parsed: &ParsedStaticElf<'_>,
    placed_atoms: &[ElfAtomWitness],
    got_slots: &[ElfGotWitness],
    pt_tls_init: Option<&ElfTlsInitWitness>,
) -> Result<Vec<ElfRawRoSliceWitness>> {
    const SPECS: &[(&str, &str, &str)] = &[
        (".eh_frame_hdr", "EhFrameHdr", "eh_frame_hdr"),
        (".eh_frame", "EhFrame", "eh_frame"),
        (".gcc_except_table", "GccExceptTable", "gcc_except_table"),
    ];
    let mut out = Vec::new();
    for &(sec_name, lean_stem, thm_stem) in SPECS {
        let Some(&(vaddr, size)) = parsed.sec_ranges.get(sec_name) else {
            continue;
        };
        if size == 0 {
            continue;
        }
        let end = vaddr
            .checked_add(size)
            .ok_or_else(|| anyhow::anyhow!("unwind section `{sec_name}` vaddr overflow"))?;
        if end > 0x0000_7000_0000_0000 {
            bail!("unwind section `{sec_name}` [0x{vaddr:x}, 0x{end:x}) exceeds user VA ceiling");
        }
        let seg = parsed
            .segs
            .iter()
            .find(|seg| {
                (seg.p_flags & 4) == 4
                    && (seg.p_flags & 2) == 0
                    && seg.p_memsz > 0
                    && seg.p_vaddr <= vaddr
                    && (vaddr - seg.p_vaddr).saturating_add(size) <= seg.p_filesz
                    && seg.p_filesz <= seg.p_memsz
            })
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "unwind section `{sec_name}` [0x{vaddr:x}, 0x{end:x}) is not mapped inside a read-only PT_LOAD segment"
                )
            })?;
        let file_off = seg.p_offset + (vaddr - seg.p_vaddr);
        let start = usize::try_from(file_off)
            .map_err(|_| anyhow::anyhow!("unwind section `{sec_name}` file offset overflow"))?;
        let slice_end = start
            .checked_add(
                usize::try_from(size)
                    .map_err(|_| anyhow::anyhow!("section size overflow"))?,
            )
            .ok_or_else(|| anyhow::anyhow!("unwind section `{sec_name}` file range overflow"))?;
        if slice_end > parsed.bytes.len() {
            bail!("unwind section `{sec_name}` extends past end of ELF file");
        }
        out.push(ElfRawRoSliceWitness {
            lean_stem: lean_stem.to_string(),
            thm_stem: thm_stem.to_string(),
            section_name: sec_name.to_string(),
            vaddr,
            file_off,
            size,
            is_rw: false,
            slice_bytes: parsed.bytes[start..slice_end].to_vec(),
        });
    }
    // Also carve any uncovered file-backed `.data` sub-intervals (e.g. anonymous indirect
    // `DW_EH_PE_indirect` pointer slots emitted by clang/lld for `.gcc_except_table` / `.eh_frame`
    // without a user symbol) as `.rawRelroSlice` so `elab_static_carve` freezes them into
    // persistent read-only `ptsTo ... .discarded` memory.
    if let Some(&(data_vaddr, data_size)) = parsed.sec_ranges.get(".data")
        && data_size > 0
        && let Some(data_end) = data_vaddr.checked_add(data_size)
        && data_end <= 0x0000_7000_0000_0000
    {
        let mut claimed: Vec<(u64, u64)> = Vec::new();
        for aw in placed_atoms {
            if aw.size > 0 && aw.in_static_entries {
                let s = aw.vaddr.max(data_vaddr);
                let e = aw.vaddr.saturating_add(aw.size).min(data_end);
                if s < e {
                    claimed.push((s, e));
                }
            }
        }
        for gw in got_slots {
            let s = gw.vaddr.max(data_vaddr);
            let e = gw.vaddr.saturating_add(8).min(data_end);
            if s < e {
                claimed.push((s, e));
            }
        }
        if let Some(tls) = pt_tls_init
            && tls.size > 0
        {
            let s = tls.vaddr.max(data_vaddr);
            let e = tls.vaddr.saturating_add(tls.size).min(data_end);
            if s < e {
                claimed.push((s, e));
            }
        }
        claimed.sort_unstable();
        let mut cursor = data_vaddr;
        let mut gaps: Vec<(u64, u64)> = Vec::new();
        for (s, e) in claimed {
            if cursor < s {
                gaps.push((cursor, s));
            }
            if e > cursor {
                cursor = e;
            }
        }
        if cursor < data_end {
            gaps.push((cursor, data_end));
        }
        for (idx, (gap_start, gap_end)) in gaps.into_iter().enumerate() {
            let gap_size = gap_end - gap_start;
            let Some(seg) = parsed.segs.iter().find(|seg| {
                (seg.p_flags & 6) == 6
                    && (seg.p_flags & 1) == 0
                    && seg.p_memsz > 0
                    && seg.p_vaddr <= gap_start
                    && (gap_start - seg.p_vaddr).saturating_add(gap_size) <= seg.p_filesz
                    && seg.p_filesz <= seg.p_memsz
            }) else {
                continue;
            };
            let file_off = seg.p_offset + (gap_start - seg.p_vaddr);
            let start = usize::try_from(file_off)
                .map_err(|_| anyhow::anyhow!("unwind .data slot file offset overflow"))?;
            let slice_end = start
                .checked_add(
                    usize::try_from(gap_size)
                        .map_err(|_| anyhow::anyhow!("unwind .data slot size overflow"))?,
                )
                .ok_or_else(|| anyhow::anyhow!("unwind .data slot file range overflow"))?;
            if slice_end > parsed.bytes.len() {
                bail!("unwind .data slot [0x{gap_start:x}, 0x{gap_end:x}) extends past end of ELF");
            }
            out.push(ElfRawRoSliceWitness {
                lean_stem: format!("UnwindDataSlot{idx}"),
                thm_stem: format!("unwind_data_slot_{idx}"),
                section_name: format!(".data[0x{gap_start:x}..0x{gap_end:x})"),
                vaddr: gap_start,
                file_off,
                size: gap_size,
                is_rw: true,
                slice_bytes: parsed.bytes[start..slice_end].to_vec(),
            });
        }
    }
    Ok(out)
}

fn verify_disjoint_static_intervals(
    phdr_mapped_ro: bool,
    phdr_vaddr: u64,
    phdr_len: u64,
    placed_atoms: &[ElfAtomWitness],
    got_slots: &[ElfGotWitness],
    pt_tls_init: Option<&ElfTlsInitWitness>,
    unwind_slices: &[ElfRawRoSliceWitness],
) -> Result<()> {
    let mut intervals: Vec<(u64, u64, String)> = Vec::new();
    if phdr_mapped_ro && phdr_len > 0 {
        intervals.push((phdr_vaddr, phdr_vaddr.saturating_add(phdr_len), "PT_PHDR".into()));
    }
    if let Some(tls) = pt_tls_init
        && tls.size > 0
    {
        intervals.push((tls.vaddr, tls.vaddr.saturating_add(tls.size), "PT_TLS(.tdata)".into()));
    }
    for uw in unwind_slices {
        if uw.size > 0 {
            intervals.push((
                uw.vaddr,
                uw.vaddr.saturating_add(uw.size),
                format!("unwind section `{}`", uw.section_name),
            ));
        }
    }
    for aw in placed_atoms {
        if aw.size > 0 && aw.in_static_entries {
            intervals.push((
                aw.vaddr,
                aw.vaddr.saturating_add(aw.size),
                format!("atom `{}` ({}#{})", aw.ident, aw.id.unit, aw.id.idx),
            ));
        }
    }
    for (gi, gw) in got_slots.iter().enumerate() {
        intervals.push((gw.vaddr, gw.vaddr.saturating_add(8), format!("GOT slot #{gi}")));
    }
    intervals.sort_by_key(|(s, e, _)| (*s, *e));
    for pair in intervals.windows(2) {
        let (s0, e0, l0) = &pair[0];
        let (s1, e1, l1) = &pair[1];
        if *e0 > *s1 {
            bail!(
                "overlapping static placement intervals: {l0} [0x{s0:x}, 0x{e0:x}) overlaps {l1} [0x{s1:x}, 0x{e1:x})"
            );
        }
    }
    Ok(())
}

fn byte_code_at(key: &[u8], pos: usize) -> usize {
    if pos < key.len() {
        usize::from(key[pos]) + 1
    } else {
        0
    }
}

fn advance_u8_expr(p: &str, cur_var: &str, mut delta: usize) -> String {
    let mut expr = cur_var.to_string();
    while delta >= 16 {
        expr = format!("_{p}_pl_d16 ({expr})");
        delta -= 16;
    }
    while delta >= 4 {
        expr = format!("_{p}_pl_d4 ({expr})");
        delta -= 4;
    }
    for _ in 0..delta {
        expr = format!("({expr}).tail");
    }
    expr
}

fn render_nat_bst<T, F>(
    out: &mut String,
    var_name: &str,
    items: &[(u64, T)],
    default_expr: &str,
    indent: usize,
    render_leaf: &mut F,
) where
    F: FnMut(&mut String, &T, usize),
{
    let pad = " ".repeat(indent);
    match items {
        [] => {
            let _ = writeln!(out, "{pad}{default_expr}");
        }
        [(k, val)] => {
            let _ = writeln!(out, "{pad}bif Nat.beq {var_name} {k} then");
            render_leaf(out, val, indent + 2);
            let _ = writeln!(out, "{pad}else {default_expr}");
        }
        _ => {
            let mid = (items.len() - 1) / 2;
            let pivot = items[mid].0;
            let _ = writeln!(out, "{pad}bif Nat.ble {var_name} {pivot} then");
            render_nat_bst(out, var_name, &items[..=mid], default_expr, indent + 2, render_leaf);
            let _ = writeln!(out, "{pad}else");
            render_nat_bst(out, var_name, &items[mid + 1..], default_expr, indent + 2, render_leaf);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn render_byte_trie(
    out: &mut String,
    p: &str,
    entries: &[(&[u8], Option<&str>)],
    default_expr: &str,
    exact_leaf: bool,
    cur_var: &str,
    cur_off: usize,
    depth: usize,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if entries.iter().all(|(_, v)| v.is_none()) {
        let _ = writeln!(out, "{pad}{default_expr}");
        return;
    }
    if let [(key, Some(val))] = entries {
        let rem = if cur_off <= key.len() { &key[cur_off..] } else { &[] };
        if exact_leaf || rem.len() <= 8 {
            let bytes_lit = rem
                .iter()
                .map(|b| b.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                out,
                "{pad}bif _{p}_pl_eqBytes {cur_var} [{bytes_lit}] then {val} else {default_expr}"
            );
        } else {
            let c0 = usize::from(rem[0]) + 1;
            let c1 = usize::from(rem[1]) + 1;
            let _ = writeln!(
                out,
                "{pad}bif Nat.beq (_{p}_pl_hcode {cur_var}) {c0} && Nat.beq (_{p}_pl_hcode {cur_var}.tail) {c1} then {val} else {default_expr}"
            );
        }
        return;
    }
    let mut pos = cur_off;
    loop {
        let c0 = byte_code_at(entries[0].0, pos);
        if entries[1..].iter().any(|(k, _)| byte_code_at(k, pos) != c0) {
            break;
        }
        pos += 1;
    }
    let delta = pos - cur_off;
    let mut by_code: BTreeMap<usize, Vec<(&[u8], Option<&str>)>> = BTreeMap::new();
    for &(k, v) in entries {
        by_code.entry(byte_code_at(k, pos)).or_default().push((k, v));
    }
    let buckets: Vec<(usize, Vec<(&[u8], Option<&str>)>)> = by_code.into_iter().collect();
    if delta == 0 {
        let c_var = format!("_c{depth}");
        let _ = writeln!(out, "{pad}_{p}_pl_withNat (_{p}_pl_hcode {cur_var}) fun {c_var} =>");
        render_code_bst(
            out, p, &buckets, default_expr, exact_leaf, cur_var, &c_var, pos, depth, indent,
        );
    } else if exact_leaf {
        let pfx_end = pos.min(entries[0].0.len());
        let pfx_lit = entries[0].0[cur_off..pfx_end]
            .iter()
            .map(|b| b.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let bs_var = format!("_bs{depth}");
        let c_var = format!("_c{depth}");
        let inner_pad = " ".repeat(indent + 2);
        let _ = writeln!(
            out,
            "{pad}_{p}_pl_matchPfx {cur_var} [{pfx_lit}] (fun {bs_var} =>"
        );
        let _ = writeln!(
            out,
            "{inner_pad}_{p}_pl_withNat (_{p}_pl_hcode {bs_var}) fun {c_var} =>"
        );
        render_code_bst(
            out, p, &buckets, default_expr, exact_leaf, &bs_var, &c_var, pos, depth, indent + 2,
        );
        let _ = writeln!(out, "{pad}) {default_expr}");
    } else {
        let adv = advance_u8_expr(p, cur_var, delta);
        let bs_var = format!("_bs{depth}");
        let c_var = format!("_c{depth}");
        let _ = writeln!(out, "{pad}_{p}_pl_withU8 ({adv}) fun {bs_var} =>");
        let _ = writeln!(out, "{pad}_{p}_pl_withNat (_{p}_pl_hcode {bs_var}) fun {c_var} =>");
        render_code_bst(
            out, p, &buckets, default_expr, exact_leaf, &bs_var, &c_var, pos, depth, indent,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn render_code_bst(
    out: &mut String,
    p: &str,
    buckets: &[(usize, Vec<(&[u8], Option<&str>)>)],
    default_expr: &str,
    exact_leaf: bool,
    bs_var: &str,
    c_var: &str,
    pos: usize,
    depth: usize,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if buckets.iter().all(|(_, sub)| sub.iter().all(|(_, v)| v.is_none())) {
        let _ = writeln!(out, "{pad}{default_expr}");
        return;
    }
    match buckets {
        [] => {
            let _ = writeln!(out, "{pad}{default_expr}");
        }
        [(code, sub)] => {
            if *code == 0 {
                if let Some((_, Some(val))) = sub.first() {
                    let _ = writeln!(out, "{pad}bif Nat.beq {c_var} 0 then {val} else {default_expr}");
                } else {
                    let _ = writeln!(out, "{pad}{default_expr}");
                }
            } else {
                let bt_var = format!("_bt{depth}");
                let _ = writeln!(out, "{pad}bif Nat.beq {c_var} {code} then");
                let _ = writeln!(out, "{pad}  _{p}_pl_withU8 {bs_var}.tail fun {bt_var} =>");
                render_byte_trie(
                    out, p, sub, default_expr, exact_leaf, &bt_var, pos + 1, depth + 1, indent + 2,
                );
                let _ = writeln!(out, "{pad}else {default_expr}");
            }
        }
        _ => {
            let mid = (buckets.len() - 1) / 2;
            let pivot = buckets[mid].0;
            let _ = writeln!(out, "{pad}bif Nat.ble {c_var} {pivot} then");
            render_code_bst(
                out, p, &buckets[..=mid], default_expr, exact_leaf, bs_var, c_var, pos, depth, indent + 2,
            );
            let _ = writeln!(out, "{pad}else");
            render_code_bst(
                out, p, &buckets[mid + 1..], default_expr, exact_leaf, bs_var, c_var, pos, depth, indent + 2,
            );
        }
    }
}

fn render_atom_addr_field(
    out: &mut String,
    p: &str,
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    _id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    if atom_addr.is_empty() {
        out.push_str("  atomAddr _ := 0#64\n");
        return;
    }
    let mut by_idx: BTreeMap<u64, BTreeMap<&[u8], Option<String>>> = BTreeMap::new();
    for (id, &addr) in atom_addr {
        by_idx
            .entry(id.idx as u64)
            .or_default()
            .insert(id.unit.as_bytes(), Some(format!("0x{addr:x}#64")));
    }
    let idx_items: Vec<(u64, BTreeMap<&[u8], Option<String>>)> = by_idx.into_iter().collect();
    out.push_str("  atomAddr id :=\n");
    let _ = writeln!(out, "    _{p}_pl_withNat id.idx fun _idx =>");
    render_nat_bst(out, "_idx", &idx_items, "0#64", 4, &mut |out, unit_map, ind| {
        let pad = " ".repeat(ind);
        let _ = writeln!(out, "{pad}_{p}_pl_withU8 id.unit.toByteArray.data.toList fun _u0 =>");
        let entries: Vec<(&[u8], Option<&str>)> = unit_map
            .iter()
            .map(|(&k, v)| (k, v.as_deref()))
            .collect();
        render_byte_trie(out, p, &entries, "0#64", true, "_u0", 0, 0, ind);
    });
}

fn render_sym_addr_field(
    out: &mut String,
    p: &str,
    sym_addr: &BTreeMap<String, u64>,
    undef_weak: &BTreeSet<String>,
) {
    if sym_addr.is_empty() {
        out.push_str("  symAddr _ := 0#64\n");
        return;
    }
    let mut map: BTreeMap<&[u8], Option<String>> = BTreeMap::new();
    for w in undef_weak {
        map.insert(w.as_bytes(), None);
    }
    for (name, &addr) in sym_addr {
        map.insert(name.as_bytes(), Some(format!("0x{addr:x}#64")));
    }
    let entries: Vec<(&[u8], Option<&str>)> =
        map.iter().map(|(&k, v)| (k, v.as_deref())).collect();
    out.push_str("  symAddr name :=\n");
    let _ = writeln!(out, "    _{p}_pl_withU8 name.toByteArray.data.toList fun _s0 =>");
    render_byte_trie(out, p, &entries, "0#64", false, "_s0", 0, 0, 4);
}

fn render_undef_weak_field(out: &mut String, p: &str, undef_weak: &BTreeSet<String>) {
    out.push_str("  undefWeak name :=\n");
    let _ = writeln!(out, "    _{p}_pl_withU8 name.toByteArray.data.toList fun _w0 =>");
    let entries: Vec<(&[u8], Option<&str>)> = undef_weak
        .iter()
        .map(|s| (s.as_bytes(), Some("true")))
        .collect();
    render_byte_trie(out, p, &entries, "false", true, "_w0", 0, 0, 4);
}

fn render_got_slot_field(
    out: &mut String,
    p: &str,
    got_slot: &BTreeMap<TargetRefIr, u64>,
    _id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    let mut atom_by_off: BTreeMap<u64, BTreeMap<u64, BTreeMap<&[u8], Option<String>>>> =
        BTreeMap::new();
    let mut sym_weak_true: BTreeMap<&[u8], Option<String>> = BTreeMap::new();
    let mut sym_weak_false: BTreeMap<&[u8], Option<String>> = BTreeMap::new();
    for (t, &addr) in got_slot {
        let val = format!("0x{addr:x}#64");
        match t {
            TargetRefIr::Atom { id, sec_off } => {
                atom_by_off
                    .entry(*sec_off)
                    .or_default()
                    .entry(id.idx as u64)
                    .or_default()
                    .insert(id.unit.as_bytes(), Some(val));
            }
            TargetRefIr::Sym { name, weak } => {
                if *weak {
                    sym_weak_true.insert(name.as_bytes(), Some(val));
                } else {
                    sym_weak_false.insert(name.as_bytes(), Some(val));
                }
            }
        }
    }

    out.push_str("  gotSlot t :=\n");
    out.push_str("    match t with\n");
    if atom_by_off.is_empty() {
        out.push_str("    | .atom _ _ => 0#64\n");
    } else {
        let off_items: Vec<(u64, BTreeMap<u64, BTreeMap<&[u8], Option<String>>>)> =
            atom_by_off.into_iter().collect();
        out.push_str("    | .atom id secOff =>\n");
        let _ = writeln!(out, "      _{p}_pl_withNat secOff fun _soff =>");
        render_nat_bst(out, "_soff", &off_items, "0#64", 6, &mut |out, idx_map, ind| {
            let pad = " ".repeat(ind);
            let idx_items: Vec<(u64, BTreeMap<&[u8], Option<String>>)> =
                idx_map.iter().map(|(&k, v)| (k, v.clone())).collect();
            let _ = writeln!(out, "{pad}_{p}_pl_withNat id.idx fun _idx =>");
            render_nat_bst(out, "_idx", &idx_items, "0#64", ind, &mut |out, unit_map, uind| {
                let upad = " ".repeat(uind);
                let _ = writeln!(out, "{upad}_{p}_pl_withU8 id.unit.toByteArray.data.toList fun _gu0 =>");
                let entries: Vec<(&[u8], Option<&str>)> =
                    unit_map.iter().map(|(&k, v)| (k, v.as_deref())).collect();
                render_byte_trie(out, p, &entries, "0#64", true, "_gu0", 0, 0, uind);
            });
        });
    }
    if sym_weak_true.is_empty() && sym_weak_false.is_empty() {
        out.push_str("    | .sym _ _ => 0#64\n");
    } else if sym_weak_true.is_empty() {
        out.push_str("    | .sym name weak =>\n");
        out.push_str("      bif weak then 0#64\n      else\n");
        let _ = writeln!(out, "        _{p}_pl_withU8 name.toByteArray.data.toList fun _gs0 =>");
        let entries: Vec<(&[u8], Option<&str>)> = sym_weak_false
            .iter()
            .map(|(&k, v)| (k, v.as_deref()))
            .collect();
        render_byte_trie(out, p, &entries, "0#64", true, "_gs0", 0, 0, 8);
    } else if sym_weak_false.is_empty() {
        out.push_str("    | .sym name weak =>\n");
        out.push_str("      bif weak then\n");
        let _ = writeln!(out, "        _{p}_pl_withU8 name.toByteArray.data.toList fun _gs0 =>");
        let entries: Vec<(&[u8], Option<&str>)> = sym_weak_true
            .iter()
            .map(|(&k, v)| (k, v.as_deref()))
            .collect();
        render_byte_trie(out, p, &entries, "0#64", true, "_gs0", 0, 0, 8);
        out.push_str("      else 0#64\n");
    } else {
        out.push_str("    | .sym name weak =>\n");
        let _ = writeln!(out, "      _{p}_pl_withU8 name.toByteArray.data.toList fun _gs0 =>");
        out.push_str("      bif weak then\n");
        let wt_entries: Vec<(&[u8], Option<&str>)> = sym_weak_true
            .iter()
            .map(|(&k, v)| (k, v.as_deref()))
            .collect();
        render_byte_trie(out, p, &wt_entries, "0#64", true, "_gs0", 0, 0, 8);
        out.push_str("      else\n");
        let wf_entries: Vec<(&[u8], Option<&str>)> = sym_weak_false
            .iter()
            .map(|(&k, v)| (k, v.as_deref()))
            .collect();
        render_byte_trie(out, p, &wf_entries, "0#64", true, "_gs0", 0, 0, 8);
    }
}

fn render_veneer_at_field(
    out: &mut String,
    p: &str,
    veneer_at: &BTreeMap<(AtomIdIr, u64), u64>,
    _id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    let mut by_off: BTreeMap<u64, BTreeMap<u64, BTreeMap<&[u8], Option<String>>>> = BTreeMap::new();
    for ((id, off), &vaddr) in veneer_at {
        by_off
            .entry(*off)
            .or_default()
            .entry(id.idx as u64)
            .or_default()
            .insert(id.unit.as_bytes(), Some(format!("some 0x{vaddr:x}#64")));
    }
    let off_items: Vec<(u64, BTreeMap<u64, BTreeMap<&[u8], Option<String>>>)> =
        by_off.into_iter().collect();
    out.push_str("  veneerAt id off :=\n");
    let _ = writeln!(out, "    _{p}_pl_withNat off fun _voff =>");
    render_nat_bst(out, "_voff", &off_items, "none", 4, &mut |out, idx_map, ind| {
        let pad = " ".repeat(ind);
        let idx_items: Vec<(u64, BTreeMap<&[u8], Option<String>>)> =
            idx_map.iter().map(|(&k, v)| (k, v.clone())).collect();
        let _ = writeln!(out, "{pad}_{p}_pl_withNat id.idx fun _idx =>");
        render_nat_bst(out, "_idx", &idx_items, "none", ind, &mut |out, unit_map, uind| {
            let upad = " ".repeat(uind);
            let _ = writeln!(out, "{upad}_{p}_pl_withU8 id.unit.toByteArray.data.toList fun _vu0 =>");
            let entries: Vec<(&[u8], Option<&str>)> =
                unit_map.iter().map(|(&k, v)| (k, v.as_deref())).collect();
            render_byte_trie(out, p, &entries, "none", true, "_vu0", 0, 0, uind);
        });
    });
}
