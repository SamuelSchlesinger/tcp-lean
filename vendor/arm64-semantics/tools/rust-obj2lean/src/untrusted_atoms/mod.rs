// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Fine-Grained `AtomSep.ObjLink` Atom Extractor and ELF64 Placement Emitter
//! (`untrusted_atoms`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — emits untrusted Lean 4 `AtomSep.ObjLink`
//!   declarations and `PT_LOAD` slice realization witnesses checked by the Lean kernel).
//! - **Purpose:**
//!   1. Extracts individual per-section [`CodeAtomIr`] (`.text.*`) and [`DataAtomIr`]
//!      (`.rodata.*`, `.data.rel.ro.*`, `.data.*`, `.bss.*`) atoms plus [`ExportDefIr`] bindings
//!      from [`crate::trusted_common::ObjObject`] records, keyed by collision-free
//!      [`AtomIdIr`] `(unit, idx)`.
//!   2. Emits standalone `@[expose] def` Lean declarations for each atom and export (never
//!      monolithic whole-`.o` blobs), using inline byte literals for small atoms and `include_bytes%`
//!      over a companion `.bin` sidecar for larger slices.
//!   3. Matches surviving atoms in a linked static AArch64 ELF64 executable (supporting
//!      `--gc-sections` dead-atom stripping, `STB_LOCAL` / duplicate symbol names, branch veneers,
//!      GOT slots, linker relaxations, and scattered `.bss` globals) and emits a
//!      `AtomSep.ObjLink.LinkPlacement` witness together with `O(|atom|)` `PT_LOAD` slice theorems.

pub mod aarch64_reloc;
pub mod cxx_demangle;
pub mod elf_placement;
pub mod emit;
pub mod extract;

#[cfg(test)]
mod tests;

use std::collections::BTreeSet;

use crate::trusted_common::RelocKind;

pub use cxx_demangle::{
    demangle_cpp_full, demangle_cpp_short, display_cpp_or_raw, is_itanium_cpp_symbol,
};

pub use elf_placement::{
    ElfAtomSliceKind, ElfAtomWitness, ElfPlacementOptions, ElfPlacementWitness,
    ElfRawRoSliceWitness, ElfTlsInitWitness, SplitElfPlacementEmission, emit_base_placement_module,
    emit_elf_placement_module, emit_elf_placement_module_with_base,
    emit_split_elf_placement_modules, match_elf_placement, match_elf_placement_with_opts,
};
pub use emit::{AtomsEmission, EmitAtomsOptions, emit_atoms_module};
pub use extract::{ExtractOptions, extract_atoms, extract_atoms_from_objects};

/// Collision-free section atom identifier (`AtomSep.ObjLink.AtomId`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AtomIdIr {
    pub unit: String,
    pub idx: usize,
}

/// Relocation target (`AtomSep.ObjLink.TargetRef`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetRefIr {
    Atom { id: AtomIdIr, sec_off: u64 },
    Sym { name: String, weak: bool },
}

/// Single ELF64 `Rela` relocation site inside an atom (`AtomSep.ObjLink.RelocSite`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelocSiteIr {
    pub offset: u64,
    pub kind: RelocKind,
    pub target: TargetRefIr,
    pub addend: i64,
}

/// Executable section atom (`AtomSep.ObjLink.CodeAtom`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeAtomIr {
    pub id: AtomIdIr,
    pub ident: String,
    pub debug_name: String,
    pub align: u64,
    pub bytes: Vec<u8>,
    pub relocs: Vec<RelocSiteIr>,
}

/// Non-executable allocatable section classification (`AtomSep.ObjLink.DataKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataKindIr {
    Rodata,
    DataRelRo,
    WritableData,
    Bss,
}

impl DataKindIr {
    /// Exact Lean constructor syntax in `AtomSep.ObjLink.DataKind`.
    pub fn lean_name(self) -> &'static str {
        match self {
            Self::Rodata => ".rodata",
            Self::DataRelRo => ".dataRelRo",
            Self::WritableData => ".writableData",
            Self::Bss => ".bss",
        }
    }

    /// Mirrors `AtomSep.ObjLink.DataKind.isReadOnly`.
    pub fn is_read_only(self) -> bool {
        matches!(self, Self::Rodata | Self::DataRelRo)
    }
}

/// Non-executable allocatable section atom (`AtomSep.ObjLink.ObjDataAtom`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataAtomIr {
    pub id: AtomIdIr,
    pub ident: String,
    pub debug_name: String,
    pub kind: DataKindIr,
    pub align: u64,
    pub size: u64,
    pub bytes: Vec<u8>,
    pub relocs: Vec<RelocSiteIr>,
}

/// Exported global or weak symbol binding (`AtomSep.ObjLink.ExportDef`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportDefIr {
    pub name: String,
    pub ident: String,
    pub atom: AtomIdIr,
    pub offset: u64,
    pub weak: bool,
}

/// Record of an allocated TLS section (`.tdata` / `.tbss`) skipped during atom extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkippedTlsSection {
    pub unit: String,
    pub idx: usize,
    pub name: String,
    pub size: u64,
}

/// Fine-grained extracted atoms and symbol exports across one or more compilation units.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AtomBundle {
    pub code: Vec<CodeAtomIr>,
    pub data: Vec<DataAtomIr>,
    pub exports: Vec<ExportDefIr>,
    pub skipped_tls: Vec<SkippedTlsSection>,
}

impl AtomBundle {
    /// Look up the synthesized Lean identifier stem `<ident>` for `id`.
    pub fn atom_ident(&self, id: &AtomIdIr) -> Option<&str> {
        self.code
            .iter()
            .find(|c| &c.id == id)
            .map(|c| c.ident.as_str())
            .or_else(|| {
                self.data
                    .iter()
                    .find(|d| &d.id == id)
                    .map(|d| d.ident.as_str())
            })
    }

    /// Look up the unique strong (`!weak`) export matching `name` (`ObjUnit.findStrongExport?`),
    /// returning `None` when multiple exports share `name` (e.g. duplicate COMDAT definitions).
    pub fn find_strong_export(&self, name: &str) -> Option<&ExportDefIr> {
        let mut matches = self.exports.iter().filter(|e| !e.weak && e.name == name);
        let first = matches.next()?;
        if matches.next().is_some()
            || self.exports.iter().filter(|e| e.name == name).count() > 1
        {
            return None;
        }
        Some(first)
    }

    /// Rewrite a non-weak external symbol reference matching a unique strong export directly to
    /// `TargetRefIr::Atom` (`ObjUnit.bindTarget`).
    pub fn bind_target(&self, target: &TargetRefIr) -> TargetRefIr {
        match target {
            TargetRefIr::Sym { name, weak: false } => match self.find_strong_export(name) {
                Some(exp) => TargetRefIr::Atom {
                    id: exp.atom.clone(),
                    sec_off: exp.offset,
                },
                None => target.clone(),
            },
            _ => target.clone(),
        }
    }

    /// Rewrite all unique strong intra-bundle symbol references in `code` and `data` directly to
    /// fine-grained `TargetRefIr::Atom` edges (`ObjUnit.bindCodeAtom` / `ObjUnit.bindDataAtom`).
    pub fn bind_strong_exports(&mut self) {
        let mut export_counts: std::collections::BTreeMap<&str, usize> =
            std::collections::BTreeMap::new();
        for e in &self.exports {
            *export_counts.entry(e.name.as_str()).or_insert(0) += 1;
        }
        let unique_strong: std::collections::BTreeMap<String, ExportDefIr> = self
            .exports
            .iter()
            .filter(|e| !e.weak && export_counts.get(e.name.as_str()) == Some(&1))
            .map(|e| (e.name.clone(), e.clone()))
            .collect();
        let bind = |t: &TargetRefIr| -> TargetRefIr {
            match t {
                TargetRefIr::Sym { name, weak: false } => match unique_strong.get(name) {
                    Some(exp) => TargetRefIr::Atom {
                        id: exp.atom.clone(),
                        sec_off: exp.offset,
                    },
                    None => t.clone(),
                },
                _ => t.clone(),
            }
        };
        for c in &mut self.code {
            for r in &mut c.relocs {
                r.target = bind(&r.target);
            }
        }
        for d in &mut self.data {
            for r in &mut d.relocs {
                r.target = bind(&r.target);
            }
        }
    }

    /// Compute the transitive reachable atom cone from `root_exports` (`ObjUnit.cone`).
    ///
    /// Matches each entry of `root_exports` against either the raw ELF export name or its full
    /// demangled Itanium C++ signature.
    pub fn cone(&self, root_exports: &[&str]) -> AtomBundle {
        let root_set: BTreeSet<&str> = root_exports.iter().copied().collect();
        let matches_root = |name: &str| -> bool {
            root_set.contains(name)
                || cxx_demangle::demangle_cpp_full(name)
                    .is_some_and(|d| root_set.contains(d.as_str()))
        };
        let mut visited: BTreeSet<AtomIdIr> = BTreeSet::new();
        let mut work: Vec<AtomIdIr> = Vec::new();
        for e in &self.exports {
            if matches_root(e.name.as_str()) && visited.insert(e.atom.clone()) {
                work.push(e.atom.clone());
            }
        }
        while let Some(cur) = work.pop() {
            let relocs = self
                .code
                .iter()
                .find(|c| c.id == cur)
                .map(|c| c.relocs.as_slice())
                .or_else(|| {
                    self.data
                        .iter()
                        .find(|d| d.id == cur)
                        .map(|d| d.relocs.as_slice())
                })
                .unwrap_or(&[]);
            for r in relocs {
                match &r.target {
                    TargetRefIr::Atom { id, .. } => {
                        if visited.insert(id.clone()) {
                            work.push(id.clone());
                        }
                    }
                    TargetRefIr::Sym { name, .. } => {
                        for e in &self.exports {
                            if e.name == *name && visited.insert(e.atom.clone()) {
                                work.push(e.atom.clone());
                            }
                        }
                    }
                }
            }
        }
        AtomBundle {
            code: self
                .code
                .iter()
                .filter(|c| visited.contains(&c.id))
                .cloned()
                .collect(),
            data: self
                .data
                .iter()
                .filter(|d| visited.contains(&d.id))
                .cloned()
                .collect(),
            exports: self
                .exports
                .iter()
                .filter(|e| visited.contains(&e.atom) && matches_root(e.name.as_str()))
                .cloned()
                .collect(),
            skipped_tls: self.skipped_tls.clone(),
        }
    }
}
