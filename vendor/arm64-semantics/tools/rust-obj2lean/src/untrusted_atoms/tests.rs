// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit and integration tests for `untrusted_atoms` (`extract`, `emit`, `elf_placement`,
//! and `aarch64_reloc`).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use object::elf;

use crate::trusted_common::{
    ObjObject, ObjReloc, ObjSection, ObjSymbol, RelocKind, RelocType, SymBind, SymKind, SymSection,
};
use crate::trusted_extractor::parse_c_object;
use crate::untrusted_atoms::aarch64_reloc::{
    NOP, abs_long_thunk_bytes, adr_template, adr_word, adrp_word, branch_in_range, branch_word,
    ldr_to_add_word, lo12_word, patch_reloc_word,
};
use crate::untrusted_atoms::{
    AtomBundle, AtomIdIr, CodeAtomIr, DataAtomIr, DataKindIr, ElfAtomSliceKind, ElfAtomWitness,
    ElfPlacementOptions, ElfPlacementWitness, EmitAtomsOptions, ExportDefIr, ExtractOptions,
    RelocSiteIr, TargetRefIr, demangle_cpp_full, demangle_cpp_short, display_cpp_or_raw,
    emit_atoms_module, emit_base_placement_module, emit_elf_placement_module,
    emit_elf_placement_module_with_base, emit_split_elf_placement_modules, extract_atoms,
    extract_atoms_from_objects, is_itanium_cpp_symbol, match_elf_placement,
};
use crate::untrusted_driver::{
    NATIVE_CFLAGS, NATIVE_CXX_EXTRA_FLAGS, find_clangxx_binary, find_zig_binary, resolve_llvm,
};

fn make_sec(
    name: &str,
    sh_type: u32,
    sh_flags: u64,
    align: u64,
    size: u64,
    bytes: Vec<u8>,
    relocs: Vec<ObjReloc>,
    elf_index: usize,
) -> ObjSection {
    ObjSection {
        name: name.to_string(),
        sh_type,
        sh_flags,
        addr: 0,
        align,
        entsize: 0,
        size,
        file_offset: 0,
        bytes,
        relocs,
        is_rel: false,
        elf_index,
    }
}

fn make_sym(
    name: &str,
    raw_name: &str,
    kind: SymKind,
    bind: SymBind,
    sec: SymSection,
    value: u64,
    size: u64,
) -> ObjSymbol {
    ObjSymbol {
        name: name.to_string(),
        raw_name: raw_name.to_string(),
        kind,
        bind,
        vis: 0,
        sec,
        value,
        size,
    }
}

#[test]
fn extract_bind_cone_and_emit_fine_grained_atoms() {
    // Unit "alpha":
    //   sec 0: .text.entry (calls local helper + global callee + weak hook + loads rodata_tbl & bss_cnt)
    //   sec 1: .text.helper (local static helper)
    //   sec 2: .text.dead_fn (unused global function)
    //   sec 3: .rodata.tbl (16 bytes)
    //   sec 4: .data.rel.ro.ops (8-byte function pointer to helper)
    //   sec 5: .bss.cnt (8-byte zero-initialized counter)
    //   sec 6: .tbss.tls_slot (skipped TLS section)
    let bl_template = 0x9400_0000u32.to_le_bytes();
    let adrp_x0 = 0x9000_0000u32.to_le_bytes();
    let add_x0 = 0x9100_0000u32.to_le_bytes();
    let ret = 0xd65f_03c0u32.to_le_bytes();

    let mut entry_bytes = Vec::new();
    entry_bytes.extend_from_slice(&bl_template); // +0x00: BL helper (local)
    entry_bytes.extend_from_slice(&bl_template); // +0x04: BL callee (global in beta)
    entry_bytes.extend_from_slice(&bl_template); // +0x08: BL weak_hook (undef weak)
    entry_bytes.extend_from_slice(&adrp_x0); // +0x0c: ADRP x0, .rodata.tbl
    entry_bytes.extend_from_slice(&add_x0); // +0x10: ADD  x0, x0, :lo12:.rodata.tbl
    entry_bytes.extend_from_slice(&adrp_x0); // +0x14: ADRP x0, bss_cnt
    entry_bytes.extend_from_slice(&add_x0); // +0x18: ADD  x0, x0, :lo12:bss_cnt
    entry_bytes.extend_from_slice(&ret); // +0x1c: RET

    let helper_bytes = [0x20, 0x00, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6].to_vec();
    let dead_bytes = ret.to_vec();

    let alpha = ObjObject {
        name: "alpha".into(),
        sections: vec![
            make_sec(
                ".text.entry",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                entry_bytes.len() as u64,
                entry_bytes,
                vec![
                    ObjReloc {
                        offset: 0x00,
                        rtype: RelocType::Call26,
                        sym: 2,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x04,
                        rtype: RelocType::Call26,
                        sym: 6,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x08,
                        rtype: RelocType::Call26,
                        sym: 7,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x0c,
                        rtype: RelocType::AdrPrelPgHi21,
                        sym: 4,
                        addend: 8,
                    },
                    ObjReloc {
                        offset: 0x10,
                        rtype: RelocType::AddAbsLo12Nc,
                        sym: 4,
                        addend: 8,
                    },
                    ObjReloc {
                        offset: 0x14,
                        rtype: RelocType::AdrPrelPgHi21,
                        sym: 5,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x18,
                        rtype: RelocType::AddAbsLo12Nc,
                        sym: 5,
                        addend: 0,
                    },
                ],
                1,
            ),
            make_sec(
                ".text.helper",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                8,
                helper_bytes,
                vec![],
                2,
            ),
            make_sec(
                ".text.dead_fn",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                4,
                dead_bytes,
                vec![],
                3,
            ),
            make_sec(
                ".rodata.tbl",
                elf::SHT_PROGBITS,
                elf::SHF_ALLOC as u64,
                8,
                16,
                vec![1u8; 16],
                vec![],
                4,
            ),
            make_sec(
                ".data.rel.ro.ops",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
                8,
                8,
                vec![0u8; 8],
                vec![ObjReloc {
                    offset: 0,
                    rtype: RelocType::Abs64,
                    sym: 2,
                    addend: 0,
                }],
                5,
            ),
            make_sec(
                ".bss.cnt",
                elf::SHT_NOBITS,
                (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
                8,
                8,
                vec![],
                vec![],
                6,
            ),
            make_sec(
                ".tbss.tls_slot",
                elf::SHT_NOBITS,
                (elf::SHF_ALLOC | elf::SHF_WRITE | elf::SHF_TLS) as u64,
                8,
                8,
                vec![],
                vec![],
                7,
            ),
        ],
        symbols: vec![
            make_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef, 0, 0),
            make_sym(
                "entry",
                "entry",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
                0,
                32,
            ),
            make_sym(
                "helper [alpha]",
                "helper",
                SymKind::Func,
                SymBind::Local,
                SymSection::Sec(1),
                0,
                8,
            ),
            make_sym(
                "dead_fn",
                "dead_fn",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(2),
                0,
                4,
            ),
            make_sym(
                ".rodata.tbl",
                "",
                SymKind::Section,
                SymBind::Local,
                SymSection::Sec(3),
                0,
                0,
            ),
            make_sym(
                "bss_cnt",
                "bss_cnt",
                SymKind::Object,
                SymBind::Global,
                SymSection::Sec(5),
                0,
                8,
            ),
            make_sym(
                "callee",
                "callee",
                SymKind::Func,
                SymBind::Global,
                SymSection::Undef,
                0,
                0,
            ),
            make_sym(
                "weak_hook",
                "weak_hook",
                SymKind::Func,
                SymBind::Weak,
                SymSection::Undef,
                0,
                0,
            ),
            make_sym(
                "ops_vtable",
                "ops_vtable",
                SymKind::Object,
                SymBind::Global,
                SymSection::Sec(4),
                0,
                8,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let beta = ObjObject {
        name: "beta".into(),
        sections: vec![make_sec(
            ".text.callee",
            elf::SHT_PROGBITS,
            (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
            4,
            4,
            ret.to_vec(),
            vec![],
            1,
        )],
        symbols: vec![
            make_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef, 0, 0),
            make_sym(
                "callee",
                "callee",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
                0,
                4,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let bundle = extract_atoms_from_objects(
        &[alpha, beta],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract_atoms_from_objects");

    assert_eq!(bundle.code.len(), 4);
    assert_eq!(bundle.data.len(), 3);
    assert_eq!(bundle.skipped_tls.len(), 1);
    assert_eq!(bundle.skipped_tls[0].name, ".tbss.tls_slot");

    // Verify local helper + cross-object strong `callee` + `bss_cnt` were bound to `TargetRef::Atom`,
    // while `weak_hook` stays `TargetRef::Sym("weak_hook", true)`.
    let entry_atom = bundle.code.iter().find(|c| c.ident == "entry").unwrap();
    assert_eq!(
        entry_atom.relocs[0].target,
        TargetRefIr::Atom {
            id: AtomIdIr {
                unit: "alpha".into(),
                idx: 1
            },
            sec_off: 0
        }
    );
    assert_eq!(
        entry_atom.relocs[1].target,
        TargetRefIr::Atom {
            id: AtomIdIr {
                unit: "beta".into(),
                idx: 0
            },
            sec_off: 0
        }
    );
    assert_eq!(
        entry_atom.relocs[2].target,
        TargetRefIr::Sym {
            name: "weak_hook".into(),
            weak: true
        }
    );
    assert_eq!(
        entry_atom.relocs[5].target,
        TargetRefIr::Atom {
            id: AtomIdIr {
                unit: "alpha".into(),
                idx: 5
            },
            sec_off: 0
        }
    );

    // Cone from `["entry"]` drops `dead_fn` and `ops_vtable` while keeping `entry`, `helper`, `callee`, `tbl`, `bss_cnt`.
    let cone = bundle.cone(&["entry"]);
    assert_eq!(cone.code.len(), 3);
    assert!(cone.code.iter().all(|c| c.ident != "dead_fn"));
    assert_eq!(cone.data.len(), 2);
    assert_eq!(cone.exports.len(), 1);
    assert_eq!(cone.exports[0].name, "entry");

    // Emit Lean module with `.bin` sidecar for atoms > 12 bytes:
    let emitted = emit_atoms_module(
        &EmitAtomsOptions {
            title: "Alpha + Beta Atoms".into(),
            namespace: Some("Widget.Generated".into()),
            bin_file_name: Some("AlphaAtoms.bin".into()),
            inline_bytes_threshold: 12,
            ..Default::default()
        },
        &bundle,
    );
    assert!(emitted.bin_bytes.is_some());
    assert!(emitted.lean_src.contains("public import ProofLib.Core.ObjUnit"));
    assert!(emitted.lean_src.contains("public import Arm64.Trusted.Surface.IncludeBytes"));
    assert!(emitted.lean_src.contains("@[expose] def entryAtom : AtomSep.ObjLink.CodeAtom :="));
    assert!(emitted.lean_src.contains("@[expose] def bss_cntAtom : AtomSep.ObjLink.ObjDataAtom :="));
    assert!(emitted.lean_src.contains("@[expose] def ops_vtableAtom : AtomSep.ObjLink.ObjDataAtom :="));
    assert!(emitted.lean_src.contains("kind := .dataRelRo"));
    assert!(emitted.lean_src.contains("kind := .bss"));
    assert!(emitted.lean_src.contains("include_bytes% \"AlphaAtoms.bin\""));
    // Never emits a monolithic whole-`.o` `ObjUnit` definition:
    assert!(!emitted.lean_src.contains(": AtomSep.ObjLink.ObjUnit"));
}

/// Build a minimal valid static AArch64 `ET_EXEC` ELF64 image with two `PT_LOAD` segments
/// (`RX` at `rx_vaddr` and `RW` at `rw_vaddr` with optional `.bss` tail) and a `.symtab` + `.strtab`.
fn build_synthetic_static_elf64(
    rx_vaddr: u64,
    rx_bytes: &[u8],
    ro_opt: Option<(u64, &[u8])>,
    rw_vaddr: u64,
    rw_bytes: &[u8],
    rw_bss_extra: u64,
    syms: &[(&str, u64, u8)],
) -> Vec<u8> {
    let e_phnum: u16 = if ro_opt.is_some() { 3 } else { 2 };
    let hdr_end = 64 + 56 * (e_phnum as usize);
    let align_up = |x: usize, a: usize| (x + a - 1) & !(a - 1);

    let mut buf = vec![0u8; align_up(hdr_end, 4096)];
    let rx_off = buf.len() + ((rx_vaddr as usize) & 0xfff);
    buf.resize(rx_off, 0);
    buf.extend_from_slice(rx_bytes);

    let ro_off_len = ro_opt.map(|(ro_vaddr, ro_bs)| {
        let base = align_up(buf.len(), 4096) + ((ro_vaddr as usize) & 0xfff);
        buf.resize(base, 0);
        buf.extend_from_slice(ro_bs);
        (ro_vaddr, base as u64, ro_bs.len() as u64)
    });

    let rw_base = align_up(buf.len(), 4096) + ((rw_vaddr as usize) & 0xfff);
    buf.resize(rw_base, 0);
    let rw_off = buf.len() as u64;
    buf.extend_from_slice(rw_bytes);

    // Append `.strtab` and `.symtab` + section headers (`null`, `.strtab`, `.symtab`) so
    // `ElfFile64::elf_symbol_table` parses `.symtab`.
    let strtab_off = align_up(buf.len(), 8);
    buf.resize(strtab_off, 0);
    let mut strtab = vec![0u8];
    let symtab_sh_name = strtab.len() as u32;
    strtab.extend_from_slice(b".symtab\0");
    let strtab_sh_name = strtab.len() as u32;
    strtab.extend_from_slice(b".strtab\0");
    let text_sh_name = strtab.len() as u32;
    strtab.extend_from_slice(b".text\0");

    let mut sym_name_offs = Vec::with_capacity(syms.len());
    for (name, _, _) in syms {
        sym_name_offs.push(strtab.len() as u32);
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
    }
    let strtab_len = strtab.len() as u64;
    buf.extend_from_slice(&strtab);

    let symtab_off = align_up(buf.len(), 8);
    buf.resize(symtab_off, 0);
    // Order symbols: STB_LOCAL first, then STB_GLOBAL / STB_WEAK.
    let mut ordered_syms: Vec<(u32, u64, u8)> = sym_name_offs
        .into_iter()
        .zip(syms.iter())
        .map(|(noff, (_, addr, bind))| (noff, *addr, *bind))
        .collect();
    ordered_syms.sort_by_key(|(_, _, bind)| *bind != elf::STB_LOCAL);
    let first_non_local = 1 + ordered_syms
        .iter()
        .take_while(|(_, _, b)| *b == elf::STB_LOCAL)
        .count();

    // Null symbol (24 bytes)
    buf.extend_from_slice(&[0u8; 24]);
    for (noff, addr, bind) in &ordered_syms {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&noff.to_le_bytes());
        ent[4] = (*bind << 4) | elf::STT_FUNC;
        ent[6..8].copy_from_slice(&1u16.to_le_bytes()); // st_shndx = 1 (.text)
        ent[8..16].copy_from_slice(&addr.to_le_bytes());
        ent[16..24].copy_from_slice(&4u64.to_le_bytes());
        buf.extend_from_slice(&ent);
    }
    let symtab_len = ((1 + ordered_syms.len()) * 24) as u64;

    // Section headers (4 entries * 64 bytes): 0=null, 1=.text, 2=.strtab, 3=.symtab
    let shoff = align_up(buf.len(), 8);
    buf.resize(shoff, 0);
    let push_shdr = |out: &mut Vec<u8>,
                     sh_name: u32,
                     sh_type: u32,
                     sh_flags: u64,
                     sh_addr: u64,
                     sh_offset: u64,
                     sh_size: u64,
                     sh_link: u32,
                     sh_info: u32,
                     sh_addralign: u64,
                     sh_entsize: u64| {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&sh_name.to_le_bytes());
        sh[4..8].copy_from_slice(&sh_type.to_le_bytes());
        sh[8..16].copy_from_slice(&sh_flags.to_le_bytes());
        sh[16..24].copy_from_slice(&sh_addr.to_le_bytes());
        sh[24..32].copy_from_slice(&sh_offset.to_le_bytes());
        sh[32..40].copy_from_slice(&sh_size.to_le_bytes());
        sh[40..44].copy_from_slice(&sh_link.to_le_bytes());
        sh[44..48].copy_from_slice(&sh_info.to_le_bytes());
        sh[48..56].copy_from_slice(&sh_addralign.to_le_bytes());
        sh[56..64].copy_from_slice(&sh_entsize.to_le_bytes());
        out.extend_from_slice(&sh);
    };
    push_shdr(&mut buf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_shdr(
        &mut buf,
        text_sh_name,
        elf::SHT_PROGBITS,
        (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
        rx_vaddr,
        rx_off as u64,
        rx_bytes.len() as u64,
        0,
        0,
        4,
        0,
    );
    push_shdr(
        &mut buf,
        strtab_sh_name,
        elf::SHT_STRTAB,
        0,
        0,
        strtab_off as u64,
        strtab_len,
        0,
        0,
        1,
        0,
    );
    push_shdr(
        &mut buf,
        symtab_sh_name,
        elf::SHT_SYMTAB,
        0,
        0,
        symtab_off as u64,
        symtab_len,
        2,
        first_non_local as u32,
        8,
        24,
    );

    // Fill ELF64 header at 0..64
    buf[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    buf[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    buf[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&rx_vaddr.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&e_phnum.to_le_bytes()); // e_phnum
    buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    buf[60..62].copy_from_slice(&4u16.to_le_bytes()); // e_shnum
    buf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx = .strtab

    let write_phdr =
        |out: &mut [u8], idx: usize, p_flags: u32, p_offset: u64, p_vaddr: u64, p_filesz: u64, p_memsz: u64| {
            let base = 64 + 56 * idx;
            out[base..base + 4].copy_from_slice(&elf::PT_LOAD.to_le_bytes());
            out[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
            out[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
            out[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
            out[base + 24..base + 32].copy_from_slice(&p_vaddr.to_le_bytes());
            out[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
            out[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
            out[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        };
    write_phdr(
        &mut buf,
        0,
        elf::PF_R | elf::PF_X,
        rx_off as u64,
        rx_vaddr,
        rx_bytes.len() as u64,
        rx_bytes.len() as u64,
    );
    let mut next_ph = 1;
    if let Some((ro_v, ro_o, ro_len)) = ro_off_len {
        write_phdr(&mut buf, next_ph, elf::PF_R, ro_o, ro_v, ro_len, ro_len);
        next_ph += 1;
    }
    write_phdr(
        &mut buf,
        next_ph,
        elf::PF_R | elf::PF_W,
        rw_off,
        rw_vaddr,
        rw_bytes.len() as u64,
        (rw_bytes.len() as u64) + rw_bss_extra,
    );

    buf
}

#[test]
fn synthetic_elf_veneers_got_relaxations_undef_weak_and_duplicate_locals() {
    // RX segment at 0x0040_0000:
    //   +0x000 (0x0040_0000): `caller` (40 bytes):
    //     +0x00: BL far_target (0x1040_0000, >128 MiB -> via 16B thunk at 0x0040_0100)
    //     +0x04: BL undef_weak_fn (undef weak -> NOP)
    //     +0x08..+0x0c: GOT pair for `ext_var` (0x0042_0028) -> unrelaxed GOT slot at 0x0042_0000
    //     +0x10..+0x14: GOT pair for `ro_const` (0x0041_0010) -> relaxed to ADRP + ADD
    //     +0x18..+0x1c: GOT pair for `local_dup` (0x0040_0040) -> relaxed to NOP + ADR
    //     +0x20..+0x24: ADRP + ADD for `ro_const` (0x0041_0010) -> relaxed to NOP + ADR
    //     +0x28: RET
    //   +0x040 (0x0040_0040): `dup_helper` copy #1 (`mov w0, #1; ret`)
    //   +0x050 (0x0040_0050): `dup_helper` copy #2 (`mov w0, #2; ret`)
    //   +0x100 (0x0040_0100): 16-byte `__AArch64AbsLongThunk` targeting `0x1040_0000`
    let rx_vaddr = 0x0040_0000u64;
    let veneer_vaddr = 0x0040_0100u64;
    let far_target = 0x1040_0000u64;
    assert!(!branch_in_range(rx_vaddr, far_target));

    let ro_vaddr = 0x0041_0000u64;
    let ro_const_addr = 0x0041_0010u64;

    let rw_vaddr = 0x0042_0000u64;
    let got_slot_addr = 0x0042_0000u64;
    let ext_var_addr = 0x0042_0028u64;
    let bss_addr = 0x0042_0040u64;

    let bl_0 = 0x9400_0000u32;
    let adrp_x0 = 0x9000_0000u32;
    let ldr_got_x0 = 0xf940_0000u32;
    let add_x0 = 0x9100_0000u32;
    let ret = 0xd65f_03c0u32;

    let mut caller_unreloc = Vec::new();
    for w in [
        bl_0,
        bl_0,
        adrp_x0,
        ldr_got_x0,
        adrp_x0,
        ldr_got_x0,
        adrp_x0,
        ldr_got_x0,
        adrp_x0,
        add_x0,
        ret,
    ] {
        caller_unreloc.extend_from_slice(&w.to_le_bytes());
    }

    let mut rx_bytes = vec![0u8; 0x110];
    let put_w = |buf: &mut [u8], off: usize, w: u32| {
        buf[off..off + 4].copy_from_slice(&w.to_le_bytes());
    };
    // Linked words of `caller`:
    put_w(&mut rx_bytes, 0x00, branch_word(bl_0, rx_vaddr, veneer_vaddr));
    put_w(&mut rx_bytes, 0x04, NOP);
    put_w(&mut rx_bytes, 0x08, adrp_word(adrp_x0, rx_vaddr + 0x08, got_slot_addr));
    put_w(&mut rx_bytes, 0x0c, lo12_word(3, ldr_got_x0, got_slot_addr));
    put_w(&mut rx_bytes, 0x10, adrp_word(adrp_x0, rx_vaddr + 0x10, ro_const_addr));
    put_w(
        &mut rx_bytes,
        0x14,
        lo12_word(0, ldr_to_add_word(ldr_got_x0), ro_const_addr),
    );
    put_w(&mut rx_bytes, 0x18, NOP);
    put_w(
        &mut rx_bytes,
        0x1c,
        adr_word(adr_template(0), rx_vaddr + 0x1c, rx_vaddr + 0x40),
    );
    put_w(&mut rx_bytes, 0x20, NOP);
    put_w(
        &mut rx_bytes,
        0x24,
        adr_word(adr_template(0), rx_vaddr + 0x24, ro_const_addr),
    );
    put_w(&mut rx_bytes, 0x28, ret);

    // Duplicate `STB_LOCAL` helpers (`dup_helper` in u1 returns 1, in u2 returns 2):
    let mov_w0_1 = 0x5280_0020u32;
    let mov_w0_2 = 0x5280_0040u32;
    put_w(&mut rx_bytes, 0x40, mov_w0_1);
    put_w(&mut rx_bytes, 0x44, ret);
    put_w(&mut rx_bytes, 0x50, mov_w0_2);
    put_w(&mut rx_bytes, 0x54, ret);

    // 16-byte `__AArch64AbsLongThunk` at +0x100:
    rx_bytes[0x100..0x110].copy_from_slice(&abs_long_thunk_bytes(far_target));

    let mut ro_bytes = vec![0u8; 0x18];
    ro_bytes[0x10..0x18].copy_from_slice(&0xdead_beef_cafe_babeu64.to_le_bytes());

    let mut rw_bytes = vec![0u8; 0x30];
    // GOT slot at 0x0042_0000 holds `ext_var_addr`:
    rw_bytes[0x00..0x08].copy_from_slice(&ext_var_addr.to_le_bytes());

    let elf_bytes = build_synthetic_static_elf64(
        rx_vaddr,
        &rx_bytes,
        Some((ro_vaddr, &ro_bytes)),
        rw_vaddr,
        &rw_bytes,
        0x40, // `.bss` range [0x0042_0030, 0x0042_0070)
        &[
            ("dup_helper", rx_vaddr + 0x40, elf::STB_LOCAL),
            ("dup_helper", rx_vaddr + 0x50, elf::STB_LOCAL),
            ("caller", rx_vaddr, elf::STB_GLOBAL),
            ("far_target", far_target, elf::STB_GLOBAL),
            ("ext_var", ext_var_addr, elf::STB_GLOBAL),
            ("bss_slot", bss_addr, elf::STB_GLOBAL),
        ],
    );

    let caller_id = AtomIdIr {
        unit: "u1".into(),
        idx: 0,
    };
    let dup1_id = AtomIdIr {
        unit: "u1".into(),
        idx: 1,
    };
    let ro_id = AtomIdIr {
        unit: "u1".into(),
        idx: 2,
    };
    let bss_id = AtomIdIr {
        unit: "u1".into(),
        idx: 3,
    };
    let stripped_id = AtomIdIr {
        unit: "u1".into(),
        idx: 4,
    };
    let dup2_id = AtomIdIr {
        unit: "u2".into(),
        idx: 0,
    };

    let bundle = AtomBundle {
        code: vec![
            CodeAtomIr {
                id: caller_id.clone(),
                ident: "caller".into(),
                debug_name: ".text.caller".into(),
                align: 4,
                bytes: caller_unreloc,
                relocs: vec![
                    RelocSiteIr {
                        offset: 0x00,
                        kind: RelocKind::Call26,
                        target: TargetRefIr::Sym {
                            name: "far_target".into(),
                            weak: false,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x04,
                        kind: RelocKind::Call26,
                        target: TargetRefIr::Sym {
                            name: "undef_weak_fn".into(),
                            weak: true,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x08,
                        kind: RelocKind::AdrGotPage,
                        target: TargetRefIr::Sym {
                            name: "ext_var".into(),
                            weak: false,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x0c,
                        kind: RelocKind::Ld64GotLo12Nc,
                        target: TargetRefIr::Sym {
                            name: "ext_var".into(),
                            weak: false,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x10,
                        kind: RelocKind::AdrGotPage,
                        target: TargetRefIr::Atom {
                            id: ro_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x14,
                        kind: RelocKind::Ld64GotLo12Nc,
                        target: TargetRefIr::Atom {
                            id: ro_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x18,
                        kind: RelocKind::AdrGotPage,
                        target: TargetRefIr::Atom {
                            id: dup1_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x1c,
                        kind: RelocKind::Ld64GotLo12Nc,
                        target: TargetRefIr::Atom {
                            id: dup1_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x20,
                        kind: RelocKind::AdrpHi21,
                        target: TargetRefIr::Atom {
                            id: ro_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                    RelocSiteIr {
                        offset: 0x24,
                        kind: RelocKind::AddLo12,
                        target: TargetRefIr::Atom {
                            id: ro_id.clone(),
                            sec_off: 0,
                        },
                        addend: 0,
                    },
                ],
            },
            CodeAtomIr {
                id: dup1_id.clone(),
                ident: "u1_dup_helper".into(),
                debug_name: ".text.dup_helper".into(),
                align: 4,
                bytes: [mov_w0_1.to_le_bytes(), ret.to_le_bytes()].concat(),
                relocs: vec![],
            },
            CodeAtomIr {
                id: stripped_id.clone(),
                ident: "stripped_dead".into(),
                debug_name: ".text.stripped_dead".into(),
                align: 4,
                bytes: [0x5280_0999u32.to_le_bytes(), ret.to_le_bytes()].concat(),
                relocs: vec![],
            },
            CodeAtomIr {
                id: dup2_id.clone(),
                ident: "u2_dup_helper".into(),
                debug_name: ".text.dup_helper".into(),
                align: 4,
                bytes: [mov_w0_2.to_le_bytes(), ret.to_le_bytes()].concat(),
                relocs: vec![],
            },
        ],
        data: vec![
            DataAtomIr {
                id: ro_id.clone(),
                ident: "ro_const".into(),
                debug_name: ".rodata.cst8".into(),
                kind: DataKindIr::Rodata,
                align: 8,
                size: 8,
                bytes: 0xdead_beef_cafe_babeu64.to_le_bytes().to_vec(),
                relocs: vec![],
            },
            DataAtomIr {
                id: bss_id.clone(),
                ident: "bss_slot".into(),
                debug_name: ".bss.bss_slot".into(),
                kind: DataKindIr::Bss,
                align: 16,
                size: 16,
                bytes: vec![],
                relocs: vec![],
            },
        ],
        exports: vec![
            ExportDefIr {
                name: "caller".into(),
                ident: "caller".into(),
                atom: caller_id.clone(),
                offset: 0,
                weak: false,
            },
            ExportDefIr {
                name: "bss_slot".into(),
                ident: "bss_slot".into(),
                atom: bss_id.clone(),
                offset: 0,
                weak: false,
            },
        ],
        skipped_tls: vec![],
    };

    // Provide `.o` symbol tables for `STB_LOCAL` `dup_helper` in `u1` and `u2`:
    let u1_obj = ObjObject {
        name: "u1".into(),
        sections: vec![],
        symbols: vec![make_sym(
            "dup_helper [u1]",
            "dup_helper",
            SymKind::Func,
            SymBind::Local,
            SymSection::Sec(1),
            0,
            8,
        )],
        groups: vec![],
        elf_bytes: vec![],
    };
    let u2_obj = ObjObject {
        name: "u2".into(),
        sections: vec![],
        symbols: vec![make_sym(
            "dup_helper [u2]",
            "dup_helper",
            SymKind::Func,
            SymBind::Local,
            SymSection::Sec(0),
            0,
            8,
        )],
        groups: vec![],
        elf_bytes: vec![],
    };

    let witness = match_elf_placement(
        &bundle,
        &[("u1".into(), &u1_obj), ("u2".into(), &u2_obj)],
        &elf_bytes,
        &["caller".into()],
    )
    .expect("match_elf_placement must succeed on synthetic ELF");

    assert_eq!(witness.atom_addr[&caller_id], rx_vaddr);
    assert_eq!(witness.atom_addr[&dup1_id], rx_vaddr + 0x40);
    assert_eq!(witness.atom_addr[&dup2_id], rx_vaddr + 0x50);
    // Anonymous `.rodata.cst8` discovered via relocation propagation from `caller`!
    assert_eq!(witness.atom_addr[&ro_id], ro_const_addr);
    assert_eq!(witness.atom_addr[&bss_id], bss_addr);
    assert_eq!(witness.stripped_atoms, vec![stripped_id]);
    assert!(witness.undef_weak.contains("undef_weak_fn"));
    assert_eq!(
        witness.got_slot.get(&TargetRefIr::Sym {
            name: "ext_var".into(),
            weak: false
        }),
        Some(&got_slot_addr)
    );
    assert_eq!(
        witness.veneer_at.get(&(caller_id.clone(), 0)),
        Some(&veneer_vaddr)
    );

    let lean_wit = emit_elf_placement_module(
        &ElfPlacementOptions {
            title: "Synthetic Witness".into(),
            atoms_imports: vec!["Widget.Generated.Atoms".into()],
            namespace: Some("Widget.Generated".into()),
            prefix: "syn".into(),
            elf_rel_path: Some("../widget.elf".into()),
            ..Default::default()
        },
        &bundle,
        &witness,
    );
    assert!(lean_wit.contains("public import ProofLib.Object.StaticTypes"));
    assert!(lean_wit.contains("include_bytes% \"../widget.elf\" 0 232"));
    assert!(lean_wit.contains("theorem syn_caller_phdr_ok :"));
    assert!(lean_wit.contains("theorem syn_caller_realizes_ok :"));
    assert!(lean_wit.contains("theorem syn_u1_dup_helper_slice_ok :"));
    assert!(lean_wit.contains("theorem syn_ro_const_slice_ok :"));
    assert!(lean_wit.contains("theorem syn_bss_slot_bss_ok :"));
    assert!(lean_wit.contains("@[expose] def synStaticEntries : Array AtomSep.ObjLink.StaticAtomEntry := #["));
    assert!(lean_wit.contains(".codePhdrAndRealizes 0x"));
    assert!(lean_wit.contains(".gotSlot 0x"));
    assert!(lean_wit.contains("@[expose] def synStaticConfig : AtomSep.ObjLink.StaticElfConfig where"));
}

#[test]
fn real_committed_hashbrown_elf_weak_stubs_and_scattered_bss() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let hb_elf_path = repo_root.join("CaseStudies/Hashbrown/Implementation/hashbrown_cli.elf");
    if !hb_elf_path.is_file() {
        return;
    }
    let elf_bytes = std::fs::read(&hb_elf_path).unwrap();

    // `malloc` and `free` 4-byte weak `B`-stubs + scattered `.bss` `malloc_lock` and `__malloc_context`
    let b_uncond = 0x1400_0000u32.to_le_bytes().to_vec();
    let malloc_stub_id = AtomIdIr {
        unit: "musl_malloc_stubs.o".into(),
        idx: 0,
    };
    let free_stub_id = AtomIdIr {
        unit: "musl_malloc_stubs.o".into(),
        idx: 1,
    };
    let lock_id = AtomIdIr {
        unit: "mallocng_ctx.o".into(),
        idx: 0,
    };
    let ctx_id = AtomIdIr {
        unit: "mallocng_ctx.o".into(),
        idx: 1,
    };

    let bundle = AtomBundle {
        code: vec![
            CodeAtomIr {
                id: malloc_stub_id.clone(),
                ident: "hbMallocStub".into(),
                debug_name: ".text.malloc".into(),
                align: 4,
                bytes: b_uncond.clone(),
                relocs: vec![RelocSiteIr {
                    offset: 0,
                    kind: RelocKind::Jump26,
                    target: TargetRefIr::Sym {
                        name: "__libc_malloc_impl".into(),
                        weak: false,
                    },
                    addend: 0,
                }],
            },
            CodeAtomIr {
                id: free_stub_id.clone(),
                ident: "hbFreeStub".into(),
                debug_name: ".text.free".into(),
                align: 4,
                bytes: b_uncond,
                relocs: vec![RelocSiteIr {
                    offset: 0,
                    kind: RelocKind::Jump26,
                    target: TargetRefIr::Sym {
                        name: "__libc_free".into(),
                        weak: false,
                    },
                    addend: 0,
                }],
            },
        ],
        data: vec![
            DataAtomIr {
                id: lock_id.clone(),
                ident: "mallocLock".into(),
                debug_name: ".bss.__malloc_lock".into(),
                kind: DataKindIr::Bss,
                align: 4,
                size: 4,
                bytes: vec![],
                relocs: vec![],
            },
            DataAtomIr {
                id: ctx_id.clone(),
                ident: "mallocCtx".into(),
                debug_name: ".bss.__malloc_context".into(),
                kind: DataKindIr::Bss,
                align: 16,
                size: 928,
                bytes: vec![],
                relocs: vec![],
            },
        ],
        exports: vec![
            ExportDefIr {
                name: "malloc".into(),
                ident: "malloc".into(),
                atom: malloc_stub_id.clone(),
                offset: 0,
                weak: true,
            },
            ExportDefIr {
                name: "free".into(),
                ident: "free".into(),
                atom: free_stub_id.clone(),
                offset: 0,
                weak: true,
            },
            ExportDefIr {
                name: "__malloc_lock".into(),
                ident: "malloc_lock".into(),
                atom: lock_id.clone(),
                offset: 0,
                weak: false,
            },
            ExportDefIr {
                name: "__malloc_context".into(),
                ident: "malloc_ctx".into(),
                atom: ctx_id.clone(),
                offset: 0,
                weak: false,
            },
        ],
        skipped_tls: vec![],
    };

    let witness = match_elf_placement(
        &bundle,
        &[],
        &elf_bytes,
        &["malloc".into(), "free".into(), "__malloc_lock".into(), "__malloc_context".into()],
    )
    .expect("match_elf_placement on hashbrown_cli.elf");

    assert_eq!(witness.atom_addr[&malloc_stub_id], 0x262cf0);
    assert_eq!(witness.atom_addr[&free_stub_id], 0x262cec);
    assert_eq!(witness.atom_addr[&lock_id], 0x293788);
    assert_eq!(witness.atom_addr[&ctx_id], 0x2942a0);
    assert_eq!(witness.sym_addr["__libc_malloc_impl"], 0x264130);
    assert_eq!(witness.sym_addr["__libc_free"], 0x2631a4);
    assert!(witness.placed_atoms.iter().any(|a| {
        a.id == malloc_stub_id && a.slice_kind == ElfAtomSliceKind::CodePhdrSlice { file_off: 0x52cf0 }
    }));
    assert!(witness.placed_atoms.iter().any(|a| {
        a.id == ctx_id && a.slice_kind == ElfAtomSliceKind::BssPhdrRange
    }));
}

#[test]
fn end_to_end_zig_cc_gc_sections_extract_and_elf_placement() {
    let Ok(zig) = find_zig_binary("any") else {
        eprintln!("skipping end-to-end zig cc atom test: zig not found");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let lib_c = tmp.path().join("widget.c");
    let main_c = tmp.path().join("main.c");
    let lib_o = tmp.path().join("widget.o");
    let bin_elf = tmp.path().join("widget_cli.elf");

    std::fs::write(
        &lib_c,
        "static const unsigned long k_factors[4] = { 11UL, 22UL, 33UL, 44UL };\n\
         static unsigned long g_counter;\n\
         static unsigned long step_once(unsigned long x) {\n\
             g_counter += 1;\n\
             return k_factors[x & 3UL] + g_counter;\n\
         }\n\
         unsigned long widget_run(unsigned long x) {\n\
             return step_once(x) + step_once(x + 1UL);\n\
         }\n\
         unsigned long widget_unused(unsigned long x) {\n\
             return x * 99UL + 7UL;\n\
         }\n",
    )
    .unwrap();
    std::fs::write(
        &main_c,
        "extern unsigned long widget_run(unsigned long);\n\
         int main(void) { return (int)widget_run(2UL); }\n",
    )
    .unwrap();

    let mut cc_cmd = Command::new(&zig);
    cc_cmd.arg("cc").args(NATIVE_CFLAGS).args(["-c", "-o"]).arg(&lib_o).arg(&lib_c);
    let status = cc_cmd.status().expect("spawn zig cc -c");
    assert!(status.success(), "zig cc -c failed");

    let mut link_cmd = Command::new(&zig);
    link_cmd
        .args(["cc", "-target", "aarch64-linux-musl", "-O2", "-static", "-Wl,--gc-sections", "-o"])
        .arg(&bin_elf)
        .arg(&lib_o)
        .arg(&main_c);
    let status = link_cmd.status().expect("spawn zig cc link");
    assert!(status.success(), "zig cc -static link failed");

    let o_bytes = std::fs::read(&lib_o).unwrap();
    let obj = parse_c_object("widget", o_bytes).expect("parse_c_object");
    let bundle = extract_atoms(
        &[("widget".into(), &obj)],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract_atoms");

    let elf_bytes = std::fs::read(&bin_elf).unwrap();
    let witness = match_elf_placement(
        &bundle,
        &[("widget".into(), &obj)],
        &elf_bytes,
        &["widget_run".into()],
    )
    .expect("match_elf_placement on zig-linked static ELF");
    assert!(witness.phdr_mapped_ro, "zig-linked static ELF should map AT_PHDR read-only");
    assert_ne!(witness.e_entry, 0);
    assert_eq!(witness.elf_file_size, elf_bytes.len());
    let zig_lean_wit = emit_elf_placement_module(
        &ElfPlacementOptions {
            title: "Zig Static ELF Witness".into(),
            atoms_imports: vec!["Widget.Generated.Atoms".into()],
            namespace: Some("Widget.Generated".into()),
            prefix: "wbin".into(),
            elf_rel_path: Some("../widget_cli.elf".into()),
            ..Default::default()
        },
        &bundle,
        &witness,
    );
    assert!(zig_lean_wit.contains("@[expose] def wbinPhdrBytes : List (BitVec 8) :="));
    assert!(zig_lean_wit.contains("theorem wbin_phdr_maps_ro :"));
    assert!(zig_lean_wit.contains(".rawRoSlice 64 ``wbinPhdrBytes ``wbin_phdr_maps_ro"));
    assert!(zig_lean_wit.contains("phdrBytesConst? := some ``wbinPhdrBytes"));

    // `widget_unused` was stripped by `-Wl,--gc-sections`!
    let unused_atom = bundle
        .code
        .iter()
        .find(|c| c.debug_name == ".text.widget_unused")
        .expect("widget_unused code atom");
    assert!(witness.stripped_atoms.contains(&unused_atom.id));

    // `widget_run`, `step_once`, `k_factors`, and `g_counter` all survived and verified!
    for expected_sec in [".text.widget_run", ".rodata.k_factors", ".bss.g_counter"] {
        let found = bundle
            .code
            .iter()
            .map(|c| (&c.id, c.debug_name.as_str()))
            .chain(bundle.data.iter().map(|d| (&d.id, d.debug_name.as_str())))
            .find(|(_, name)| *name == expected_sec);
        if let Some((id, _)) = found {
            assert!(
                witness.atom_addr.contains_key(id),
                "expected surviving section `{expected_sec}` in ELF placement"
            );
        }
    }
}

#[test]
fn extract_merges_shn_common_symbols_and_binds_relocs() {
    let adrp_x0 = 0x9000_0000u32.to_le_bytes();
    let add_x0 = 0x9100_0000u32.to_le_bytes();
    let ret = 0xd65f_03c0u32.to_le_bytes();
    let code_bytes = [adrp_x0.as_slice(), add_x0.as_slice(), ret.as_slice()].concat();

    let unit_a = ObjObject {
        name: "unit_a".into(),
        sections: vec![make_sec(
            ".text.use_common",
            elf::SHT_PROGBITS,
            (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
            4,
            code_bytes.len() as u64,
            code_bytes,
            vec![
                ObjReloc {
                    offset: 0,
                    rtype: RelocType::AdrPrelPgHi21,
                    sym: 2,
                    addend: 0,
                },
                ObjReloc {
                    offset: 4,
                    rtype: RelocType::AddAbsLo12Nc,
                    sym: 2,
                    addend: 0,
                },
            ],
            1,
        )],
        symbols: vec![
            make_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef, 0, 0),
            make_sym(
                "use_common",
                "use_common",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
                0,
                12,
            ),
            make_sym(
                "shared_common",
                "shared_common",
                SymKind::Object,
                SymBind::Global,
                SymSection::Common,
                8,
                8,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };
    let unit_b = ObjObject {
        name: "unit_b".into(),
        sections: vec![],
        symbols: vec![
            make_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef, 0, 0),
            make_sym(
                "shared_common",
                "shared_common",
                SymKind::Object,
                SymBind::Global,
                SymSection::Common,
                16,
                24,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let bundle = extract_atoms(
        &[("unit_a".into(), &unit_a), ("unit_b".into(), &unit_b)],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract_atoms must merge SHN_COMMON symbols across units");

    assert_eq!(bundle.data.len(), 1);
    let common_atom = &bundle.data[0];
    assert_eq!(common_atom.kind, DataKindIr::Bss);
    assert_eq!(common_atom.align, 16);
    assert_eq!(common_atom.size, 24);
    assert_eq!(
        bundle.code[0].relocs[0].target,
        TargetRefIr::Atom {
            id: common_atom.id.clone(),
            sec_off: 0
        }
    );
}

#[test]
fn synthetic_elf_crtn_epilogue_init_array_pt_tls_and_weak_stub_dedup() {
    let rx_vaddr = 0x0040_0000u64;
    let init_vaddr = rx_vaddr + 0x40;
    let rw_vaddr = 0x0042_0000u64;
    let tls_vaddr = rw_vaddr; // 16B `.tdata` [0x420000, 0x420010), 16B `.tbss` [0x420010, 0x420020)
    let init_array_vaddr = rw_vaddr + 0x10; // `.init_array` [0x420010, 0x420018) aliases `.tbss` VAddr!

    let ret = 0xd65f_03c0u32;
    let stp_fp_lr = 0xa9bf_7bfdu32;
    let mov_fp_sp = 0x9100_03fdu32;
    let ldp_fp_lr = 0xa8c1_7bfdu32;

    // Unrelocated 4-word TLSDESC sequence targeting `tls_slot` (st_value = 8 -> tprel = 16 + 8 = 24):
    let tls_tpl = [0x9000_0000u32, 0xf940_0000u32, 0x9100_0000u32, 0xd63f_0000u32];
    let tp_off = 24u64;
    let mut rx_bytes = vec![0u8; 0x50];
    let put_w = |buf: &mut [u8], off: usize, w: u32| {
        buf[off..off + 4].copy_from_slice(&w.to_le_bytes());
    };
    let tls_kinds = [
        RelocKind::TlsdescAdrPage21,
        RelocKind::TlsdescLd64Lo12,
        RelocKind::TlsdescAddLo12,
        RelocKind::TlsdescCall,
    ];
    for (i, (&tpl, &rk)) in tls_tpl.iter().zip(tls_kinds.iter()).enumerate() {
        let off = i * 4;
        put_w(&mut rx_bytes, off, patch_reloc_word(rk, tpl, rx_vaddr + off as u64, tp_off));
    }
    put_w(&mut rx_bytes, 0x10, ret);
    // +0x20: ctor_fn (`ret`); +0x24: surviving weak stub `dummy`/`hook_a` (`ret`)
    put_w(&mut rx_bytes, 0x20, ret);
    put_w(&mut rx_bytes, 0x24, ret);
    // +0x40..+0x50: `.init` (`crti` 8B prologue + `crtn` 8B epilogue)
    put_w(&mut rx_bytes, 0x40, stp_fp_lr);
    put_w(&mut rx_bytes, 0x44, mov_fp_sp);
    put_w(&mut rx_bytes, 0x48, ldp_fp_lr);
    put_w(&mut rx_bytes, 0x4c, ret);

    let mut rw_bytes = vec![0u8; 0x18];
    rw_bytes[0x00..0x10].copy_from_slice(&[0xaa; 16]); // `.tdata` initializer bytes
    rw_bytes[0x10..0x18].copy_from_slice(&(rx_vaddr + 0x20).to_le_bytes()); // `.init_array[0] = ctor_fn`

    // Build 3-phdr static ELF (`PT_LOAD` RX, `PT_LOAD` RW, `PT_TLS`) + `.init`/`.init_array` shdrs + `STT_TLS` sym.
    let e_phnum = 3u16;
    let hdr_end = 64 + 56 * (e_phnum as usize);
    let mut elf_bytes = vec![0u8; 0x1000];
    assert!(hdr_end <= 0x1000);
    let rx_off = elf_bytes.len();
    elf_bytes.extend_from_slice(&rx_bytes);
    elf_bytes.resize(0x2000, 0);
    let rw_off = elf_bytes.len() as u64;
    elf_bytes.extend_from_slice(&rw_bytes);

    let mut strtab = vec![0u8];
    let push_s = |st: &mut Vec<u8>, s: &[u8]| -> u32 {
        let o = st.len() as u32;
        st.extend_from_slice(s);
        st.push(0);
        o
    };
    let sh_symtab = push_s(&mut strtab, b".symtab");
    let sh_strtab = push_s(&mut strtab, b".strtab");
    let sh_text = push_s(&mut strtab, b".text");
    let sh_init = push_s(&mut strtab, b".init");
    let sh_init_arr = push_s(&mut strtab, b".init_array");
    let sh_tdata = push_s(&mut strtab, b".tdata");
    let sym_defs: &[(&[u8], u64, u8, u8, u16)] = &[
        (b"ctor_fn", rx_vaddr + 0x20, elf::STB_LOCAL, elf::STT_FUNC, 1),
        (b"dummy", rx_vaddr + 0x24, elf::STB_LOCAL, elf::STT_FUNC, 1),
        (b"hook_a", rx_vaddr + 0x24, elf::STB_LOCAL, elf::STT_FUNC, 1),
        (b"tls_slot", 0x8, elf::STB_LOCAL, elf::STT_TLS, 4),
        (b"tls_reader", rx_vaddr, elf::STB_GLOBAL, elf::STT_FUNC, 1),
        (b"_init", init_vaddr, elf::STB_GLOBAL, elf::STT_FUNC, 2),
    ];
    let sym_noffs: Vec<u32> = sym_defs.iter().map(|(n, ..)| push_s(&mut strtab, n)).collect();
    let strtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(strtab_off, 0);
    let strtab_len = strtab.len() as u64;
    elf_bytes.extend_from_slice(&strtab);

    let symtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(symtab_off, 0);
    elf_bytes.extend_from_slice(&[0u8; 24]);
    for (noff, (_, val, bind, stype, shndx)) in sym_noffs.iter().zip(sym_defs.iter()) {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&noff.to_le_bytes());
        ent[4] = (*bind << 4) | *stype;
        ent[6..8].copy_from_slice(&shndx.to_le_bytes());
        ent[8..16].copy_from_slice(&val.to_le_bytes());
        ent[16..24].copy_from_slice(&4u64.to_le_bytes());
        elf_bytes.extend_from_slice(&ent);
    }
    let symtab_len = ((1 + sym_defs.len()) * 24) as u64;
    let shoff = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(shoff, 0);
    let push_sh = |out: &mut Vec<u8>,
                   name: u32,
                   ty: u32,
                   flags: u64,
                   addr: u64,
                   off: u64,
                   sz: u64,
                   link: u32,
                   info: u32,
                   es: u64| {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&name.to_le_bytes());
        sh[4..8].copy_from_slice(&ty.to_le_bytes());
        sh[8..16].copy_from_slice(&flags.to_le_bytes());
        sh[16..24].copy_from_slice(&addr.to_le_bytes());
        sh[24..32].copy_from_slice(&off.to_le_bytes());
        sh[32..40].copy_from_slice(&sz.to_le_bytes());
        sh[40..44].copy_from_slice(&link.to_le_bytes());
        sh[44..48].copy_from_slice(&info.to_le_bytes());
        sh[48..56].copy_from_slice(&8u64.to_le_bytes());
        sh[56..64].copy_from_slice(&es.to_le_bytes());
        out.extend_from_slice(&sh);
    };
    let rx_flags = (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64;
    let rw_flags = (elf::SHF_ALLOC | elf::SHF_WRITE) as u64;
    // 0=null, 1=.text, 2=.init, 3=.init_array, 4=.tdata, 5=.strtab, 6=.symtab
    push_sh(&mut elf_bytes, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_text, elf::SHT_PROGBITS, rx_flags, rx_vaddr, rx_off as u64, 0x40, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_init, elf::SHT_PROGBITS, rx_flags, init_vaddr, rx_off as u64 + 0x40, 16, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_init_arr, elf::SHT_INIT_ARRAY, rw_flags, init_array_vaddr, rw_off + 0x10, 8, 0, 0, 8);
    push_sh(&mut elf_bytes, sh_tdata, elf::SHT_PROGBITS, rw_flags | (elf::SHF_TLS as u64), tls_vaddr, rw_off, 16, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_strtab, elf::SHT_STRTAB, 0, 0, strtab_off as u64, strtab_len, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_symtab, elf::SHT_SYMTAB, 0, 0, symtab_off as u64, symtab_len, 5, 5, 24);

    elf_bytes[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    elf_bytes[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    elf_bytes[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    elf_bytes[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf_bytes[24..32].copy_from_slice(&rx_vaddr.to_le_bytes());
    elf_bytes[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf_bytes[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf_bytes[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf_bytes[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    elf_bytes[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[60..62].copy_from_slice(&7u16.to_le_bytes());
    elf_bytes[62..64].copy_from_slice(&5u16.to_le_bytes());

    let write_ph = |out: &mut [u8], idx: usize, ty: u32, fl: u32, off: u64, va: u64, fsz: u64, msz: u64, al: u64| {
        let b = 64 + 56 * idx;
        out[b..b + 4].copy_from_slice(&ty.to_le_bytes());
        out[b + 4..b + 8].copy_from_slice(&fl.to_le_bytes());
        out[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        out[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        out[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        out[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
        out[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
        out[b + 48..b + 56].copy_from_slice(&al.to_le_bytes());
    };
    write_ph(&mut elf_bytes, 0, elf::PT_LOAD, elf::PF_R | elf::PF_X, rx_off as u64, rx_vaddr, rx_bytes.len() as u64, rx_bytes.len() as u64, 0x1000);
    write_ph(&mut elf_bytes, 1, elf::PT_LOAD, elf::PF_R | elf::PF_W, rw_off, rw_vaddr, rw_bytes.len() as u64, rw_bytes.len() as u64, 0x1000);
    // `PT_TLS`: 16B `.tdata` (`p_filesz`) + 16B `.tbss` (`p_memsz = 32`, overlapping `.init_array` VAddr!)
    write_ph(&mut elf_bytes, 2, elf::PT_TLS, elf::PF_R, rw_off, tls_vaddr, 16, 32, 8);

    let tls_reader_id = AtomIdIr { unit: "rt".into(), idx: 0 };
    let ctor_id = AtomIdIr { unit: "rt".into(), idx: 1 };
    let init_arr_id = AtomIdIr { unit: "rt".into(), idx: 2 };
    let crti_id = AtomIdIr { unit: "crti".into(), idx: 0 };
    let crtn_id = AtomIdIr { unit: "crtn".into(), idx: 0 };
    let stub1_id = AtomIdIr { unit: "u1".into(), idx: 0 };
    let stub2_id = AtomIdIr { unit: "u2".into(), idx: 0 };
    let stub_overridden_id = AtomIdIr { unit: "u3".into(), idx: 0 };

    let mut tls_unreloc = Vec::new();
    for w in tls_tpl.iter().copied().chain(std::iter::once(ret)) {
        tls_unreloc.extend_from_slice(&w.to_le_bytes());
    }
    let tls_relocs: Vec<RelocSiteIr> = tls_kinds
        .iter()
        .enumerate()
        .map(|(i, &kind)| RelocSiteIr {
            offset: (i * 4) as u64,
            kind,
            target: TargetRefIr::Sym { name: "tls_slot".into(), weak: false },
            addend: 0,
        })
        .collect();

    let mk_stub_obj = |name: &str, weak_alias: &str| ObjObject {
        name: name.into(),
        sections: vec![],
        symbols: vec![
            make_sym("dummy", "dummy", SymKind::Func, SymBind::Local, SymSection::Sec(0), 0, 4),
            make_sym(weak_alias, weak_alias, SymKind::Func, SymBind::Weak, SymSection::Sec(0), 0, 4),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };
    let rt_obj = ObjObject {
        name: "rt".into(),
        sections: vec![],
        symbols: vec![make_sym("ctor_fn", "ctor_fn", SymKind::Func, SymBind::Local, SymSection::Sec(1), 0, 4)],
        groups: vec![],
        elf_bytes: vec![],
    };
    let u1_obj = mk_stub_obj("u1", "hook_a");
    let u2_obj = mk_stub_obj("u2", "hook_a");
    let u3_obj = mk_stub_obj("u3", "_init");

    let bundle = AtomBundle {
        code: vec![
            CodeAtomIr { id: tls_reader_id.clone(), ident: "tlsReader".into(), debug_name: ".text.tls_reader".into(), align: 4, bytes: tls_unreloc, relocs: tls_relocs },
            CodeAtomIr { id: ctor_id.clone(), ident: "ctorFn".into(), debug_name: ".text.ctor_fn".into(), align: 4, bytes: ret.to_le_bytes().to_vec(), relocs: vec![] },
            CodeAtomIr { id: crti_id.clone(), ident: "crtiInit".into(), debug_name: ".init".into(), align: 4, bytes: [stp_fp_lr.to_le_bytes(), mov_fp_sp.to_le_bytes()].concat(), relocs: vec![] },
            CodeAtomIr { id: crtn_id.clone(), ident: "crtnInit".into(), debug_name: ".init".into(), align: 4, bytes: [ldp_fp_lr.to_le_bytes(), ret.to_le_bytes()].concat(), relocs: vec![] },
            CodeAtomIr { id: stub1_id.clone(), ident: "u1Dummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret.to_le_bytes().to_vec(), relocs: vec![] },
            CodeAtomIr { id: stub2_id.clone(), ident: "u2Dummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret.to_le_bytes().to_vec(), relocs: vec![] },
            CodeAtomIr { id: stub_overridden_id.clone(), ident: "u3Dummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret.to_le_bytes().to_vec(), relocs: vec![] },
        ],
        data: vec![DataAtomIr {
            id: init_arr_id.clone(),
            ident: "ctorInitArr".into(),
            debug_name: ".init_array.00090".into(),
            kind: DataKindIr::DataRelRo,
            align: 8,
            size: 8,
            bytes: vec![0; 8],
            relocs: vec![RelocSiteIr { offset: 0, kind: RelocKind::Abs64, target: TargetRefIr::Atom { id: ctor_id.clone(), sec_off: 0 }, addend: 0 }],
        }],
        exports: vec![
            ExportDefIr { name: "tls_reader".into(), ident: "tls_reader".into(), atom: tls_reader_id.clone(), offset: 0, weak: false },
            ExportDefIr { name: "_init".into(), ident: "init".into(), atom: crti_id.clone(), offset: 0, weak: false },
            ExportDefIr { name: "hook_a".into(), ident: "u1_hook_a".into(), atom: stub1_id.clone(), offset: 0, weak: true },
            ExportDefIr { name: "hook_a".into(), ident: "u2_hook_a".into(), atom: stub2_id.clone(), offset: 0, weak: true },
            ExportDefIr { name: "_init".into(), ident: "u3_init".into(), atom: stub_overridden_id.clone(), offset: 0, weak: true },
        ],
        skipped_tls: vec![],
    };

    let witness = match_elf_placement(
        &bundle,
        &[("rt".into(), &rt_obj), ("u1".into(), &u1_obj), ("u2".into(), &u2_obj), ("u3".into(), &u3_obj)],
        &elf_bytes,
        &["tls_reader".into(), "_init".into()],
    )
    .expect("match_elf_placement must succeed on crtn + init_array + PT_TLS + weak stubs");

    assert_eq!(witness.atom_addr[&crti_id], init_vaddr);
    assert_eq!(witness.atom_addr[&crtn_id], init_vaddr + 8);
    assert_eq!(witness.atom_addr[&init_arr_id], init_array_vaddr);
    assert_eq!(witness.atom_addr[&stub1_id], rx_vaddr + 0x24);
    assert_eq!(witness.sym_addr["tls_slot"], tp_off);
    assert_eq!(witness.sym_addr["ctor_fn"], rx_vaddr + 0x20);
    assert!(witness.stripped_atoms.contains(&stub2_id));
    assert!(witness.stripped_atoms.contains(&stub_overridden_id));
    let tls_wit = witness.pt_tls_init.as_ref().expect("PT_TLS .tdata slice must be extracted");
    assert_eq!((tls_wit.vaddr, tls_wit.size, tls_wit.is_rw), (tls_vaddr, 16, true));

    let lean = emit_elf_placement_module(
        &ElfPlacementOptions {
            prefix: "rtBin".into(),
            elf_rel_path: Some("../rt.elf".into()),
            ..Default::default()
        },
        &bundle,
        &witness,
    );
    assert!(lean.contains("@[expose] def rtBinPtTlsInitBytes : List (BitVec 8) :="));
    assert!(lean.contains("theorem rtBin_pt_tls_init_phdr_ok :"));
    assert!(lean.contains(".rawRelroSlice 0x2000 ``rtBinPtTlsInitBytes ``rtBin_pt_tls_init_phdr_ok"));
}

#[test]
fn extract_splits_padded_shf_merge_strings_and_places_shared_rodata() {
    // 1. Pure in-memory check: 8-byte-padded `.rodata.fn.str1.8` (`""` at +0, `"/dev/null"` at +8)
    // splits into two 1-byte-aligned `Rodata` atoms (`size = 1` and `size = 10`) with padding dropped.
    let mut str_bytes = vec![0u8; 8];
    str_bytes.extend_from_slice(b"/dev/null\0");
    let mut str_sec = make_sec(
        ".rodata.alpha.str1.8",
        elf::SHT_PROGBITS,
        (elf::SHF_ALLOC | elf::SHF_MERGE | elf::SHF_STRINGS) as u64,
        8,
        str_bytes.len() as u64,
        str_bytes,
        vec![],
        2,
    );
    str_sec.entsize = 1;
    let code_bytes = [
        0x9000_0000u32.to_le_bytes(),
        0x9100_0000u32.to_le_bytes(),
        0x9000_0001u32.to_le_bytes(),
        0x9100_0021u32.to_le_bytes(),
        0xd65f_03c0u32.to_le_bytes(),
    ]
    .concat();
    let code_sec = make_sec(
        ".text.alpha",
        elf::SHT_PROGBITS,
        (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
        4,
        code_bytes.len() as u64,
        code_bytes,
        vec![
            ObjReloc { offset: 0, rtype: RelocType::AdrPrelPgHi21, sym: 1, addend: 0 },
            ObjReloc { offset: 4, rtype: RelocType::AddAbsLo12Nc, sym: 1, addend: 0 },
            ObjReloc { offset: 8, rtype: RelocType::AdrPrelPgHi21, sym: 1, addend: 8 },
            ObjReloc { offset: 12, rtype: RelocType::AddAbsLo12Nc, sym: 1, addend: 8 },
        ],
        1,
    );
    let synth_obj = ObjObject {
        name: "alpha".into(),
        sections: vec![code_sec, str_sec],
        symbols: vec![
            make_sym("alpha", "alpha", SymKind::Func, SymBind::Global, SymSection::Sec(0), 0, 20),
            make_sym(".rodata.alpha.str1.8", "", SymKind::Section, SymBind::Local, SymSection::Sec(1), 0, 0),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };
    let synth_bundle = extract_atoms(&[("alpha".into(), &synth_obj)], &ExtractOptions::default()).unwrap();
    assert_eq!(synth_bundle.data.len(), 2);
    assert_eq!((synth_bundle.data[0].size, synth_bundle.data[0].align), (1, 1));
    assert_eq!((synth_bundle.data[1].size, synth_bundle.data[1].align), (10, 1));
    assert_eq!(synth_bundle.data[1].bytes, b"/dev/null\0");

    // 2. End-to-end `zig cc` static link across two units sharing merged strings and hidden weak globals.
    let Ok(zig) = find_zig_binary("any") else { return; };
    let tmp = tempfile::tempdir().unwrap();
    let a_c = tmp.path().join("a.c");
    let b_c = tmp.path().join("b.c");
    let m_c = tmp.path().join("m.c");
    let a_o = tmp.path().join("a.o");
    let b_o = tmp.path().join("b.o");
    let elf_p = tmp.path().join("ab.elf");
    std::fs::write(&a_c, "static long dummy_a; extern long __hook_x __attribute__((weak, visibility(\"hidden\"), alias(\"dummy_a\"))); const char *a_str(int q) { return q ? \"/dev/null\" : \"\"; }\n").unwrap();
    std::fs::write(&b_c, "static long dummy_b; extern long __hook_x __attribute__((weak, visibility(\"hidden\"), alias(\"dummy_b\"))); extern long __hook_y __attribute__((weak, visibility(\"hidden\"), alias(\"dummy_b\"))); const char *b_run(int q, long *out) { *out = __hook_x + __hook_y; return q ? \"/dev/null\" : \"\"; }\n").unwrap();
    std::fs::write(&m_c, "const char *a_str(int); const char *b_run(int, long *); int main(int c, char **v) { (void)v; long h = 0; const char *x = a_str(c > 1); const char *y = b_run(c > 2, &h); return (int)x[0] + (int)y[0] + (int)h; }\n").unwrap();
    for (src, dst) in [(&a_c, &a_o), (&b_c, &b_o)] {
        assert!(Command::new(&zig).arg("cc").args(NATIVE_CFLAGS).args(["-c", "-o"]).arg(dst).arg(src).status().unwrap().success());
    }
    assert!(Command::new(&zig).args(["cc", "-target", "aarch64-linux-musl", "-O2", "-static", "-Wl,--gc-sections", "-o"]).arg(&elf_p).arg(&a_o).arg(&b_o).arg(&m_c).status().unwrap().success());
    let obj_a = parse_c_object("ua", std::fs::read(&a_o).unwrap()).unwrap();
    let obj_b = parse_c_object("ub", std::fs::read(&b_o).unwrap()).unwrap();
    let bundle = extract_atoms(&[("ua".into(), &obj_a), ("ub".into(), &obj_b)], &ExtractOptions::default()).unwrap();
    let elf_bytes = std::fs::read(&elf_p).unwrap();
    let wit = match_elf_placement(&bundle, &[("ua".into(), &obj_a), ("ub".into(), &obj_b)], &elf_bytes, &["a_str".into(), "b_run".into()]).unwrap();
    assert!(wit.placed_atoms.iter().any(|aw| !aw.in_static_entries), "tail-merged string should deduplicate in StaticEntries");
}

#[test]
fn split_base_placement_fastelf_proofs_and_camel_case_slice_dedup() {
    use std::collections::BTreeMap;

    let id1 = AtomIdIr { unit: "u1".into(), idx: 0 };
    let id2 = AtomIdIr { unit: "u2".into(), idx: 0 };
    let id_ro = AtomIdIr { unit: "u1".into(), idx: 1 };
    let id_bss = AtomIdIr { unit: "u1".into(), idx: 2 };
    let ret_bytes = 0xd65f_03c0u32.to_le_bytes().to_vec();

    let bundle = AtomBundle {
        code: vec![
            CodeAtomIr {
                id: id1.clone(),
                ident: "foo_bar".into(),
                debug_name: ".text.foo_bar".into(),
                align: 4,
                bytes: ret_bytes.clone(),
                relocs: vec![],
            },
            CodeAtomIr {
                id: id2.clone(),
                ident: "fooBar".into(),
                debug_name: ".text.fooBar".into(),
                align: 4,
                bytes: ret_bytes.clone(),
                relocs: vec![],
            },
        ],
        data: vec![
            DataAtomIr {
                id: id_ro.clone(),
                ident: "roConst".into(),
                debug_name: ".rodata.roConst".into(),
                kind: DataKindIr::Rodata,
                align: 4,
                size: 4,
                bytes: vec![1, 2, 3, 4],
                relocs: vec![],
            },
            DataAtomIr {
                id: id_bss.clone(),
                ident: "bssSlot".into(),
                debug_name: ".bss.bssSlot".into(),
                kind: DataKindIr::Bss,
                align: 8,
                size: 8,
                bytes: vec![],
                relocs: vec![],
            },
        ],
        exports: vec![],
        skipped_tls: vec![],
    };

    let mut atom_addr = BTreeMap::new();
    atom_addr.insert(id1.clone(), 0x210000);
    atom_addr.insert(id2.clone(), 0x210004);
    atom_addr.insert(id_ro.clone(), 0x200200);
    atom_addr.insert(id_bss.clone(), 0x220000);

    let mut data_kinds = BTreeMap::new();
    data_kinds.insert(id_ro.clone(), DataKindIr::Rodata);
    data_kinds.insert(id_bss.clone(), DataKindIr::Bss);

    let witness = ElfPlacementWitness {
        e_entry: 0x210000,
        phdr_vaddr: 0x200040,
        phdr_mapped_ro: true,
        pt_tls_init: None,
        unwind_slices: Vec::new(),
        elf_file_size: 0x4000,
        e_phnum: 3,
        hdr_len: 64 + 56 * 3,
        hdr_bytes: vec![0u8; 64 + 56 * 3],
        data_kinds,
        atom_addr,
        sym_addr: BTreeMap::from([("_start".to_string(), 0x210000)]),
        undef_weak: BTreeSet::new(),
        got_slot: BTreeMap::new(),
        got_slots: vec![],
        veneer_at: BTreeMap::new(),
        placed_atoms: vec![
            ElfAtomWitness {
                id: id1.clone(),
                ident: "foo_bar".into(),
                is_code: true,
                vaddr: 0x210000,
                size: 4,
                data_kind: None,
                in_static_entries: true,
                slice_kind: ElfAtomSliceKind::CodePhdrSlice { file_off: 0x1000 },
                slice_bytes: ret_bytes.clone(),
            },
            ElfAtomWitness {
                id: id2.clone(),
                ident: "fooBar".into(),
                is_code: true,
                vaddr: 0x210004,
                size: 4,
                data_kind: None,
                in_static_entries: true,
                slice_kind: ElfAtomSliceKind::CodePhdrSlice { file_off: 0x1004 },
                slice_bytes: ret_bytes,
            },
            ElfAtomWitness {
                id: id_ro.clone(),
                ident: "roConst".into(),
                is_code: false,
                vaddr: 0x200200,
                size: 4,
                data_kind: Some(DataKindIr::Rodata),
                in_static_entries: true,
                slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x200 },
                slice_bytes: vec![1, 2, 3, 4],
            },
            ElfAtomWitness {
                id: id_bss.clone(),
                ident: "bssSlot".into(),
                is_code: false,
                vaddr: 0x220000,
                size: 8,
                data_kind: Some(DataKindIr::Bss),
                in_static_entries: true,
                slice_kind: ElfAtomSliceKind::BssPhdrRange,
                slice_bytes: vec![],
            },
        ],
        stripped_atoms: vec![],
    };

    let opts = ElfPlacementOptions {
        title: "Widget ELF Placement".into(),
        atoms_imports: vec!["Widget.Generated.Atoms".into()],
        namespace: Some("Widget.Generated".into()),
        prefix: "wdg".into(),
        elf_rel_path: Some("../widget.elf".into()),
        ..Default::default()
    };

    let split = emit_split_elf_placement_modules(&opts, "Widget.Generated.BasePlacement", &bundle, &witness);
    assert!(split.base_module.contains("@[expose] def wdgEntryVaddr : BitVec 64 := 0x210000#64"));
    assert!(split.base_module.contains("@[expose] def wdgPhdrVaddr : BitVec 64 := 0x200040#64"));
    assert!(split.base_module.contains("@[expose] def wdgEPhnum : Nat := 3"));
    assert!(split.base_module.contains("@[expose] def wdgElfFileSize : Nat := 16384"));
    assert!(split.base_module.contains("@[expose] def wdgPl : AtomSep.ObjLink.LinkPlacement where"));
    assert!(!split.base_module.contains("== \""));
    assert!(!split.base_module.contains("include_bytes%"));
    assert!(!split.base_module.contains("IncludeBytes"));
    assert!(!split.base_module.contains("Slice : List"));
    assert!(!split.base_module.contains("StaticConfig"));
    assert_eq!(split.base_module, {
        let mut bo = opts.clone();
        bo.title = "Widget ELF Placement (Base Placement)".into();
        emit_base_placement_module(&bo, &bundle, &witness)
    });

    assert!(split.placement_module.contains("public import ProofLib.Process.FastElf"));
    assert!(split.placement_module.contains("public import Widget.Generated.BasePlacement"));
    assert!(!split.placement_module.contains("def wdgPl : AtomSep.ObjLink.LinkPlacement"));
    assert!(split.placement_module.contains("@[expose] noncomputable def wdgFooBarSlice : List (BitVec 8) :="));
    assert!(split.placement_module.contains("@[expose] noncomputable def wdgU2FooBarSlice : List (BitVec 8) :="));
    assert!(split.placement_module.contains("set_option Elab.async true"));
    assert!(split.placement_module.contains("= true := by\n  exact AtomSep.ObjLink.fastPhdrMapsFileSlice_sound (by exact_refl_true)"));
    assert!(split.placement_module.contains("= true := by\n  exact AtomSep.ObjLink.fastCheckPhdrSliceCodeAtom_sound (by exact_refl_true)"));
    assert!(split.placement_module.contains("= true := by\n  exact AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound (by exact_refl_true)"));
    assert!(split.placement_module.contains("theorem wdg_bssSlot_bss_ok :\n    AtomSep.ObjLink.checkPhdrBssDataAtom wdgHdrBytes bssSlotAtom wdgPl = true := by\n  exact AtomSep.ObjLink.fastCheckPhdrBssDataAtom_sound (by exact_refl_true)"));
    assert!(split.placement_module.contains("@[expose] def wdgStaticConfig : AtomSep.ObjLink.StaticElfConfig where"));
    assert_eq!(
        split.placement_module,
        emit_elf_placement_module_with_base(&opts, "Widget.Generated.BasePlacement", &bundle, &witness)
    );

    // When `hdr_bytes` holds a full valid ELF64 header + phdr table (`64 + 56 * e_phnum` bytes),
    // placement emission pre-parses `PtLoads` once and discharges per-atom checks via `...WithLoads_sound`.
    let mut full_hdr = vec![0u8; 64 + 56 * 3];
    full_hdr[0..6].copy_from_slice(&[0x7f, 0x45, 0x4c, 0x46, 2, 1]);
    full_hdr[16..18].copy_from_slice(&2u16.to_le_bytes());
    full_hdr[18..20].copy_from_slice(&183u16.to_le_bytes());
    full_hdr[32..40].copy_from_slice(&64u64.to_le_bytes());
    full_hdr[54..56].copy_from_slice(&56u16.to_le_bytes());
    full_hdr[56..58].copy_from_slice(&3u16.to_le_bytes());
    for (idx, (p_flags, p_off, p_vaddr, p_filesz, p_memsz)) in [
        (4u32, 0u64, 0x200000u64, 0x1000u64, 0x1000u64),
        (5u32, 0x1000u64, 0x210000u64, 0x1000u64, 0x1000u64),
        (6u32, 0x2000u64, 0x220000u64, 0x8u64, 0x10u64),
    ]
    .into_iter()
    .enumerate()
    {
        let ph = &mut full_hdr[64 + 56 * idx..64 + 56 * (idx + 1)];
        ph[0..4].copy_from_slice(&1u32.to_le_bytes());
        ph[4..8].copy_from_slice(&p_flags.to_le_bytes());
        ph[8..16].copy_from_slice(&p_off.to_le_bytes());
        ph[16..24].copy_from_slice(&p_vaddr.to_le_bytes());
        ph[32..40].copy_from_slice(&p_filesz.to_le_bytes());
        ph[40..48].copy_from_slice(&p_memsz.to_le_bytes());
    }
    let mut full_witness = witness.clone();
    full_witness.hdr_bytes = full_hdr;
    let full_split =
        emit_split_elf_placement_modules(&opts, "Widget.Generated.BasePlacement", &bundle, &full_witness);
    assert!(full_split.placement_module.contains("@[expose] def wdgPtLoads : List AtomSep.ObjLink.ParsedPtLoad := ["));
    assert!(full_split.placement_module.contains("theorem wdg_phdr_valid :\n    AtomSep.ObjLink.ParsedPhdrValid wdgHdrBytes 3 wdgPtLoads := by\n  exact AtomSep.ObjLink.fastParsedPhdrValid_sound (by exact_refl_true)"));
    assert!(full_split.placement_module.contains("AtomSep.ObjLink.fastPhdrMapsWithLoads_sound wdg_phdr_valid (by exact_refl_true)"));
    assert!(full_split.placement_module.contains("AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound wdg_phdr_valid (by exact_refl_true)"));
    assert!(full_split.placement_module.contains("AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound wdg_phdr_valid (by exact_refl_true)"));
    assert!(full_split.placement_module.contains("AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound wdg_phdr_valid (by exact_refl_true)"));
}

#[test]
fn gc_stripped_duplicate_static_const_rodata_is_marked_stripped() {
    let Ok(zig) = find_zig_binary("any") else {
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let hdr = "struct widget_pair { unsigned long a; unsigned long b; };\n\
               static const struct widget_pair widget_zero __attribute__((used)) = {0, 0};\n";
    let a_c = tmp.path().join("a.c");
    let b_c = tmp.path().join("b.c");
    let dead_c = tmp.path().join("dead.c");
    let m_c = tmp.path().join("m.c");
    let a_o = tmp.path().join("a.o");
    let b_o = tmp.path().join("b.o");
    let dead_o = tmp.path().join("dead.o");
    let elf_p = tmp.path().join("widget.elf");
    std::fs::write(
        &a_c,
        format!("{hdr}const struct widget_pair *alpha_zero(void) {{ return &widget_zero; }}\n"),
    )
    .unwrap();
    std::fs::write(
        &b_c,
        format!("{hdr}const struct widget_pair *beta_zero(void) {{ return &widget_zero; }}\n"),
    )
    .unwrap();
    std::fs::write(
        &dead_c,
        format!("{hdr}const struct widget_pair *dead_zero(void) {{ return &widget_zero; }}\n"),
    )
    .unwrap();
    std::fs::write(
        &m_c,
        "struct widget_pair { unsigned long a; unsigned long b; };\n\
         const struct widget_pair *alpha_zero(void);\n\
         const struct widget_pair *beta_zero(void);\n\
         int main(void) { return (int)(alpha_zero()->a + beta_zero()->b); }\n",
    )
    .unwrap();
    for (src, dst) in [(&a_c, &a_o), (&b_c, &b_o), (&dead_c, &dead_o)] {
        assert!(
            Command::new(&zig)
                .arg("cc")
                .args(NATIVE_CFLAGS)
                .args(["-ffunction-sections", "-fdata-sections", "-c", "-o"])
                .arg(dst)
                .arg(src)
                .status()
                .unwrap()
                .success()
        );
    }
    assert!(
        Command::new(&zig)
            .args([
                "cc",
                "-target",
                "aarch64-linux-musl",
                "-O2",
                "-static",
                "-Wl,--gc-sections",
                "-o",
            ])
            .arg(&elf_p)
            .arg(&a_o)
            .arg(&b_o)
            .arg(&dead_o)
            .arg(&m_c)
            .status()
            .unwrap()
            .success()
    );
    let obj_a = parse_c_object("ua", std::fs::read(&a_o).unwrap()).unwrap();
    let obj_b = parse_c_object("ub", std::fs::read(&b_o).unwrap()).unwrap();
    let obj_dead = parse_c_object("udead", std::fs::read(&dead_o).unwrap()).unwrap();
    let bundle = extract_atoms(
        &[
            ("ua".into(), &obj_a),
            ("ub".into(), &obj_b),
            ("udead".into(), &obj_dead),
        ],
        &ExtractOptions::default(),
    )
    .unwrap();
    let elf_bytes = std::fs::read(&elf_p).unwrap();
    let wit = match_elf_placement(
        &bundle,
        &[
            ("ua".into(), &obj_a),
            ("ub".into(), &obj_b),
            ("udead".into(), &obj_dead),
        ],
        &elf_bytes,
        &["alpha_zero".into(), "beta_zero".into()],
    )
    .expect("GC-stripped duplicate static const rodata must not cause ambiguity");
    assert!(
        wit.stripped_atoms.iter().any(|id| id.unit == "udead"),
        "GC-stripped dead unit atoms should be marked stripped"
    );
}

#[test]
fn comdat_duplicate_groups_across_units_place_cleanly() {
    let Ok(zig) = find_zig_binary("any") else {
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    // Two C++ translation units instantiating the same inline/template COMDAT group (including a
    // switch jump-table / companion `.rodata` section), linked in reverse order (`b.o` before `a.o`)
    // so the second bundle unit wins COMDAT selection while `bind_strong_exports = true`.
    let hdr = "template <typename T>\n\
               __attribute__((noinline)) T widget_dispatch(T x) {\n\
                   switch (x & 7) {\n\
                       case 0: return x + 11;\n\
                       case 1: return x + 23;\n\
                       case 2: return x + 37;\n\
                       case 3: return x + 41;\n\
                       case 4: return x + 53;\n\
                       case 5: return x + 67;\n\
                       default: return x + 79;\n\
                   }\n\
               }\n";
    let a_cc = tmp.path().join("a.cpp");
    let b_cc = tmp.path().join("b.cpp");
    let m_c = tmp.path().join("m.c");
    let a_o = tmp.path().join("a.o");
    let b_o = tmp.path().join("b.o");
    let elf_p = tmp.path().join("comdat.elf");
    std::fs::write(
        &a_cc,
        format!("{hdr}extern \"C\" long alpha_call(long x) {{ return widget_dispatch<long>(x); }}\n"),
    )
    .unwrap();
    std::fs::write(
        &b_cc,
        format!("{hdr}extern \"C\" long beta_call(long x) {{ return widget_dispatch<long>(x + 1); }}\n"),
    )
    .unwrap();
    std::fs::write(
        &m_c,
        "long alpha_call(long);\nlong beta_call(long);\n\
         int main(int argc, char **argv) { (void)argv; return (int)(alpha_call(argc) + beta_call(argc)); }\n",
    )
    .unwrap();
    for (src, dst) in [(&a_cc, &a_o), (&b_cc, &b_o)] {
        assert!(
            Command::new(&zig)
                .args([
                    "c++",
                    "-target",
                    "aarch64-linux-musl",
                    "-O2",
                    "-fno-exceptions",
                    "-fno-rtti",
                    "-ffunction-sections",
                    "-fdata-sections",
                    "-c",
                    "-o",
                ])
                .arg(dst)
                .arg(src)
                .status()
                .unwrap()
                .success()
        );
    }
    assert!(
        Command::new(&zig)
            .args([
                "cc",
                "-target",
                "aarch64-linux-musl",
                "-O2",
                "-static",
                "-Wl,--gc-sections",
                "-o",
            ])
            .arg(&elf_p)
            .arg(&b_o)
            .arg(&a_o)
            .arg(&m_c)
            .status()
            .unwrap()
            .success()
    );
    let obj_a = parse_c_object("ua", std::fs::read(&a_o).unwrap()).unwrap();
    let obj_b = parse_c_object("ub", std::fs::read(&b_o).unwrap()).unwrap();
    assert!(
        obj_a.groups.iter().any(|g| g.is_comdat) && obj_b.groups.iter().any(|g| g.is_comdat),
        "C++ template instantiations should emit GRP_COMDAT groups"
    );
    let bundle = extract_atoms(
        &[("ua".into(), &obj_a), ("ub".into(), &obj_b)],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: std::collections::BTreeSet::new(),
        },
    )
    .unwrap();
    // Verify `SHF_GROUP` COMDAT C++ template code sections are extracted into `bundle.code`
    // (not silently skipped by section-flag classification).
    for (unit, obj) in [("ua", &obj_a), ("ub", &obj_b)] {
        let comdat_text_idxs: Vec<usize> = obj
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                (s.sh_flags & (elf::SHF_GROUP as u64)) != 0
                    && (s.sh_flags & (elf::SHF_EXECINSTR as u64)) != 0
                    && s.name.contains("widget_dispatch")
            })
            .map(|(i, _)| i)
            .collect();
        assert!(
            !comdat_text_idxs.is_empty(),
            "expected SHF_GROUP executable section for widget_dispatch in {unit}"
        );
        for idx in comdat_text_idxs {
            assert!(
                bundle
                    .code
                    .iter()
                    .any(|c| c.id.unit == unit && c.id.idx == idx),
                "SHF_GROUP COMDAT code section #{idx} in {unit} must be extracted into bundle.code"
            );
        }
    }
    let elf_bytes = std::fs::read(&elf_p).unwrap();
    let wit = match_elf_placement(
        &bundle,
        &[("ua".into(), &obj_a), ("ub".into(), &obj_b)],
        &elf_bytes,
        &["alpha_call".into(), "beta_call".into()],
    )
    .expect("duplicate COMDAT groups across units must place cleanly without stripped-atom reloc errors");
    assert!(wit.sym_addr.contains_key("alpha_call"));
    assert!(wit.sym_addr.contains_key("beta_call"));
    assert!(
        bundle
            .code
            .iter()
            .any(|c| c.debug_name.contains("widget_dispatch") && wit.atom_addr.contains_key(&c.id)),
        "winning COMDAT code atom for widget_dispatch must be placed in the ELF witness"
    );
}

#[test]
fn multi_cgu_vtable_local_twins_weak_stubs_and_discarded_eh_frame() {
    // Layout:
    //   RO PT_LOAD @ 0x200000 (file 0x0000, size 0x1000):
    //     0x200200: shared rodata `b"widget!\0"` (8B)
    //   RX PT_LOAD @ 0x210000 (file 0x1000, size 0x100):
    //     +0x00 (0x210000): alpha_run (ADRP+ADD x0 -> 0x220000 vtable; RET)
    //     +0x0c (0x21000c): beta_run  (BL mono_fn @ 0x210018; BL icf_fn @ 0x210024; RET)
    //     +0x18 (0x210018): mono_fn   (ADRP+ADD x0 -> 0x200200 rodata; RET)
    //     +0x24 (0x210024): icf_fn    (ADRP+ADD x0 -> 0x200200 rodata; RET)
    //     +0x30 (0x210030): do_init   (ADRP+ADD x0 -> 0x0 discarded `.eh_frame`; RET)
    //     +0x3c (0x21003c): dummy_a   (RET; weak `alpha_hook`)
    //     +0x40 (0x210040): dummy_b   (RET; weak `beta_hook`)
    //   RW PT_LOAD @ 0x220000 (file 0x2000, size 0x20):
    //     +0x00 (0x220000): alpha_vtable ([u64; 2] = [0x210018, 0x210024])
    let (ro_va, rx_va, rw_va) = (0x200000u64, 0x210000u64, 0x220000u64);
    let (ro_str_va, vtable_va) = (ro_va + 0x200, rw_va);
    let (alpha_va, beta_va, mono_va, icf_va, init_va, stub_a_va, stub_b_va) = (
        rx_va,
        rx_va + 0x0c,
        rx_va + 0x18,
        rx_va + 0x24,
        rx_va + 0x30,
        rx_va + 0x3c,
        rx_va + 0x40,
    );
    let (adrp_x0, add_x0, bl_t, ret) = (0x9000_0000u32, 0x9100_0000u32, 0x9400_0000u32, 0xd65f_03c0u32);
    let mut rx_bytes = vec![0u8; 0x50];
    let put_w = |buf: &mut [u8], off: usize, w: u32| buf[off..off + 4].copy_from_slice(&w.to_le_bytes());
    put_w(&mut rx_bytes, 0x00, adrp_word(adrp_x0, alpha_va, vtable_va));
    put_w(&mut rx_bytes, 0x04, lo12_word(0, add_x0, vtable_va));
    put_w(&mut rx_bytes, 0x08, ret);
    put_w(&mut rx_bytes, 0x0c, branch_word(bl_t, beta_va, mono_va));
    put_w(&mut rx_bytes, 0x10, branch_word(bl_t, beta_va + 4, icf_va));
    put_w(&mut rx_bytes, 0x14, ret);
    for (off, pc) in [(0x18usize, mono_va), (0x24usize, icf_va)] {
        put_w(&mut rx_bytes, off, adrp_word(adrp_x0, pc, ro_str_va));
        put_w(&mut rx_bytes, off + 4, lo12_word(0, add_x0, ro_str_va));
        put_w(&mut rx_bytes, off + 8, ret);
    }
    put_w(&mut rx_bytes, 0x30, adrp_word(adrp_x0, init_va, 0));
    put_w(&mut rx_bytes, 0x34, lo12_word(0, add_x0, 0));
    put_w(&mut rx_bytes, 0x38, ret);
    put_w(&mut rx_bytes, 0x3c, ret);
    put_w(&mut rx_bytes, 0x40, ret);

    let mut elf_bytes = vec![0u8; 0x1000];
    elf_bytes[0x200..0x208].copy_from_slice(b"widget!\0");
    elf_bytes.extend_from_slice(&rx_bytes);
    elf_bytes.resize(0x2000, 0);
    elf_bytes.extend_from_slice(&mono_va.to_le_bytes());
    elf_bytes.extend_from_slice(&icf_va.to_le_bytes());

    let mut strtab = vec![0u8];
    let push_s = |st: &mut Vec<u8>, s: &[u8]| -> u32 {
        let o = st.len() as u32;
        st.extend_from_slice(s);
        st.push(0);
        o
    };
    let (sh_sym, sh_str, sh_ro, sh_txt, sh_dat) = (
        push_s(&mut strtab, b".symtab"),
        push_s(&mut strtab, b".strtab"),
        push_s(&mut strtab, b".rodata"),
        push_s(&mut strtab, b".text"),
        push_s(&mut strtab, b".data.rel.ro"),
    );
    let sym_defs: &[(&[u8], u64, u8, u8, u16)] = &[
        (b"_RNvWidget_fmt", mono_va, elf::STB_LOCAL, elf::STT_FUNC, 2),
        (b"beta_icf_fn", icf_va, elf::STB_LOCAL, elf::STT_FUNC, 2),
        (b"__widget_do_init", init_va, elf::STB_LOCAL, elf::STT_FUNC, 2),
        (b"dummy", stub_a_va, elf::STB_LOCAL, elf::STT_FUNC, 2),
        (b"dummy", stub_b_va, elf::STB_LOCAL, elf::STT_FUNC, 2),
        (b"alpha_run", alpha_va, elf::STB_GLOBAL, elf::STT_FUNC, 2),
        (b"beta_run", beta_va, elf::STB_GLOBAL, elf::STT_FUNC, 2),
        (b"alpha_hook", stub_a_va, elf::STB_WEAK, elf::STT_FUNC, 2),
        (b"beta_hook", stub_b_va, elf::STB_WEAK, elf::STT_FUNC, 2),
    ];
    let sym_noffs: Vec<u32> = sym_defs.iter().map(|(n, ..)| push_s(&mut strtab, n)).collect();
    let strtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(strtab_off, 0);
    let strtab_len = strtab.len() as u64;
    elf_bytes.extend_from_slice(&strtab);
    let symtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(symtab_off, 0);
    elf_bytes.extend_from_slice(&[0u8; 24]);
    for (noff, (_, val, bind, stype, shndx)) in sym_noffs.iter().zip(sym_defs.iter()) {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&noff.to_le_bytes());
        ent[4] = (*bind << 4) | *stype;
        ent[6..8].copy_from_slice(&shndx.to_le_bytes());
        ent[8..16].copy_from_slice(&val.to_le_bytes());
        ent[16..24].copy_from_slice(&4u64.to_le_bytes());
        elf_bytes.extend_from_slice(&ent);
    }
    let symtab_len = ((1 + sym_defs.len()) * 24) as u64;
    let shoff = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(shoff, 0);
    let push_sh = |out: &mut Vec<u8>, nm: u32, ty: u32, fl: u64, va: u64, off: u64, sz: u64, lk: u32, inf: u32, es: u64| {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&nm.to_le_bytes());
        sh[4..8].copy_from_slice(&ty.to_le_bytes());
        sh[8..16].copy_from_slice(&fl.to_le_bytes());
        sh[16..24].copy_from_slice(&va.to_le_bytes());
        sh[24..32].copy_from_slice(&off.to_le_bytes());
        sh[32..40].copy_from_slice(&sz.to_le_bytes());
        sh[40..44].copy_from_slice(&lk.to_le_bytes());
        sh[44..48].copy_from_slice(&inf.to_le_bytes());
        sh[48..56].copy_from_slice(&8u64.to_le_bytes());
        sh[56..64].copy_from_slice(&es.to_le_bytes());
        out.extend_from_slice(&sh);
    };
    push_sh(&mut elf_bytes, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_ro, elf::SHT_PROGBITS, elf::SHF_ALLOC as u64, ro_str_va, 0x200, 8, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_txt, elf::SHT_PROGBITS, (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64, rx_va, 0x1000, rx_bytes.len() as u64, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_dat, elf::SHT_PROGBITS, (elf::SHF_ALLOC | elf::SHF_WRITE) as u64, rw_va, 0x2000, 16, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_str, elf::SHT_STRTAB, 0, 0, strtab_off as u64, strtab_len, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_sym, elf::SHT_SYMTAB, 0, 0, symtab_off as u64, symtab_len, 4, 6, 24);
    elf_bytes[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    elf_bytes[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    elf_bytes[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    elf_bytes[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf_bytes[24..32].copy_from_slice(&alpha_va.to_le_bytes());
    elf_bytes[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf_bytes[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf_bytes[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf_bytes[56..58].copy_from_slice(&3u16.to_le_bytes());
    elf_bytes[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[60..62].copy_from_slice(&6u16.to_le_bytes());
    elf_bytes[62..64].copy_from_slice(&4u16.to_le_bytes());
    for (idx, (fl, off, va, sz)) in [
        (elf::PF_R, 0u64, ro_va, 0x1000u64),
        (elf::PF_R | elf::PF_X, 0x1000, rx_va, rx_bytes.len() as u64),
        (elf::PF_R | elf::PF_W, 0x2000, rw_va, 16),
    ]
    .into_iter()
    .enumerate()
    {
        let b = 64 + 56 * idx;
        elf_bytes[b..b + 4].copy_from_slice(&elf::PT_LOAD.to_le_bytes());
        elf_bytes[b + 4..b + 8].copy_from_slice(&fl.to_le_bytes());
        elf_bytes[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        elf_bytes[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        elf_bytes[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        elf_bytes[b + 32..b + 40].copy_from_slice(&sz.to_le_bytes());
        elf_bytes[b + 40..b + 48].copy_from_slice(&sz.to_le_bytes());
        elf_bytes[b + 48..b + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    }
    check_multi_cgu_placement_bundle(&elf_bytes, ro_str_va, mono_va, icf_va, init_va, stub_a_va, stub_b_va);
}

fn check_multi_cgu_placement_bundle(
    elf_bytes: &[u8],
    ro_str_va: u64,
    mono_va: u64,
    icf_va: u64,
    init_va: u64,
    stub_a_va: u64,
    stub_b_va: u64,
) {
    let tpl_adrp_add_ret = [0x9000_0000u32.to_le_bytes(), 0x9100_0000u32.to_le_bytes(), 0xd65f_03c0u32.to_le_bytes()].concat();
    let tpl_bl2_ret = [0x9400_0000u32.to_le_bytes(), 0x9400_0000u32.to_le_bytes(), 0xd65f_03c0u32.to_le_bytes()].concat();
    let ret_bytes = 0xd65f_03c0u32.to_le_bytes().to_vec();
    let adrp_add_relocs = |target: TargetRefIr| vec![
        RelocSiteIr { offset: 0, kind: RelocKind::AdrpHi21, target: target.clone(), addend: 0 },
        RelocSiteIr { offset: 4, kind: RelocKind::AddLo12, target, addend: 0 },
    ];
    let id = |u: &str, idx: usize| AtomIdIr { unit: u.into(), idx };
    let (a_run, a_mono, a_icf, a_vt, a_ro) = (id("alpha", 0), id("alpha", 1), id("alpha", 2), id("alpha", 3), id("alpha", 4));
    let (b_run, b_mono, b_icf, b_ro) = (id("beta", 0), id("beta", 1), id("beta", 2), id("beta", 3));
    let (crt_init, u_a, u_b, u_dead) = (id("crt", 0), id("ua", 0), id("ub", 0), id("udead", 0));

    let mk_obj = |name: &str, syms: Vec<ObjSymbol>| ObjObject { name: name.into(), sections: vec![], symbols: syms, groups: vec![], elf_bytes: vec![] };
    let obj_alpha = mk_obj("alpha", vec![
        make_sym("alpha_run", "alpha_run", SymKind::Func, SymBind::Global, SymSection::Sec(0), 0, 12),
        make_sym("_RNvWidget_fmt", "_RNvWidget_fmt", SymKind::Func, SymBind::Local, SymSection::Sec(1), 0, 12),
        make_sym("alpha_icf_fn", "alpha_icf_fn", SymKind::Func, SymBind::Local, SymSection::Sec(2), 0, 12),
    ]);
    let obj_beta = mk_obj("beta", vec![
        make_sym("beta_run", "beta_run", SymKind::Func, SymBind::Global, SymSection::Sec(0), 0, 12),
        make_sym("_RNvWidget_fmt", "_RNvWidget_fmt", SymKind::Func, SymBind::Local, SymSection::Sec(1), 0, 12),
        make_sym("beta_icf_fn", "beta_icf_fn", SymKind::Func, SymBind::Local, SymSection::Sec(2), 0, 12),
    ]);
    let obj_crt = mk_obj("crt", vec![make_sym("__widget_do_init", "__widget_do_init", SymKind::Func, SymBind::Local, SymSection::Sec(0), 0, 12)]);
    let obj_ua = mk_obj("ua", vec![
        make_sym("dummy", "dummy", SymKind::Func, SymBind::Local, SymSection::Sec(0), 0, 4),
        make_sym("alpha_hook", "alpha_hook", SymKind::Func, SymBind::Weak, SymSection::Sec(0), 0, 4),
    ]);
    let obj_ub = mk_obj("ub", vec![
        make_sym("dummy", "dummy", SymKind::Func, SymBind::Local, SymSection::Sec(0), 0, 4),
        make_sym("beta_hook", "beta_hook", SymKind::Func, SymBind::Weak, SymSection::Sec(0), 0, 4),
    ]);
    // Dead unit has `STB_LOCAL`-only `dummy` matching both live `dummy` stub sites in `.symtab`.
    let obj_dead = mk_obj("udead", vec![make_sym("dummy", "dummy", SymKind::Func, SymBind::Local, SymSection::Sec(0), 0, 4)]);

    let bundle = AtomBundle {
        code: vec![
            CodeAtomIr { id: a_run.clone(), ident: "alphaRun".into(), debug_name: ".text.alpha_run".into(), align: 4, bytes: tpl_adrp_add_ret.clone(), relocs: adrp_add_relocs(TargetRefIr::Atom { id: a_vt.clone(), sec_off: 0 }) },
            CodeAtomIr { id: a_mono.clone(), ident: "alphaMono".into(), debug_name: ".text._RNvWidget_fmt".into(), align: 4, bytes: tpl_adrp_add_ret.clone(), relocs: adrp_add_relocs(TargetRefIr::Atom { id: a_ro.clone(), sec_off: 0 }) },
            CodeAtomIr { id: a_icf.clone(), ident: "alphaIcf".into(), debug_name: ".text.alpha_icf_fn".into(), align: 4, bytes: tpl_adrp_add_ret.clone(), relocs: adrp_add_relocs(TargetRefIr::Atom { id: a_ro.clone(), sec_off: 0 }) },
            CodeAtomIr { id: b_run.clone(), ident: "betaRun".into(), debug_name: ".text.beta_run".into(), align: 4, bytes: tpl_bl2_ret, relocs: vec![
                RelocSiteIr { offset: 0, kind: RelocKind::Call26, target: TargetRefIr::Atom { id: b_mono.clone(), sec_off: 0 }, addend: 0 },
                RelocSiteIr { offset: 4, kind: RelocKind::Call26, target: TargetRefIr::Atom { id: b_icf.clone(), sec_off: 0 }, addend: 0 },
            ] },
            CodeAtomIr { id: b_mono.clone(), ident: "betaMono".into(), debug_name: ".text._RNvWidget_fmt".into(), align: 4, bytes: tpl_adrp_add_ret.clone(), relocs: adrp_add_relocs(TargetRefIr::Atom { id: b_ro.clone(), sec_off: 0 }) },
            CodeAtomIr { id: b_icf.clone(), ident: "betaIcf".into(), debug_name: ".text.beta_icf_fn".into(), align: 4, bytes: tpl_adrp_add_ret.clone(), relocs: adrp_add_relocs(TargetRefIr::Atom { id: b_ro.clone(), sec_off: 0 }) },
            CodeAtomIr { id: crt_init.clone(), ident: "widgetDoInit".into(), debug_name: ".text.__widget_do_init".into(), align: 4, bytes: tpl_adrp_add_ret, relocs: adrp_add_relocs(TargetRefIr::Sym { name: ".eh_frame".into(), weak: false }) },
            CodeAtomIr { id: u_dead.clone(), ident: "udeadDummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret_bytes.clone(), relocs: vec![] },
            CodeAtomIr { id: u_a.clone(), ident: "uaDummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret_bytes.clone(), relocs: vec![] },
            CodeAtomIr { id: u_b.clone(), ident: "ubDummy".into(), debug_name: ".text.dummy".into(), align: 4, bytes: ret_bytes, relocs: vec![] },
        ],
        data: vec![
            DataAtomIr { id: a_vt.clone(), ident: "alphaVtable".into(), debug_name: ".data.rel.ro..Lanon.vt".into(), kind: DataKindIr::DataRelRo, align: 8, size: 16, bytes: vec![0; 16], relocs: vec![
                RelocSiteIr { offset: 0, kind: RelocKind::Abs64, target: TargetRefIr::Atom { id: a_mono.clone(), sec_off: 0 }, addend: 0 },
                RelocSiteIr { offset: 8, kind: RelocKind::Abs64, target: TargetRefIr::Atom { id: a_icf.clone(), sec_off: 0 }, addend: 0 },
            ] },
            DataAtomIr { id: a_ro.clone(), ident: "alphaRo".into(), debug_name: ".rodata..Lanon.str".into(), kind: DataKindIr::Rodata, align: 1, size: 8, bytes: b"widget!\0".to_vec(), relocs: vec![] },
            DataAtomIr { id: b_ro.clone(), ident: "betaRo".into(), debug_name: ".rodata..Lanon.str".into(), kind: DataKindIr::Rodata, align: 1, size: 8, bytes: b"widget!\0".to_vec(), relocs: vec![] },
        ],
        exports: vec![
            ExportDefIr { name: "alpha_run".into(), ident: "alpha_run".into(), atom: a_run.clone(), offset: 0, weak: false },
            ExportDefIr { name: "beta_run".into(), ident: "beta_run".into(), atom: b_run.clone(), offset: 0, weak: false },
            ExportDefIr { name: "alpha_hook".into(), ident: "alpha_hook".into(), atom: u_a.clone(), offset: 0, weak: true },
            ExportDefIr { name: "beta_hook".into(), ident: "beta_hook".into(), atom: u_b.clone(), offset: 0, weak: true },
        ],
        skipped_tls: vec![],
    };

    let units = [("alpha".into(), &obj_alpha), ("beta".into(), &obj_beta), ("crt".into(), &obj_crt), ("udead".into(), &obj_dead), ("ua".into(), &obj_ua), ("ub".into(), &obj_ub)];
    let wit = match_elf_placement(&bundle, &units, elf_bytes, &["alpha_run".into(), "beta_run".into()])
        .expect("multi-CGU vtable twins, multi-weak dummy stubs, and discarded .eh_frame must place cleanly");
    assert_eq!(wit.atom_addr[&a_mono], mono_va);
    assert_eq!(wit.atom_addr[&b_mono], mono_va);
    assert_eq!(wit.atom_addr[&a_icf], icf_va);
    assert_eq!(wit.atom_addr[&b_icf], icf_va);
    assert_eq!(wit.atom_addr[&a_ro], ro_str_va);
    assert_eq!(wit.atom_addr[&b_ro], ro_str_va);
    assert_eq!(wit.atom_addr[&crt_init], init_va);
    assert_eq!(wit.sym_addr[".eh_frame"], 0);
    assert_eq!(wit.atom_addr[&u_a], stub_a_va);
    assert_eq!(wit.atom_addr[&u_b], stub_b_va);
    assert!(wit.stripped_atoms.contains(&u_dead), "GC-stripped local-only dummy stub must be marked stripped");

    let lean = emit_elf_placement_module(&ElfPlacementOptions { prefix: "wdg".into(), elf_rel_path: Some("../widget.elf".into()), ..Default::default() }, &bundle, &wit);
    assert!(lean.contains("theorem wdg_alphaMono_slice_ok :"));
    assert!(lean.contains("theorem wdg_betaMono_slice_ok :"));
    assert!(lean.contains("theorem wdg_alphaIcf_slice_ok :"));
    assert!(lean.contains("theorem wdg_betaIcf_slice_ok :"));
    assert_eq!(lean.matches(&format!("vaddr := 0x{mono_va:x}#64")).count(), 1, "StaticEntries must deduplicate exact-twin code VMA");
    assert_eq!(lean.matches(&format!("vaddr := 0x{icf_va:x}#64")).count(), 1, "StaticEntries must deduplicate ICF code VMA");
    assert_eq!(lean.matches(&format!("vaddr := 0x{ro_str_va:x}#64")).count(), 1, "StaticEntries must deduplicate shared rodata VMA");
}

fn build_synthetic_tlsie_elf64(
    rx_vaddr: u64,
    rx_bytes: &[u8],
    rw_vaddr: u64,
    rw_bytes: &[u8],
    syms: &[(&[u8], u64, u8, u8, u16)],
) -> Vec<u8> {
    let e_phnum = 3u16;
    let mut elf_bytes = vec![0u8; 0x1000];
    let rx_off = elf_bytes.len() as u64;
    elf_bytes.extend_from_slice(rx_bytes);
    elf_bytes.resize(0x2000, 0);
    let rw_off = elf_bytes.len() as u64;
    elf_bytes.extend_from_slice(rw_bytes);

    let mut strtab = vec![0u8];
    let push_s = |st: &mut Vec<u8>, s: &[u8]| -> u32 {
        let o = st.len() as u32;
        st.extend_from_slice(s);
        st.push(0);
        o
    };
    let sh_symtab = push_s(&mut strtab, b".symtab");
    let sh_strtab = push_s(&mut strtab, b".strtab");
    let sh_text = push_s(&mut strtab, b".text");
    let sh_data = push_s(&mut strtab, b".data");
    let sh_tbss = push_s(&mut strtab, b".tbss");
    let sym_noffs: Vec<u32> = syms.iter().map(|(n, ..)| push_s(&mut strtab, n)).collect();

    let strtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(strtab_off, 0);
    let strtab_len = strtab.len() as u64;
    elf_bytes.extend_from_slice(&strtab);

    let symtab_off = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(symtab_off, 0);
    elf_bytes.extend_from_slice(&[0u8; 24]);
    let mut first_global = 1u32;
    for (_, _, bind, ..) in syms {
        if *bind == elf::STB_LOCAL {
            first_global += 1;
        }
    }
    for (noff, (_, val, bind, stype, shndx)) in sym_noffs.iter().zip(syms.iter()) {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&noff.to_le_bytes());
        ent[4] = (*bind << 4) | *stype;
        ent[6..8].copy_from_slice(&shndx.to_le_bytes());
        ent[8..16].copy_from_slice(&val.to_le_bytes());
        ent[16..24].copy_from_slice(&8u64.to_le_bytes());
        elf_bytes.extend_from_slice(&ent);
    }
    let symtab_len = ((1 + syms.len()) * 24) as u64;
    let shoff = (elf_bytes.len() + 7) & !7;
    elf_bytes.resize(shoff, 0);

    let push_sh = |out: &mut Vec<u8>,
                   name: u32,
                   ty: u32,
                   flags: u64,
                   addr: u64,
                   off: u64,
                   sz: u64,
                   link: u32,
                   info: u32,
                   es: u64| {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&name.to_le_bytes());
        sh[4..8].copy_from_slice(&ty.to_le_bytes());
        sh[8..16].copy_from_slice(&flags.to_le_bytes());
        sh[16..24].copy_from_slice(&addr.to_le_bytes());
        sh[24..32].copy_from_slice(&off.to_le_bytes());
        sh[32..40].copy_from_slice(&sz.to_le_bytes());
        sh[40..44].copy_from_slice(&link.to_le_bytes());
        sh[44..48].copy_from_slice(&info.to_le_bytes());
        sh[48..56].copy_from_slice(&8u64.to_le_bytes());
        sh[56..64].copy_from_slice(&es.to_le_bytes());
        out.extend_from_slice(&sh);
    };
    let rx_flags = (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64;
    let rw_flags = (elf::SHF_ALLOC | elf::SHF_WRITE) as u64;
    // 0=null, 1=.text, 2=.data, 3=.tbss, 4=.strtab, 5=.symtab
    push_sh(&mut elf_bytes, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_text, elf::SHT_PROGBITS, rx_flags, rx_vaddr, rx_off, rx_bytes.len() as u64, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_data, elf::SHT_PROGBITS, rw_flags, rw_vaddr, rw_off, rw_bytes.len() as u64, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_tbss, elf::SHT_NOBITS, rw_flags | (elf::SHF_TLS as u64), rw_vaddr, rw_off, 0x20000, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_strtab, elf::SHT_STRTAB, 0, 0, strtab_off as u64, strtab_len, 0, 0, 0);
    push_sh(&mut elf_bytes, sh_symtab, elf::SHT_SYMTAB, 0, 0, symtab_off as u64, symtab_len, 4, first_global, 24);

    elf_bytes[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    elf_bytes[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    elf_bytes[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    elf_bytes[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf_bytes[24..32].copy_from_slice(&rx_vaddr.to_le_bytes());
    elf_bytes[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf_bytes[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf_bytes[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf_bytes[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    elf_bytes[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf_bytes[60..62].copy_from_slice(&6u16.to_le_bytes());
    elf_bytes[62..64].copy_from_slice(&4u16.to_le_bytes());

    let write_ph = |out: &mut [u8], idx: usize, ty: u32, fl: u32, off: u64, va: u64, fsz: u64, msz: u64, al: u64| {
        let b = 64 + 56 * idx;
        out[b..b + 4].copy_from_slice(&ty.to_le_bytes());
        out[b + 4..b + 8].copy_from_slice(&fl.to_le_bytes());
        out[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        out[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        out[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        out[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
        out[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
        out[b + 48..b + 56].copy_from_slice(&al.to_le_bytes());
    };
    write_ph(&mut elf_bytes, 0, elf::PT_LOAD, elf::PF_R | elf::PF_X, rx_off, rx_vaddr, rx_bytes.len() as u64, rx_bytes.len() as u64, 0x1000);
    write_ph(&mut elf_bytes, 1, elf::PT_LOAD, elf::PF_R | elf::PF_W, rw_off, rw_vaddr, rw_bytes.len() as u64, rw_bytes.len() as u64, 0x1000);
    write_ph(&mut elf_bytes, 2, elf::PT_TLS, elf::PF_R, rw_off, rw_vaddr, 0, 0x20000, 8);
    elf_bytes
}

#[test]
fn tlsie_adjacent_pair_split_scheduled_unrelaxed_got_and_negative_checks() {
    use crate::untrusted_atoms::aarch64_reloc::{
        tls_ie_in_range, tlsie_movk_word, tlsie_movz_word,
    };

    assert!(tls_ie_in_range(0));
    assert!(tls_ie_in_range(0xffff_ffff));
    assert!(!tls_ie_in_range(1u64 << 32));

    let rx_vaddr = 0x0040_0000u64;
    let rw_vaddr = 0x0042_0000u64;
    let ret = 0xd65f_03c0u32;
    let mrs_x9_tpidr = 0xd53b_d049u32;

    // (a) Adjacent `TLSIE` pairs:
    //   - `KEYS` (`st_value = 0x40` -> `tpoff = 0x10 + 0x40 = 0x50`):
    //     `0x9000_0008` (`adrp x8, :gottprel:KEYS`) + `0xf940_0108` (`ldr x8, [x8, :gottprel_lo12:KEYS]`)
    //     relaxed to `0xd2a0_0008` (`movz x8, #0, lsl #16`) + `0xf280_0a08` (`movk x8, #0x50`).
    //   - `FAR_TLS` (`st_value = 0x1_2330` -> `tpoff = 0x10 + 0x1_2330 = 0x1_2340`, `hi16 = 1`):
    //     `0x9000_000a` + `0xf940_014a` relaxed to `0xd2a0_002a` + `0xf284_680a`.
    let w0_x8 = 0x9000_0008u32;
    let w1_x8 = 0xf940_0108u32;
    let keys_tpoff = 0x50u64;
    assert_eq!(tlsie_movz_word(w0_x8, keys_tpoff), 0xd2a0_0008);
    assert_eq!(tlsie_movk_word(w1_x8, keys_tpoff), 0xf280_0a08);

    let w0_x10 = 0x9000_000au32;
    let w1_x10 = 0xf940_014au32;
    let far_tpoff = 0x0001_2340u64;
    assert_eq!(tlsie_movz_word(w0_x10, far_tpoff), 0xd2a0_002a);
    assert_eq!(tlsie_movk_word(w1_x10, far_tpoff), 0xf284_680a);

    let put_w = |buf: &mut [u8], off: usize, w: u32| {
        buf[off..off + 4].copy_from_slice(&w.to_le_bytes());
    };

    // Function 1 (`adj_tls` at +0x00, 20 bytes): two adjacent IE->LE relaxed pairs + RET
    // Function 2 (`split_tls` at +0x20, 16 bytes): non-adjacent IE->LE (`ADRP` + `MRS` + `LDR` + `RET`)
    let mut rx_relaxed = vec![0u8; 0x30];
    put_w(&mut rx_relaxed, 0x00, 0xd2a0_0008);
    put_w(&mut rx_relaxed, 0x04, 0xf280_0a08);
    put_w(&mut rx_relaxed, 0x08, 0xd2a0_002a);
    put_w(&mut rx_relaxed, 0x0c, 0xf284_680a);
    put_w(&mut rx_relaxed, 0x10, ret);

    // (b) Split / scheduled `TLSIE` + `MRS x9, TPIDR_EL0` + `TLSIE` relaxed per-word:
    put_w(&mut rx_relaxed, 0x20, 0xd2a0_0008);
    put_w(&mut rx_relaxed, 0x24, mrs_x9_tpidr);
    put_w(&mut rx_relaxed, 0x28, 0xf280_0a08);
    put_w(&mut rx_relaxed, 0x2c, ret);

    let syms_relaxed: &[(&[u8], u64, u8, u8, u16)] = &[
        (b"adj_tls", rx_vaddr, elf::STB_GLOBAL, elf::STT_FUNC, 1),
        (b"split_tls", rx_vaddr + 0x20, elf::STB_GLOBAL, elf::STT_FUNC, 1),
        (b"KEYS", 0x40, elf::STB_GLOBAL, elf::STT_TLS, 3),
        (b"FAR_TLS", 0x0001_2330, elf::STB_GLOBAL, elf::STT_TLS, 3),
    ];
    let elf_relaxed = build_synthetic_tlsie_elf64(rx_vaddr, &rx_relaxed, rw_vaddr, &[0u8; 8], syms_relaxed);

    let adj_id = AtomIdIr { unit: "u".into(), idx: 0 };
    let split_id = AtomIdIr { unit: "u".into(), idx: 1 };
    let keys_ref = TargetRefIr::Sym { name: "KEYS".into(), weak: false };
    let far_ref = TargetRefIr::Sym { name: "FAR_TLS".into(), weak: false };

    let adj_unreloc = [w0_x8, w1_x8, w0_x10, w1_x10, ret]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let split_unreloc = [w0_x8, mrs_x9_tpidr, w1_x8, ret]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();

    let bundle_relaxed = AtomBundle {
        code: vec![
            CodeAtomIr {
                id: adj_id.clone(),
                ident: "adjTls".into(),
                debug_name: ".text.adj_tls".into(),
                align: 4,
                bytes: adj_unreloc.clone(),
                relocs: vec![
                    RelocSiteIr { offset: 0x00, kind: RelocKind::TlsieAdrGottprelPage21, target: keys_ref.clone(), addend: 0 },
                    RelocSiteIr { offset: 0x04, kind: RelocKind::TlsieLd64GottprelLo12Nc, target: keys_ref.clone(), addend: 0 },
                    RelocSiteIr { offset: 0x08, kind: RelocKind::TlsieAdrGottprelPage21, target: far_ref.clone(), addend: 0 },
                    RelocSiteIr { offset: 0x0c, kind: RelocKind::TlsieLd64GottprelLo12Nc, target: far_ref.clone(), addend: 0 },
                ],
            },
            CodeAtomIr {
                id: split_id.clone(),
                ident: "splitTls".into(),
                debug_name: ".text.split_tls".into(),
                align: 4,
                bytes: split_unreloc,
                relocs: vec![
                    RelocSiteIr { offset: 0x00, kind: RelocKind::TlsieAdrGottprelPage21, target: keys_ref.clone(), addend: 0 },
                    RelocSiteIr { offset: 0x08, kind: RelocKind::TlsieLd64GottprelLo12Nc, target: keys_ref.clone(), addend: 0 },
                ],
            },
        ],
        data: vec![],
        exports: vec![
            ExportDefIr { name: "adj_tls".into(), ident: "adj_tls".into(), atom: adj_id.clone(), offset: 0, weak: false },
            ExportDefIr { name: "split_tls".into(), ident: "split_tls".into(), atom: split_id.clone(), offset: 0, weak: false },
        ],
        skipped_tls: vec![],
    };

    let wit_relaxed = match_elf_placement(
        &bundle_relaxed,
        &[],
        &elf_relaxed,
        &["adj_tls".into(), "split_tls".into()],
    )
    .expect("IE->LE relaxed adjacent and split TLSIE sequences must place cleanly");
    assert_eq!(wit_relaxed.sym_addr["KEYS"], keys_tpoff);
    assert_eq!(wit_relaxed.sym_addr["FAR_TLS"], far_tpoff);
    assert!(wit_relaxed.got_slot.is_empty(), "relaxed IE->LE must not record GOT slots");
    assert!(wit_relaxed.got_slots.is_empty());

    // (c) Unrelaxed `TLSIE` pair backed by an 8-byte `.got` slot holding `tpoff`:
    let got_slot_addr = rw_vaddr;
    let mut rx_unrelaxed = vec![0u8; 0x10];
    put_w(&mut rx_unrelaxed, 0x00, adrp_word(w0_x8, rx_vaddr, got_slot_addr));
    put_w(&mut rx_unrelaxed, 0x04, lo12_word(3, w1_x8, got_slot_addr));
    put_w(&mut rx_unrelaxed, 0x08, ret);
    let mut rw_got = [0u8; 8];
    rw_got.copy_from_slice(&keys_tpoff.to_le_bytes());
    let syms_unrelaxed: &[(&[u8], u64, u8, u8, u16)] = &[
        (b"ie_got_fn", rx_vaddr, elf::STB_GLOBAL, elf::STT_FUNC, 1),
        (b"KEYS", 0x40, elf::STB_GLOBAL, elf::STT_TLS, 3),
    ];
    let elf_unrelaxed = build_synthetic_tlsie_elf64(rx_vaddr, &rx_unrelaxed, rw_vaddr, &rw_got, syms_unrelaxed);

    let ie_got_id = AtomIdIr { unit: "u".into(), idx: 0 };
    let bundle_unrelaxed = AtomBundle {
        code: vec![CodeAtomIr {
            id: ie_got_id.clone(),
            ident: "ieGotFn".into(),
            debug_name: ".text.ie_got_fn".into(),
            align: 4,
            bytes: [w0_x8, w1_x8, ret].into_iter().flat_map(u32::to_le_bytes).collect(),
            relocs: vec![
                RelocSiteIr { offset: 0x00, kind: RelocKind::TlsieAdrGottprelPage21, target: keys_ref.clone(), addend: 0 },
                RelocSiteIr { offset: 0x04, kind: RelocKind::TlsieLd64GottprelLo12Nc, target: keys_ref.clone(), addend: 0 },
            ],
        }],
        data: vec![],
        exports: vec![ExportDefIr {
            name: "ie_got_fn".into(),
            ident: "ie_got_fn".into(),
            atom: ie_got_id,
            offset: 0,
            weak: false,
        }],
        skipped_tls: vec![],
    };

    let wit_unrelaxed = match_elf_placement(&bundle_unrelaxed, &[], &elf_unrelaxed, &["ie_got_fn".into()])
        .expect("unrelaxed TLSIE backed by .got slot holding tpoff must place cleanly");
    assert_eq!(wit_unrelaxed.got_slot.get(&keys_ref), Some(&got_slot_addr));
    assert_eq!(wit_unrelaxed.got_slots.len(), 1);
    assert_eq!(wit_unrelaxed.got_slots[0].vaddr, got_slot_addr);
    let lean_unrelaxed = emit_elf_placement_module(
        &ElfPlacementOptions {
            prefix: "tlsGot".into(),
            elf_rel_path: Some("../widget.elf".into()),
            ..Default::default()
        },
        &bundle_unrelaxed,
        &wit_unrelaxed,
    );
    assert!(lean_unrelaxed.contains(".gotSlot 0x2000 true"));
    assert!(lean_unrelaxed.contains("gotSlot t :="));

    // (d) Negative checks: corrupted `MOVK` immediate or `Rd` must fail `match_elf_placement`.
    let mut rx_bad_imm = rx_relaxed.clone();
    put_w(&mut rx_bad_imm, 0x04, 0xf280_0a28); // wrong imm16 (`0x51` instead of `0x50`)
    let elf_bad_imm = build_synthetic_tlsie_elf64(rx_vaddr, &rx_bad_imm, rw_vaddr, &[0u8; 8], syms_relaxed);
    assert!(
        match_elf_placement(&bundle_relaxed, &[], &elf_bad_imm, &["adj_tls".into(), "split_tls".into()]).is_err(),
        "corrupted MOVK immediate in adjacent TLSIE pair must be rejected"
    );

    let mut rx_bad_rd = rx_relaxed.clone();
    put_w(&mut rx_bad_rd, 0x04, 0xf280_0a09); // wrong Rd (`x9` instead of `x8`)
    let elf_bad_rd = build_synthetic_tlsie_elf64(rx_vaddr, &rx_bad_rd, rw_vaddr, &[0u8; 8], syms_relaxed);
    assert!(
        match_elf_placement(&bundle_relaxed, &[], &elf_bad_rd, &["adj_tls".into(), "split_tls".into()]).is_err(),
        "corrupted MOVK Rd in adjacent TLSIE pair must be rejected"
    );

    let mut rx_bad_split = rx_relaxed.clone();
    put_w(&mut rx_bad_split, 0x28, 0xf280_0a09); // wrong Rd in split per-word MOVK
    let elf_bad_split = build_synthetic_tlsie_elf64(rx_vaddr, &rx_bad_split, rw_vaddr, &[0u8; 8], syms_relaxed);
    assert!(
        match_elf_placement(&bundle_relaxed, &[], &elf_bad_split, &["adj_tls".into(), "split_tls".into()]).is_err(),
        "corrupted MOVK Rd in split TLSIE relocation must be rejected"
    );
}

#[test]
fn large_rodata_placement_scales_heartbeats_and_rec_depth_cleanly() {
    let ro_151k_len: usize = 151_552;
    let ro_300k_len: usize = 300_000;
    let ro_small_len: usize = 128;
    let id_small = AtomIdIr { unit: "u".into(), idx: 0 };
    let id_151k = AtomIdIr { unit: "u".into(), idx: 1 };
    let id_300k = AtomIdIr { unit: "u".into(), idx: 2 };
    let id_reloc_151k = AtomIdIr { unit: "u".into(), idx: 3 };

    let bundle = AtomBundle {
        code: vec![],
        data: vec![
            DataAtomIr {
                id: id_small.clone(),
                ident: "smallTbl".into(),
                debug_name: ".rodata.small_tbl".into(),
                kind: DataKindIr::Rodata,
                align: 16,
                size: ro_small_len as u64,
                bytes: vec![0x11; ro_small_len],
                relocs: vec![],
            },
            DataAtomIr {
                id: id_151k.clone(),
                ident: "precomputedTbl".into(),
                debug_name: ".rodata.precomputed_tbl".into(),
                kind: DataKindIr::Rodata,
                align: 64,
                size: ro_151k_len as u64,
                bytes: vec![0x22; ro_151k_len],
                relocs: vec![],
            },
            DataAtomIr {
                id: id_300k.clone(),
                ident: "hugeTbl".into(),
                debug_name: ".rodata.huge_tbl".into(),
                kind: DataKindIr::Rodata,
                align: 64,
                size: ro_300k_len as u64,
                bytes: vec![0x33; ro_300k_len],
                relocs: vec![],
            },
            DataAtomIr {
                id: id_reloc_151k.clone(),
                ident: "relocTbl".into(),
                debug_name: ".rodata.reloc_tbl".into(),
                kind: DataKindIr::Rodata,
                align: 8,
                size: ro_151k_len as u64,
                bytes: vec![0x00; ro_151k_len],
                relocs: vec![RelocSiteIr {
                    offset: 0,
                    kind: RelocKind::Abs64,
                    target: TargetRefIr::Atom { id: id_small.clone(), sec_off: 0 },
                    addend: 0,
                }],
            },
        ],
        exports: vec![],
        skipped_tls: vec![],
    };

    // Atom module emission scales `maxHeartbeats` for `include_bytes%` slices > 64 KiB,
    // leaving <= 64 KiB atoms unchanged.
    let atoms_emitted = emit_atoms_module(
        &EmitAtomsOptions {
            bin_file_name: Some("widget_atoms.bin".into()),
            ..Default::default()
        },
        &bundle,
    );
    assert!(atoms_emitted.bin_bytes.is_some());
    assert!(
        !atoms_emitted
            .lean_src
            .contains("set_option maxHeartbeats 400000 in\n@[expose] def smallTblAtom"),
        "small <= 64 KiB atom must not emit redundant maxHeartbeats override"
    );
    assert!(
        atoms_emitted
            .lean_src
            .contains("set_option maxHeartbeats 606208 in\n@[expose] def precomputedTblAtom : AtomSep.ObjLink.ObjDataAtom :="),
        "151,552-byte atom must scale maxHeartbeats for include_bytes%"
    );
    assert!(
        atoms_emitted
            .lean_src
            .contains("set_option maxHeartbeats 1212416 in\n@[expose] def hugeTblAtom : AtomSep.ObjLink.ObjDataAtom :="),
        "300,000-byte atom must scale maxHeartbeats for include_bytes%"
    );

    // Valid ELF64 header with one PF_R PT_LOAD covering all four tables.
    let mut full_hdr = vec![0u8; 64 + 56];
    full_hdr[0..6].copy_from_slice(&[0x7f, 0x45, 0x4c, 0x46, 2, 1]);
    full_hdr[16..18].copy_from_slice(&2u16.to_le_bytes());
    full_hdr[18..20].copy_from_slice(&183u16.to_le_bytes());
    full_hdr[32..40].copy_from_slice(&64u64.to_le_bytes());
    full_hdr[54..56].copy_from_slice(&56u16.to_le_bytes());
    full_hdr[56..58].copy_from_slice(&1u16.to_le_bytes());
    let ph = &mut full_hdr[64..120];
    ph[0..4].copy_from_slice(&1u32.to_le_bytes());
    ph[4..8].copy_from_slice(&4u32.to_le_bytes());
    ph[8..16].copy_from_slice(&0u64.to_le_bytes());
    ph[16..24].copy_from_slice(&0x400000u64.to_le_bytes());
    ph[32..40].copy_from_slice(&0x100000u64.to_le_bytes());
    ph[40..48].copy_from_slice(&0x100000u64.to_le_bytes());

    let witness = ElfPlacementWitness {
        e_entry: 0x401000,
        phdr_vaddr: 0x400040,
        phdr_mapped_ro: false,
        pt_tls_init: None,
        unwind_slices: Vec::new(),
        elf_file_size: 0x100000,
        e_phnum: 1,
        hdr_len: full_hdr.len(),
        hdr_bytes: full_hdr,
        data_kinds: std::collections::BTreeMap::from([
            (id_small.clone(), DataKindIr::Rodata),
            (id_151k.clone(), DataKindIr::Rodata),
            (id_300k.clone(), DataKindIr::Rodata),
            (id_reloc_151k.clone(), DataKindIr::Rodata),
        ]),
        atom_addr: std::collections::BTreeMap::from([
            (id_small.clone(), 0x401000),
            (id_151k.clone(), 0x402000),
            (id_300k.clone(), 0x430000),
            (id_reloc_151k.clone(), 0x480000),
        ]),
        sym_addr: std::collections::BTreeMap::new(),
        undef_weak: BTreeSet::new(),
        got_slot: std::collections::BTreeMap::new(),
        got_slots: vec![],
        veneer_at: std::collections::BTreeMap::new(),
        placed_atoms: vec![
            ElfAtomWitness {
                id: id_small,
                ident: "smallTbl".into(),
                is_code: false,
                data_kind: Some(DataKindIr::Rodata),
                vaddr: 0x401000,
                size: ro_small_len as u64,
                slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x1000 },
                slice_bytes: vec![0x11; ro_small_len],
                in_static_entries: true,
            },
            ElfAtomWitness {
                id: id_151k,
                ident: "precomputedTbl".into(),
                is_code: false,
                data_kind: Some(DataKindIr::Rodata),
                vaddr: 0x402000,
                size: ro_151k_len as u64,
                slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x2000 },
                slice_bytes: vec![0x22; ro_151k_len],
                in_static_entries: true,
            },
            ElfAtomWitness {
                id: id_300k,
                ident: "hugeTbl".into(),
                is_code: false,
                data_kind: Some(DataKindIr::Rodata),
                vaddr: 0x430000,
                size: ro_300k_len as u64,
                slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x30000 },
                slice_bytes: vec![0x33; ro_300k_len],
                in_static_entries: true,
            },
            ElfAtomWitness {
                id: id_reloc_151k,
                ident: "relocTbl".into(),
                is_code: false,
                data_kind: Some(DataKindIr::Rodata),
                vaddr: 0x480000,
                size: ro_151k_len as u64,
                slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x80000 },
                slice_bytes: vec![0x00; ro_151k_len],
                in_static_entries: true,
            },
        ],
        stripped_atoms: vec![],
    };

    let placement_lean = emit_elf_placement_module(
        &ElfPlacementOptions {
            prefix: "wdg".into(),
            elf_rel_path: Some("../widget.elf".into()),
            ..Default::default()
        },
        &bundle,
        &witness,
    );
    // Large `include_bytes%` slices scale `maxHeartbeats`; small slices do not.
    assert!(placement_lean.contains(
        "\n@[expose] noncomputable def wdgSmallTblSlice : List (BitVec 8) :=\n  include_bytes% \"../widget.elf\" 0x1000 128"
    ));
    assert!(placement_lean.contains(
        "set_option maxHeartbeats 606208 in\n@[expose] noncomputable def wdgPrecomputedTblSlice : List (BitVec 8) :=\n  include_bytes% \"../widget.elf\" 0x2000 151552"
    ));
    assert!(placement_lean.contains(
        "set_option maxHeartbeats 1212416 in\n@[expose] noncomputable def wdgHugeTblSlice : List (BitVec 8) :=\n  include_bytes% \"../widget.elf\" 0x30000 300000"
    ));
    // Relocation-free 151,552-byte ROData relies on O(log N) `fastMatchBytes` (no extra `maxRecDepth`).
    assert!(placement_lean.contains(
        "\ntheorem wdg_precomputedTbl_slice_ok :\n    AtomSep.ObjLink.checkPhdrSliceRODataAtom wdgHdrBytes 0x2000 precomputedTblAtom wdgPl wdgPrecomputedTblSlice = true := by\n  exact AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound wdg_phdr_valid (by exact_refl_true)"
    ));
    // Relocation-free >256 KiB ROData adds `maxHeartbeats` guard on the theorem.
    assert!(placement_lean.contains(
        "set_option maxHeartbeats 1200000 in\ntheorem wdg_hugeTbl_slice_ok :"
    ));
    // Relocated 151,552-byte ROData falls back to `fastDataBytesLoop` and adds `maxRecDepth` guard.
    assert!(placement_lean.contains(
        "set_option maxRecDepth 671744 in\ntheorem wdg_relocTbl_slice_ok :"
    ));

    // Also verify `CodePhdrAndRealizes` > 64 KiB guards both `_phdr_ok` and `_realizes_ok`,
    // and relocation-free ROData > 16 MiB scales `maxRecDepth` past `fastLenBytes`'s 16 MiB cap.
    let id_big_code = AtomIdIr { unit: "u".into(), idx: 10 };
    let id_over_16m = AtomIdIr { unit: "u".into(), idx: 11 };
    let extra_bundle = AtomBundle {
        code: vec![],
        data: vec![DataAtomIr {
            id: id_over_16m.clone(),
            ident: "over16mTbl".into(),
            debug_name: ".rodata.over16m".into(),
            kind: DataKindIr::Rodata,
            align: 64,
            size: 16 * 1024 * 1024 + 4096,
            bytes: vec![0x44; 16 * 1024 * 1024 + 4096],
            relocs: vec![],
        }],
        exports: vec![],
        skipped_tls: vec![],
    };
    let mut extra_wit = witness.clone();
    extra_wit.placed_atoms = vec![
        ElfAtomWitness {
            id: id_big_code.clone(),
            ident: "bigVeneerFn".into(),
            is_code: true,
            data_kind: None,
            vaddr: 0x500000,
            size: 80_000,
            slice_kind: ElfAtomSliceKind::CodePhdrAndRealizes { file_off: 0x10000 },
            slice_bytes: vec![],
            in_static_entries: true,
        },
        ElfAtomWitness {
            id: id_over_16m,
            ident: "over16mTbl".into(),
            is_code: false,
            data_kind: Some(DataKindIr::Rodata),
            vaddr: 0x600000,
            size: 16 * 1024 * 1024 + 4096,
            slice_kind: ElfAtomSliceKind::RoDataPhdrSlice { file_off: 0x20000 },
            slice_bytes: vec![],
            in_static_entries: true,
        },
    ];
    let extra_lean = emit_elf_placement_module(
        &ElfPlacementOptions {
            prefix: "wdg".into(),
            elf_rel_path: Some("../widget.elf".into()),
            ..Default::default()
        },
        &extra_bundle,
        &extra_wit,
    );
    assert!(extra_lean.contains(
        "set_option maxRecDepth 225536 in\ntheorem wdg_bigVeneerFn_phdr_ok :"
    ));
    assert!(extra_lean.contains(
        "set_option maxRecDepth 225536 in\ntheorem wdg_bigVeneerFn_realizes_ok :"
    ));
    assert!(extra_lean.contains(
        "set_option maxRecDepth 81920 in\nset_option maxHeartbeats 67125248 in\ntheorem wdg_over16mTbl_slice_ok :"
    ));
}

#[test]
fn cxx_demangle_distinguishes_itanium_cpp_from_rust_and_c() {
    // Standard Itanium C++ operators, STL template methods, vtables, and guard variables.
    assert!(is_itanium_cpp_symbol("_Znwm"));
    assert_eq!(
        demangle_cpp_full("_Znwm").as_deref(),
        Some("operator new(unsigned long)")
    );
    assert_eq!(demangle_cpp_short("_Znwm").as_deref(), Some("operator_new"));
    assert_eq!(display_cpp_or_raw("_Znwm"), "operator new(unsigned long)");

    assert!(is_itanium_cpp_symbol("_ZdlPvm"));
    assert_eq!(
        demangle_cpp_full("_ZdlPvm").as_deref(),
        Some("operator delete(void*, unsigned long)")
    );
    assert_eq!(
        demangle_cpp_short("_ZdlPvm").as_deref(),
        Some("operator_delete")
    );

    let stl_sym = "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc";
    assert!(is_itanium_cpp_symbol(stl_sym));
    let stl_full = demangle_cpp_full(stl_sym).expect("demangle libc++ basic_string::push_back");
    assert!(
        stl_full.contains("basic_string") && stl_full.contains("push_back(char)"),
        "unexpected full demangle: {stl_full}"
    );
    let stl_short = demangle_cpp_short(stl_sym).expect("short demangle basic_string::push_back");
    assert!(
        stl_short.contains("basic_string")
            && stl_short.contains("push_back")
            && !stl_short.contains("(char)"),
        "unexpected short demangle: {stl_short}"
    );

    assert!(is_itanium_cpp_symbol("_ZTVN4demo4ImplE"));
    assert_eq!(
        demangle_cpp_full("_ZTVN4demo4ImplE").as_deref(),
        Some("vtable for demo::Impl")
    );
    assert_eq!(
        demangle_cpp_short("_ZTVN4demo4ImplE").as_deref(),
        Some("vtable_demo::Impl")
    );

    assert!(is_itanium_cpp_symbol("_ZGVZN4demo3getEvE1x"));
    assert_eq!(
        demangle_cpp_full("_ZGVZN4demo3getEvE1x").as_deref(),
        Some("guard variable for demo::get()::x")
    );
    assert_eq!(
        demangle_cpp_short("_ZGVZN4demo3getEvE1x").as_deref(),
        Some("guard_demo::get()::x")
    );

    // Rust legacy `_ZN...17h...E`, Rust v0 `_R...`, and plain C symbols must never be treated as C++.
    let rust_legacy = "_ZN4core3ptr13drop_in_place17h0123456789abcdefE";
    assert!(!is_itanium_cpp_symbol(rust_legacy));
    assert_eq!(demangle_cpp_full(rust_legacy), None);
    assert_eq!(demangle_cpp_short(rust_legacy), None);
    assert_eq!(display_cpp_or_raw(rust_legacy), rust_legacy);

    let rust_v0 = "_RNvCs1234_4demo3foo";
    assert!(!is_itanium_cpp_symbol(rust_v0));
    assert_eq!(demangle_cpp_full(rust_v0), None);

    assert!(!is_itanium_cpp_symbol("widget_run"));
    assert_eq!(demangle_cpp_full("widget_run"), None);
    assert_eq!(display_cpp_or_raw("widget_run"), "widget_run");
}

#[test]
fn extract_and_emit_gnu_unique_cpp_symbols_and_demangled_matching() {
    let adrp_x0 = 0x9000_0000u32.to_le_bytes();
    let add_x0 = 0x9100_0000u32.to_le_bytes();
    let bl_template = 0x9400_0000u32.to_le_bytes();
    let ret = 0xd65f_03c0u32.to_le_bytes();

    let mut get_bytes = Vec::new();
    get_bytes.extend_from_slice(&adrp_x0); // +0x00: ADRP x0, guard
    get_bytes.extend_from_slice(&add_x0); // +0x04: ADD  x0, x0, :lo12:guard
    get_bytes.extend_from_slice(&bl_template); // +0x08: BL demo::ignored(int)
    get_bytes.extend_from_slice(&ret); // +0x0c: RET

    let stl_sym = "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc";
    let rust_legacy = "_ZN4core3ptr13drop_in_place17h0123456789abcdefE";

    let obj = ObjObject {
        name: "cpp_unit".into(),
        sections: vec![
            make_sec(
                ".text._ZN4demo3getEv",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                get_bytes.len() as u64,
                get_bytes,
                vec![
                    ObjReloc {
                        offset: 0x00,
                        rtype: RelocType::AdrPrelPgHi21,
                        sym: 2,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x04,
                        rtype: RelocType::AddAbsLo12Nc,
                        sym: 2,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 0x08,
                        rtype: RelocType::Call26,
                        sym: 3,
                        addend: 0,
                    },
                ],
                1,
            ),
            make_sec(
                ".bss._ZGVZN4demo3getEvE1x",
                elf::SHT_NOBITS,
                (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
                8,
                8,
                vec![],
                vec![],
                2,
            ),
            make_sec(
                ".text._ZN4demo7ignoredEi",
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                4,
                ret.to_vec(),
                vec![],
                3,
            ),
            make_sec(
                &format!(".text.{stl_sym}"),
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                4,
                ret.to_vec(),
                vec![],
                4,
            ),
            make_sec(
                &format!(".text.{rust_legacy}"),
                elf::SHT_PROGBITS,
                (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                4,
                4,
                ret.to_vec(),
                vec![],
                5,
            ),
        ],
        symbols: vec![
            make_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef, 0, 0),
            make_sym(
                "_ZN4demo3getEv",
                "_ZN4demo3getEv",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
                0,
                16,
            ),
            make_sym(
                "_ZGVZN4demo3getEvE1x",
                "_ZGVZN4demo3getEvE1x",
                SymKind::Object,
                SymBind::GnuUnique,
                SymSection::Sec(1),
                0,
                8,
            ),
            make_sym(
                "_ZN4demo7ignoredEi",
                "_ZN4demo7ignoredEi",
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(2),
                0,
                4,
            ),
            make_sym(
                stl_sym,
                stl_sym,
                SymKind::Func,
                SymBind::Weak,
                SymSection::Sec(3),
                0,
                4,
            ),
            make_sym(
                "core::ptr::drop_in_place",
                rust_legacy,
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(4),
                0,
                4,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let bundle = extract_atoms(
        &[("cpp_unit".into(), &obj)],
        &ExtractOptions {
            bind_strong_exports: true,
            // Match external boundary by full demangled C++ signature.
            extern_boundary: BTreeSet::from(["demo::ignored(int)".to_string()]),
        },
    )
    .expect("STB_GNU_UNIQUE and C++ symbols must extract cleanly");

    // `demo::ignored(int)` section was omitted via demangled `extern_boundary` matching.
    assert!(
        bundle.code.iter().all(|c| !c.debug_name.contains("ignored")),
        "extern_boundary should omit demo::ignored(int)"
    );

    // `STB_GNU_UNIQUE` export is accepted and marked weak; relocs to it remain weak `TargetRef::Sym`.
    let guard_exp = bundle
        .exports
        .iter()
        .find(|e| e.name == "_ZGVZN4demo3getEvE1x")
        .expect("STB_GNU_UNIQUE export");
    assert!(guard_exp.weak, "STB_GNU_UNIQUE export must be weak");
    assert_eq!(guard_exp.ident, "guard_demo_get_x");

    let get_atom = bundle
        .code
        .iter()
        .find(|c| c.debug_name == ".text._ZN4demo3getEv")
        .expect("demo::get() code atom");
    assert_eq!(get_atom.ident, "demo_get");
    assert_eq!(
        get_atom.relocs[0].target,
        TargetRefIr::Sym {
            name: "_ZGVZN4demo3getEvE1x".into(),
            weak: true,
        }
    );
    assert_eq!(
        get_atom.relocs[2].target,
        TargetRefIr::Sym {
            name: "_ZN4demo7ignoredEi".into(),
            weak: false,
        }
    );

    // Verbose STL template method name compacts cleanly (<= 64 chars) while keeping `push_back`.
    let stl_atom = bundle
        .code
        .iter()
        .find(|c| c.debug_name.contains("basic_string"))
        .expect("basic_string::push_back code atom");
    assert!(
        stl_atom.ident.len() <= 64 && stl_atom.ident.contains("push_back"),
        "expected compact readable ident for STL method, got `{}`",
        stl_atom.ident
    );

    // Rust legacy symbol keeps its exact pre-existing sanitized raw identifier.
    let rust_atom = bundle
        .code
        .iter()
        .find(|c| c.debug_name.contains("drop_in_place"))
        .expect("rust legacy code atom");
    assert_eq!(
        rust_atom.ident,
        "zN4core3ptr13drop_in_place17h0123456789abcdefE"
    );

    // `AtomBundle::cone` matches roots by demangled C++ signature.
    let cone = bundle.cone(&["demo::get()"]);
    assert_eq!(cone.code.len(), 1);
    assert_eq!(cone.code[0].ident, "demo_get");
    assert_eq!(cone.data.len(), 1);
    assert_eq!(cone.data[0].ident, "guard_demo_get_x");
    assert_eq!(cone.exports.len(), 1);
    assert_eq!(cone.exports[0].name, "_ZN4demo3getEv");

    // `emit_atoms_module` emits readable C++ doc comments for C++ atoms/exports and none for Rust.
    let emitted = emit_atoms_module(&EmitAtomsOptions::default(), &bundle);
    assert!(
        emitted
            .lean_src
            .contains("/-- C++: `demo::get()` -/\n@[expose] def demo_getAtom : AtomSep.ObjLink.CodeAtom :="),
        "expected C++ doc comment above demo_getAtom:\n{}",
        emitted.lean_src
    );
    assert!(
        emitted.lean_src.contains(
            "/-- C++: `guard variable for demo::get()::x` -/\n@[expose] def guard_demo_get_xAtom : AtomSep.ObjLink.ObjDataAtom :="
        ),
        "expected C++ doc comment above guard_demo_get_xAtom"
    );
    assert!(
        emitted.lean_src.contains(
            "/-- C++: `guard variable for demo::get()::x` -/\n@[expose] def guard_demo_get_xExport : AtomSep.ObjLink.ExportDef :="
        ),
        "expected C++ doc comment above guard_demo_get_xExport"
    );
    assert!(
        emitted.lean_src.contains(
            "\n@[expose] def zN4core3ptr13drop_in_place17h0123456789abcdefEAtom : AtomSep.ObjLink.CodeAtom :="
        ),
        "Rust legacy atom must not receive a C++ doc comment"
    );

    // Also verify `match_elf_placement` resolves `STB_GNU_UNIQUE` symbols in a linked static ELF.
    let rx_vaddr = 0x40_1000u64;
    let rw_vaddr = 0x41_1000u64;
    let guard_addr = rw_vaddr + 0x10;
    let ignored_addr = rx_vaddr + 0x40;
    let mut rx_bytes = vec![0u8; 0x80];
    let w0 = adrp_word(0x9000_0000, rx_vaddr, guard_addr);
    let w1 = lo12_word(0, 0x9100_0000, guard_addr);
    let w2 = branch_word(0x9400_0000, rx_vaddr + 8, ignored_addr);
    let w3 = 0xd65f_03c0u32;
    rx_bytes[0..4].copy_from_slice(&w0.to_le_bytes());
    rx_bytes[4..8].copy_from_slice(&w1.to_le_bytes());
    rx_bytes[8..12].copy_from_slice(&w2.to_le_bytes());
    rx_bytes[12..16].copy_from_slice(&w3.to_le_bytes());
    rx_bytes[0x40..0x44].copy_from_slice(&w3.to_le_bytes());

    let elf_bytes = build_synthetic_static_elf64(
        rx_vaddr,
        &rx_bytes,
        None,
        rw_vaddr,
        &[],
        0x100,
        &[
            ("_ZN4demo3getEv", rx_vaddr, elf::STB_GLOBAL),
            ("_ZGVZN4demo3getEvE1x", guard_addr, elf::STB_GNU_UNIQUE),
            ("_ZN4demo7ignoredEi", ignored_addr, elf::STB_GLOBAL),
        ],
    );
    let wit = match_elf_placement(
        &cone,
        &[("cpp_unit".into(), &obj)],
        &elf_bytes,
        &["demo::get()".into()],
    )
    .expect("match_elf_placement must place STB_GNU_UNIQUE atoms and match demangled required_exports");
    assert_eq!(wit.sym_addr.get("_ZGVZN4demo3getEvE1x"), Some(&guard_addr));
    assert_eq!(wit.sym_addr.get("_ZN4demo3getEv"), Some(&rx_vaddr));
}

#[test]
fn end_to_end_clangxx_comdat_vtable_and_hidden_visibility() {
    let Ok(clangxx) = find_clangxx_binary("C++ COMDAT/vtable/visibility test") else {
        eprintln!("skipping end-to-end clang++ C++ atom test: clang++ not found");
        return;
    };
    let Ok(lld) = which::which("ld.lld") else {
        eprintln!("skipping end-to-end clang++ C++ atom test: ld.lld not found");
        return;
    };

    let tmp = tempfile::tempdir().unwrap();
    let a_cpp = tmp.path().join("a.cpp");
    let b_cpp = tmp.path().join("b.cpp");
    let entry_c = tmp.path().join("entry.c");
    let a_o = tmp.path().join("a.o");
    let b_o = tmp.path().join("b.o");
    let entry_o = tmp.path().join("entry.o");
    let elf_p = tmp.path().join("cpp_vtable.elf");

    // Two C++ translation units sharing a hidden-visibility template COMDAT function, a virtual
    // class vtable in `.data.rel.ro` (`R_AARCH64_ABS64` to a hidden virtual method), and a
    // hidden `dispatch_base` helper whose name collides with a `static` `LOCAL DEFAULT` function
    // in `entry.c`.
    std::fs::write(
        &a_cpp,
        "namespace demo {\n\
         struct Base {\n\
           virtual long eval(long x) const = 0;\n\
         };\n\
         struct Impl : Base {\n\
           long k;\n\
           explicit Impl(long k) : k(k) {}\n\
           long eval(long x) const override;\n\
         };\n\
         long Impl::eval(long x) const { return x * 3 + k; }\n\
         template <typename T>\n\
         __attribute__((noinline)) T hidden_dispatch(T x) { return x * 5 + 7; }\n\
         }\n\
         extern \"C\" long dispatch_base(const demo::Base* b, long x);\n\
         extern \"C\" __attribute__((visibility(\"default\"))) long alpha_entry(long x) {\n\
           demo::Impl im(x);\n\
           return dispatch_base(&im, demo::hidden_dispatch<long>(x));\n\
         }\n",
    )
    .unwrap();
    std::fs::write(
        &b_cpp,
        "namespace demo {\n\
         struct Base {\n\
           virtual long eval(long x) const = 0;\n\
         };\n\
         template <typename T>\n\
         __attribute__((noinline)) T hidden_dispatch(T x) { return x * 5 + 7; }\n\
         }\n\
         extern \"C\" long dispatch_base(const demo::Base* b, long x) {\n\
           return b->eval(demo::hidden_dispatch<long>(x));\n\
         }\n\
         extern \"C\" __attribute__((visibility(\"default\"))) long beta_entry(long x) {\n\
           return demo::hidden_dispatch<long>(x + 1);\n\
         }\n",
    )
    .unwrap();
    std::fs::write(
        &entry_c,
        "extern long alpha_entry(long x);\n\
         extern long beta_entry(long x);\n\
         static __attribute__((noinline, used)) long dispatch_base(long x) {\n\
           return x * 11 + 99;\n\
         }\n\
         __attribute__((visibility(\"default\"))) void _start(void) {\n\
           volatile long arg = 7;\n\
           volatile long r = alpha_entry(5) + beta_entry(6) + dispatch_base(arg);\n\
           (void)r;\n\
           for (;;) {}\n\
         }\n",
    )
    .unwrap();

    for (src, dst) in [(&a_cpp, &a_o), (&b_cpp, &b_o)] {
        let status = Command::new(&clangxx)
            .args(NATIVE_CFLAGS)
            .args(NATIVE_CXX_EXTRA_FLAGS)
            .args([
                "-fvisibility=hidden",
                "-fvisibility-inlines-hidden",
                "-fPIC",
                "-c",
                "-o",
            ])
            .arg(dst)
            .arg(src)
            .status()
            .expect("spawn clang++ -c");
        assert!(status.success(), "clang++ -c failed for {}", src.display());
    }
    let status = Command::new(&clangxx)
        .args(["-x", "c"])
        .args(NATIVE_CFLAGS)
        .args(["-c", "-o"])
        .arg(&entry_o)
        .arg(&entry_c)
        .status()
        .expect("spawn clang++ -x c -c");
    assert!(status.success(), "clang++ -x c -c failed for entry.c");

    // Link in reverse order (`b.o` before `a.o`) so `b.o` wins COMDAT selection.
    let status = Command::new(&lld)
        .args(["-static", "--gc-sections", "-o"])
        .arg(&elf_p)
        .arg(&b_o)
        .arg(&a_o)
        .arg(&entry_o)
        .status()
        .expect("spawn ld.lld");
    assert!(status.success(), "ld.lld -static --gc-sections failed");

    let obj_a = parse_c_object("ua", std::fs::read(&a_o).unwrap()).unwrap();
    let obj_b = parse_c_object("ub", std::fs::read(&b_o).unwrap()).unwrap();
    assert!(
        obj_a.groups.iter().any(|g| g.is_comdat) && obj_b.groups.iter().any(|g| g.is_comdat),
        "C++ template instantiations should emit GRP_COMDAT groups"
    );
    assert!(
        obj_a.symbols.iter().any(|s| s.vis == elf::STV_HIDDEN),
        "compiled C++ object should contain STV_HIDDEN symbols"
    );

    let bundle = extract_atoms(
        &[("ua".into(), &obj_a), ("ub".into(), &obj_b)],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract multi-TU C++ bundle");

    // Verify `SHF_GROUP` COMDAT C++ template code sections are actually extracted into
    // `bundle.code` (not silently skipped by section-flag classification).
    for (unit, obj) in [("ua", &obj_a), ("ub", &obj_b)] {
        let comdat_text_idxs: Vec<usize> = obj
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                (s.sh_flags & (elf::SHF_GROUP as u64)) != 0
                    && (s.sh_flags & (elf::SHF_EXECINSTR as u64)) != 0
                    && s.name.contains("hidden_dispatch")
            })
            .map(|(i, _)| i)
            .collect();
        assert!(
            !comdat_text_idxs.is_empty(),
            "expected SHF_GROUP executable section for hidden_dispatch in {unit}"
        );
        for idx in comdat_text_idxs {
            assert!(
                bundle
                    .code
                    .iter()
                    .any(|c| c.id.unit == unit && c.id.idx == idx),
                "SHF_GROUP COMDAT code section #{idx} in {unit} must be extracted into bundle.code"
            );
        }
    }

    // Verify `.data.rel.ro` vtable atom has an `Abs64` relocation to `demo::Impl::eval`.
    let vtable_atom = bundle
        .data
        .iter()
        .find(|d| d.debug_name.contains("_ZTVN4demo4ImplE"))
        .expect("vtable data atom");
    assert_eq!(vtable_atom.kind, DataKindIr::DataRelRo);
    assert_eq!(vtable_atom.ident, "vtable_demo_Impl");
    assert!(
        vtable_atom.relocs.iter().any(|r| r.kind == RelocKind::Abs64),
        "vtable atom should contain an Abs64 relocation to the virtual method"
    );

    // Emit Lean atoms and verify C++ doc comments and readable idents.
    let emitted = emit_atoms_module(&EmitAtomsOptions::default(), &bundle);
    assert!(emitted.lean_src.contains("/-- C++: `vtable for demo::Impl` -/"));
    assert!(emitted.lean_src.contains("/-- C++: `demo::Impl::eval(long) const` -/"));

    let elf_bytes = std::fs::read(&elf_p).unwrap();
    let wit = match_elf_placement(
        &bundle,
        &[("ua".into(), &obj_a), ("ub".into(), &obj_b)],
        &elf_bytes,
        &[
            "alpha_entry".into(),
            "beta_entry".into(),
            "demo::Impl::eval(long) const".into(),
        ],
    )
    .expect("multi-TU C++ COMDAT + .data.rel.ro vtable + STV_HIDDEN must place cleanly");
    assert!(wit.atom_addr.contains_key(&vtable_atom.id));
    assert!(
        bundle
            .code
            .iter()
            .any(|c| c.debug_name.contains("hidden_dispatch") && wit.atom_addr.contains_key(&c.id)),
        "winning SHF_GROUP COMDAT code atom for hidden_dispatch must be placed in the ELF witness"
    );
    assert!(wit.sym_addr.contains_key("alpha_entry"));
    assert!(wit.sym_addr.contains_key("beta_entry"));
    assert!(wit.sym_addr.contains_key("_ZTVN4demo4ImplE"));
    assert!(wit.sym_addr.contains_key("_ZNK4demo4Impl4evalEl"));

    // Also verify single-unit extraction of `a.o` resolves external `STV_HIDDEN` `dispatch_base`
    // (demoted to `LOCAL HIDDEN` by `ld.lld`) despite the colliding `LOCAL DEFAULT` `dispatch_base`
    // in `entry.o`!
    let single_bundle = extract_atoms(
        &[("ua".into(), &obj_a)],
        &ExtractOptions {
            bind_strong_exports: true,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract single C++ unit");
    let single_wit = match_elf_placement(
        &single_bundle,
        &[("ua".into(), &obj_a)],
        &elf_bytes,
        &["alpha_entry".into()],
    )
    .expect("external STV_HIDDEN symbol must disambiguate from colliding LOCAL DEFAULT symbol");
    assert_eq!(
        single_wit.sym_addr.get("dispatch_base"),
        wit.sym_addr.get("dispatch_base"),
        "external hidden `dispatch_base` must resolve to b.o's LOCAL HIDDEN address"
    );
}

#[test]
fn end_to_end_llvm_cpp_cxxabi_libcxx_place_elf() {
    let Ok(llvm) = resolve_llvm(Some("22.1.8"), None, "LLVM C++ CxxAbi/Libcxx place-elf test")
    else {
        eprintln!("skipping end-to-end LLVM C++ test: pinned LLVM 22.1.8 not found");
        return;
    };
    let Some(lld) = llvm.lld.as_deref() else {
        eprintln!("skipping end-to-end LLVM C++ test: ld.lld not found");
        return;
    };
    let Some(sysroot) = llvm.sysroot.as_deref() else {
        eprintln!("skipping end-to-end LLVM C++ test: aarch64-musl-sysroot-22.1.8 not found");
        return;
    };

    let libcxx_inc = sysroot.join("include/c++/v1");
    let libcxx_src = sysroot.join("src/libcxx");
    let sysroot_lib = sysroot.join("lib");
    let crt1 = sysroot_lib.join("crt1.o");
    let crti = sysroot_lib.join("crti.o");
    let crtbegin = sysroot_lib.join("crtbegin.o");
    let crtend = sysroot_lib.join("crtend.o");
    let crtn = sysroot_lib.join("crtn.o");
    let libc_a = sysroot_lib.join("libc.a");
    let builtins_a = sysroot_lib.join("libcompiler_builtins.a");
    let string_cpp = libcxx_src.join("string.cpp");
    let memory_cpp = libcxx_src.join("memory.cpp");
    let new_helpers_cpp = libcxx_src.join("new_helpers.cpp");
    if !libcxx_inc.is_dir()
        || !crt1.is_file()
        || !crti.is_file()
        || !crtbegin.is_file()
        || !crtend.is_file()
        || !crtn.is_file()
        || !libc_a.is_file()
        || !builtins_a.is_file()
        || !string_cpp.is_file()
        || !memory_cpp.is_file()
        || !new_helpers_cpp.is_file()
    {
        eprintln!(
            "skipping end-to-end LLVM C++ test: incomplete sysroot at {}",
            sysroot.display()
        );
        return;
    }

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let cxx_abi_cc = repo_root.join("VerifiedLibraries/CxxAbi/Implementation/cxx_abi.cc");
    assert!(
        cxx_abi_cc.is_file(),
        "expected CxxAbi source at {}",
        cxx_abi_cc.display()
    );

    let tmp = tempfile::tempdir().unwrap();
    let app_cc = tmp.path().join("app.cc");
    let app_o = tmp.path().join("app.o");
    let cxx_abi_o = tmp.path().join("cxx_abi.o");
    let string_o = tmp.path().join("string.o");
    let memory_o = tmp.path().join("memory.o");
    let new_helpers_o = tmp.path().join("new_helpers.o");
    let app_elf = tmp.path().join("app.elf");

    // Real C++17 program exercising `std::string` (`operator=(char)`, `resize`, `at`, and an
    // out-of-line `~basic_string()` D2 call), `std::shared_ptr<int>` (`SharedCount` + `CxxAbi`
    // `_Znwm`/`_ZdlPvm`), and a polymorphic virtual hierarchy with a `.data.rel.ro` vtable.
    std::fs::write(
        &app_cc,
        "#include <cstddef>\n\
         #include <memory>\n\
         #include <string>\n\
         \n\
         namespace demo {\n\
         struct Base {\n\
           virtual ~Base() = default;\n\
           virtual int eval(int x) const = 0;\n\
         };\n\
         struct Derived : Base {\n\
           int bias;\n\
           explicit Derived(int b) : bias(b) {}\n\
           int eval(int x) const override;\n\
         };\n\
         int Derived::eval(int x) const { return x * 3 + bias; }\n\
         __attribute__((noinline)) int run_poly(const Base *b, int x) {\n\
           return b->eval(x);\n\
         }\n\
         __attribute__((noinline)) void destroy_string(std::string *s) {\n\
           [[clang::noinline]] s->~basic_string();\n\
         }\n\
         __attribute__((noinline)) int run_string(size_t n, char c) {\n\
           alignas(std::string) unsigned char buf[sizeof(std::string)];\n\
           auto *s = new (buf) std::string();\n\
           *s = c;\n\
           s->resize(n, c);\n\
           char ch = s->at(n - 1);\n\
           destroy_string(s);\n\
           return static_cast<int>(ch);\n\
         }\n\
         __attribute__((noinline)) int run_shared(int v) {\n\
           std::shared_ptr<int> p(new int(v));\n\
           std::shared_ptr<int> q = p;\n\
           return *p + *q;\n\
         }\n\
         }  // namespace demo\n\
         \n\
         int main() {\n\
           demo::Derived d(7);\n\
           volatile int x = 5;\n\
           volatile size_t n = 40;\n\
           int r1 = demo::run_poly(&d, x);\n\
           int r2 = demo::run_string(n, 'A');\n\
           int r3 = demo::run_shared(x);\n\
           return (r1 == 22 && r2 == 'A' && r3 == 10) ? 0 : 1;\n\
         }\n",
    )
    .unwrap();

    let sysroot_flag = format!("--sysroot={}", sysroot.display());

    // Compile `app.cc` with `-fPIC` so polymorphic vtables are emitted in `.data.rel.ro`.
    let status = Command::new(&llvm.clangxx)
        .args(NATIVE_CFLAGS)
        .args(NATIVE_CXX_EXTRA_FLAGS)
        .args(["-fPIC", &sysroot_flag, "-isystem"])
        .arg(&libcxx_inc)
        .args([
            "-D_LIBCPP_HAS_NO_EXCEPTIONS",
            "-D_LIBCPP_HAS_NO_THREADS",
            "-D_LIBCPP_DISABLE_AVAILABILITY",
            "-D_LIBCPP_DISABLE_VISIBILITY_ANNOTATIONS",
            "-DNDEBUG",
            "-c",
            "-o",
        ])
        .arg(&app_o)
        .arg(&app_cc)
        .status()
        .expect("spawn clang++ for app.cc");
    assert!(status.success(), "clang++ -c failed for app.cc");

    // Compile repo's freestanding `CxxAbi` implementation (`cxx_abi.cc`).
    let status = Command::new(&llvm.clangxx)
        .args(NATIVE_CFLAGS)
        .args(NATIVE_CXX_EXTRA_FLAGS)
        .args(["-ffreestanding", "-faligned-allocation", "-c", "-o"])
        .arg(&cxx_abi_o)
        .arg(&cxx_abi_cc)
        .status()
        .expect("spawn clang++ for cxx_abi.cc");
    assert!(status.success(), "clang++ -c failed for cxx_abi.cc");

    // Compile LLVM 22.1.8 libc++ runtime TUs directly from `sysroot/src/libcxx/` so the test is
    // self-contained even in a clean checkout without `VerifiedLibraries/Libcxx/Implementation/build/`.
    for (src, dst) in [
        (&string_cpp, &string_o),
        (&memory_cpp, &memory_o),
        (&new_helpers_cpp, &new_helpers_o),
    ] {
        let status = Command::new(&llvm.clangxx)
            .args(NATIVE_CFLAGS)
            .args([
                "-std=c++20",
                "-fno-exceptions",
                "-fno-rtti",
                "-fno-threadsafe-statics",
                "-fno-c++-static-destructors",
                "-fno-aligned-allocation",
                "-Wno-#warnings",
                &sysroot_flag,
                "-isystem",
            ])
            .arg(&libcxx_inc)
            .arg("-I")
            .arg(&libcxx_src)
            .args([
                "-D_LIBCPP_BUILDING_LIBRARY",
                "-D_LIBCPP_HAS_NO_EXCEPTIONS",
                "-D_LIBCPP_HAS_NO_THREADS",
                "-D_LIBCPP_DISABLE_AVAILABILITY",
                "-D_LIBCPP_DISABLE_VISIBILITY_ANNOTATIONS",
                "-DNDEBUG",
                "-c",
                "-o",
            ])
            .arg(dst)
            .arg(src)
            .status()
            .expect("spawn clang++ for libcxx TU");
        assert!(status.success(), "clang++ -c failed for {}", src.display());
    }

    // Link statically with pinned `ld.lld` (zero `zig`).
    let status = Command::new(lld)
        .args([
            "-static",
            "--gc-sections",
            // Satisfy `DW.ref.rust_eh_personality` from Rust-sourced `libcompiler_builtins.a`'s
            // `.eh_frame` CIE when linking pure C++ binaries without Rust `libstd`.
            "--defsym=rust_eh_personality=0",
            "-o",
        ])
        .arg(&app_elf)
        .arg(&crt1)
        .arg(&crti)
        .arg(&crtbegin)
        .arg(&app_o)
        .arg(&cxx_abi_o)
        .arg(&string_o)
        .arg(&memory_o)
        .arg(&new_helpers_o)
        .arg("--start-group")
        .arg(&libc_a)
        .arg(&builtins_a)
        .arg("--end-group")
        .arg(&crtend)
        .arg(&crtn)
        .status()
        .expect("spawn ld.lld");
    assert!(status.success(), "ld.lld static link failed for app.elf");

    let obj_app = parse_c_object("app", std::fs::read(&app_o).unwrap()).unwrap();
    let obj_cxx_abi = parse_c_object("cxx_abi", std::fs::read(&cxx_abi_o).unwrap()).unwrap();
    let obj_string = parse_c_object("string", std::fs::read(&string_o).unwrap()).unwrap();
    let obj_memory = parse_c_object("memory", std::fs::read(&memory_o).unwrap()).unwrap();
    let obj_new_helpers =
        parse_c_object("new_helpers", std::fs::read(&new_helpers_o).unwrap()).unwrap();

    let objs: Vec<(String, &ObjObject)> = vec![
        ("app".into(), &obj_app),
        ("cxx_abi".into(), &obj_cxx_abi),
        ("string".into(), &obj_string),
        ("memory".into(), &obj_memory),
        ("new_helpers".into(), &obj_new_helpers),
    ];

    let bundle = extract_atoms(
        &objs,
        &ExtractOptions {
            bind_strong_exports: false,
            extern_boundary: BTreeSet::new(),
        },
    )
    .expect("extract LLVM C++ + CxxAbi + Libcxx atom bundle");

    let vtable_atom = bundle
        .data
        .iter()
        .find(|d| d.debug_name.contains("_ZTVN4demo7DerivedE"))
        .expect("app Derived vtable data atom");
    assert_eq!(
        vtable_atom.kind,
        DataKindIr::DataRelRo,
        "app Derived vtable must live in .data.rel.ro"
    );

    let elf_bytes = std::fs::read(&app_elf).unwrap();
    let wit = match_elf_placement(
        &bundle,
        &objs,
        &elf_bytes,
        &[
            "main".into(),
            "_Znwm".into(),
            "_ZdlPvm".into(),
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev".into(),
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc".into(),
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm".into(),
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc".into(),
            "_ZNSt3__119__shared_weak_count14__release_weakEv".into(),
            "_ZNSt3__119__shared_weak_countD2Ev".into(),
        ],
    )
    .expect("LLVM C++ + CxxAbi + Libcxx ELF placement must succeed cleanly");

    assert!(
        wit.atom_addr.contains_key(&vtable_atom.id),
        "app .data.rel.ro vtable atom must be placed in wit.atom_addr"
    );
    assert!(wit.sym_addr.contains_key("_ZTVN4demo7DerivedE"));

    for (unit, sym) in [
        ("cxx_abi", "_Znwm"),
        ("cxx_abi", "_ZdlPvm"),
        (
            "string",
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev",
        ),
        (
            "string",
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc",
        ),
        (
            "string",
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm",
        ),
        (
            "string",
            "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc",
        ),
        ("memory", "_ZNSt3__119__shared_weak_count14__release_weakEv"),
        ("memory", "_ZNSt3__119__shared_weak_countD2Ev"),
        ("app", "main"),
    ] {
        let exp = bundle
            .exports
            .iter()
            .find(|e| e.atom.unit == unit && e.name == sym)
            .unwrap_or_else(|| panic!("expected export `{sym}` in unit `{unit}`"));
        assert!(
            wit.atom_addr.contains_key(&exp.atom),
            "atom {:?} for `{sym}` (unit `{unit}`) must be placed in wit.atom_addr",
            exp.atom
        );
        assert!(
            wit.sym_addr.contains_key(sym),
            "symbol `{sym}` must be placed in wit.sym_addr"
        );
    }
}

#[test]
fn extract_atoms_models_alloc_note_as_rodata() {
    let code: Vec<u8> = [0xd503_233fu32, 0xd503_23bfu32, 0xd65f_03c0u32] // paciasp; autiasp; ret
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    let note: Vec<u8> = [
        4u32,
        16,
        5,
        0x0055_4e47, // namesz, descsz, type, "GNU\0"
        0xc000_0000,
        4,
        3,
        0, // pr_type, pr_datasz, BTI | PAC, padding
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let obj = ObjObject {
        name: "bti".into(),
        sections: vec![
            ObjSection {
                name: ".text.entry".into(),
                sh_type: elf::SHT_PROGBITS,
                sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                addr: 0,
                align: 4,
                entsize: 0,
                size: code.len() as u64,
                file_offset: 0,
                bytes: code.clone(),
                relocs: vec![],
                is_rel: false,
                elf_index: 1,
            },
            ObjSection {
                name: ".note.gnu.property".into(),
                sh_type: elf::SHT_NOTE,
                sh_flags: elf::SHF_ALLOC as u64,
                addr: 0,
                align: 8,
                entsize: 0,
                size: note.len() as u64,
                file_offset: 0,
                bytes: note.clone(),
                relocs: vec![],
                is_rel: false,
                elf_index: 2,
            },
            ObjSection {
                name: ".note.nonalloc".into(),
                sh_type: elf::SHT_NOTE,
                sh_flags: 0,
                addr: 0,
                align: 4,
                entsize: 0,
                size: 4,
                file_offset: 0,
                bytes: vec![1, 2, 3, 4],
                relocs: vec![],
                is_rel: false,
                elf_index: 3,
            },
        ],
        symbols: vec![ObjSymbol {
            name: "entry".into(),
            raw_name: "entry".into(),
            kind: SymKind::Func,
            bind: SymBind::Global,
            vis: 0,
            sec: SymSection::Sec(0),
            value: 0,
            size: code.len() as u64,
        }],
        groups: vec![],
        elf_bytes: vec![],
    };

    let bundle = extract_atoms_from_objects(&[obj], &ExtractOptions::default()).unwrap();
    assert_eq!(bundle.code.len(), 1);
    assert_eq!(bundle.code[0].bytes, code);
    assert_eq!(bundle.data.len(), 1);
    assert_eq!(bundle.data[0].debug_name, ".note.gnu.property");
    assert_eq!(bundle.data[0].kind, DataKindIr::Rodata);
    assert_eq!(bundle.data[0].align, 8);
    assert_eq!(bundle.data[0].size, note.len() as u64);
    assert_eq!(bundle.data[0].bytes, note);
}
