// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Section-pinning layout calculator for `snapshot-link` (`[OUTSIDE TCB]`).
//!
//! Computes deterministic relative section offsets, relocated code/data byte buffers, GOT slots,
//! and extern stub offsets from extracted [`ObjObject`]s so `snapshot-link` can emit an `ld.lld`
//! linker script pinning each image at a chosen load base and verify the linked ELF against it.

use std::collections::{HashMap, HashSet};

use anyhow::{Result, anyhow, bail};
use rust_obj2lean::trusted_common::{
    ExternDecl, ExternKind, ObjObject, RelocType, SecKind, SymBind, SymKind, SymSection,
};

/// 4 KiB page alignment unit used by the pinned-base layout.
pub const PAGE_SIZE: u64 = 4096;

/// ARM64 `NOP` (`0xd503201f`), used to pad leading `.text` shifts under `--perturb-layout`.
pub const ARM64_NOP_WORD: u32 = 0xd503_201f;

fn align_up(n: u64, a: u64) -> u64 {
    if a <= 1 { n } else { n.div_ceil(a) * a }
}

/// Load-time `width`-byte little-endian relocation writing `base + target` at `off` in `data`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataReloc {
    pub off: u64,
    pub width: u64,
    pub target: u64,
}

/// Global Offset Table slot holding either `base + off` (`Addr`) or thread-pointer offset `v`
/// (`TpOff`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GotEntry {
    Addr(u64),
    TpOff(u64),
}

impl GotEntry {
    /// Slot value when the image is loaded at `base`.
    pub fn value(self, base: u64) -> u64 {
        match self {
            GotEntry::Addr(off) => base.wrapping_add(off),
            GotEntry::TpOff(v) => v,
        }
    }
}

/// Base-independent pinned section layout of one `translation.toml` image.
#[derive(Clone, Debug)]
pub struct LinkedImage {
    pub code: Vec<u8>,
    pub data_off: u64,
    /// `.rodata` and `.data` bytes (excluding `.bss`).
    pub data: Vec<u8>,
    /// Number of `.bss` zero bytes following `data`.
    pub bss: u64,
    pub ro_data: Vec<(u64, u64)>,
    pub extern_data: Vec<(String, u64, u64)>,
    pub got_off: u64,
    pub got: Vec<GotEntry>,
    pub relocs: Vec<DataReloc>,
    pub symbols: Vec<(String, u64)>,
    pub stubs: Vec<(String, u64)>,
    /// Offset of every loaded section (`sec_off[i][j]` for section `j` of object `i`).
    pub sec_off: Vec<Vec<Option<u64>>>,
    /// Offset of each extern TLS variable from the thread pointer.
    pub extern_tls: Vec<(String, u64)>,
}

impl LinkedImage {
    pub fn data_end(&self) -> u64 {
        self.data_off + self.data.len() as u64 + self.bss
    }
}

fn is_code(t: RelocType) -> bool {
    matches!(
        t,
        RelocType::Call26
            | RelocType::Jump26
            | RelocType::AdrPrelLo21
            | RelocType::AdrPrelPgHi21
            | RelocType::AdrPrelPgHi21Nc
            | RelocType::AddAbsLo12Nc
            | RelocType::Ldst8AbsLo12Nc
            | RelocType::Ldst16AbsLo12Nc
            | RelocType::Ldst32AbsLo12Nc
            | RelocType::Ldst64AbsLo12Nc
            | RelocType::Ldst128AbsLo12Nc
            | RelocType::Condbr19
            | RelocType::LdPrelLo19
            | RelocType::Tstbr14
            | RelocType::AdrGotPage
            | RelocType::Ld64GotLo12Nc
            | RelocType::TlsieAdrGottprelPage21
            | RelocType::TlsieLd64GottprelLo12Nc
            | RelocType::None
    )
}

fn is_data(t: RelocType) -> bool {
    matches!(
        t,
        RelocType::Abs64
            | RelocType::Abs32
            | RelocType::Prel64
            | RelocType::Prel32
            | RelocType::Plt32
            | RelocType::None
    )
}

/// Relocations whose target is a GOT slot holding a symbol address.
pub fn is_got(t: RelocType) -> bool {
    matches!(t, RelocType::AdrGotPage | RelocType::Ld64GotLo12Nc)
}

/// Initial-exec TLS relocations targeting a GOT slot holding a thread-pointer offset.
pub fn is_tls_ie(t: RelocType) -> bool {
    matches!(
        t,
        RelocType::TlsieAdrGottprelPage21 | RelocType::TlsieLd64GottprelLo12Nc
    )
}

fn check_align_ok(a: u64) -> bool {
    a <= PAGE_SIZE && PAGE_SIZE % a.max(1) == 0
}

fn check_supported(objs: &[ObjObject]) -> Result<()> {
    for o in objs {
        if let Some(g) = o.groups.iter().find(|g| !g.sections.is_empty()) {
            bail!(
                "unsupported (comdat): {}: section group `{}` (COMDAT={}) is not yet supported",
                o.name,
                g.signature,
                g.is_comdat
            );
        }
        for s in &o.sections {
            if (s.sh_flags & (object::elf::SHF_GROUP as u64)) != 0 {
                bail!(
                    "unsupported (comdat): {}: section `{}` has SHF_GROUP",
                    o.name,
                    s.name
                );
            }
            if s.is_rel {
                bail!(
                    "unsupported (rel_implicit_addend): {}: section `{}` uses SHT_REL relocations without explicit addends",
                    o.name,
                    s.name
                );
            }
            if (s.sh_flags & (object::elf::SHF_TLS as u64)) != 0 {
                bail!(
                    "unsupported (tls): {}: TLS section `{}` (SHF_TLS) is not yet supported",
                    o.name,
                    s.name
                );
            }
            for r in &s.relocs {
                if r.rtype.is_tls() && !is_tls_ie(r.rtype) {
                    bail!(
                        "unsupported (tls): {}: TLS relocation `{}` in section `{}` is not yet supported",
                        o.name,
                        r.rtype.lean_ctor(),
                        s.name
                    );
                }
            }
        }
        for sym in &o.symbols {
            if sym.kind == SymKind::Tls && sym.sec != SymSection::Undef {
                bail!(
                    "unsupported (tls): {}: TLS symbol definition `{}` (STT_TLS) is not yet supported",
                    o.name,
                    sym.name
                );
            }
            if sym.kind == SymKind::GnuIfunc {
                bail!(
                    "unsupported (ifunc): {}: IFUNC symbol `{}` (STT_GNU_IFUNC) is not yet supported",
                    o.name,
                    sym.name
                );
            }
            if sym.kind == SymKind::Common || sym.sec == SymSection::Common {
                bail!(
                    "unsupported (common_symbol): {}: common symbol `{}` (SHN_COMMON) is not yet supported",
                    o.name,
                    sym.name
                );
            }
        }
    }
    Ok(())
}

fn check_inputs(objs: &[ObjObject], externs: &[ExternDecl]) -> Result<()> {
    check_supported(objs)?;
    let mut obj_names = HashSet::new();
    for o in objs {
        if !obj_names.insert(o.name.as_str()) {
            bail!("duplicate object name {}", o.name);
        }
        for s in &o.sections {
            if (s.sh_flags & (object::elf::SHF_ALLOC as u64)) != 0
                && s.name != ".eh_frame"
                && s.kind().is_none()
            {
                bail!(
                    "{}: unsupported allocated section `{}` (type={:#x}, flags={:#x})",
                    o.name,
                    s.name,
                    s.sh_type,
                    s.sh_flags
                );
            }
            let nobits = s.is_nobits();
            if nobits && !(s.bytes.is_empty() && s.relocs.is_empty()) {
                bail!(
                    "{}: NOBITS section {} has contents or relocations",
                    o.name,
                    s.name
                );
            }
            if !nobits && s.bytes.len() as u64 != s.size {
                bail!("{}: section {} has wrong length", o.name, s.name);
            }
            if !check_align_ok(s.align) {
                bail!(
                    "{}: section {} has unsupported alignment {}",
                    o.name,
                    s.name,
                    s.align
                );
            }
        }
    }
    let mut seen = HashSet::new();
    for o in objs {
        for s in &o.symbols {
            if s.bind == SymBind::Global
                && matches!(s.sec, SymSection::Sec(_))
                && !seen.insert(s.name.as_str())
            {
                bail!("duplicate global definition of {}", s.name);
            }
        }
    }
    for x in externs {
        if !check_align_ok(x.align) {
            bail!("extern {} has unsupported alignment {}", x.name, x.align);
        }
    }
    Ok(())
}

fn place_secs(
    p: impl Fn(SecKind) -> bool,
    objs: &[ObjObject],
    sec_off: &mut [Vec<Option<u64>>],
    mut cur: u64,
) -> u64 {
    for (o, offs) in objs.iter().zip(sec_off.iter_mut()) {
        for (s, off) in o.sections.iter().zip(offs.iter_mut()) {
            if s.kind().is_some_and(&p) {
                let at = align_up(cur, s.align);
                cur = at + s.size;
                *off = Some(at);
            }
        }
    }
    cur
}

fn place_externs(
    externs: &[ExternDecl],
    kind: ExternKind,
    mut cur: u64,
) -> (Vec<(String, u64, u64)>, u64) {
    let mut out = Vec::new();
    for x in externs.iter().filter(|x| x.kind == kind) {
        let (size, align) = match kind {
            ExternKind::Func => (4, 4),
            _ => (x.size, x.align),
        };
        let at = align_up(cur, align);
        cur = at + size;
        out.push((x.name.clone(), at, size));
    }
    (out, cur)
}

fn fits_signed(n: u32, x: u64) -> bool {
    let v = x as i64 as i128;
    let lim = 1i128 << (n - 1);
    -lim <= v && v < lim
}

fn set_bits(insn: u32, lo: u32, w: u32, v: u64) -> u32 {
    let mask: u32 = (((1u64 << w) - 1) as u32) << lo;
    (insn & !mask) | (((v as u32) << lo) & mask)
}

/// Patch instruction `insn` at place `p` for a code relocation of type `ty` with target `t`.
pub fn patch_code(ty: RelocType, insn: u32, t: u64, p: u64) -> Result<u32> {
    let page = |x: u64| x & !0xfff;
    let delta = t.wrapping_sub(p);
    let page_delta = page(t).wrapping_sub(page(p));
    let lo12 = t & 0xfff;
    let lo = |k: u32| -> Result<u32> {
        if lo12 % (1 << k) == 0 {
            Ok(set_bits(insn, 10, 12, lo12 >> k))
        } else {
            bail!("misaligned lo12 for {}-byte access", 1u32 << k)
        }
    };
    match ty {
        RelocType::None => Ok(insn),
        RelocType::Call26 | RelocType::Jump26 => {
            if delta % 4 == 0 && fits_signed(28, delta) {
                Ok(set_bits(insn, 0, 26, delta >> 2))
            } else {
                bail!("branch target misaligned or out of range")
            }
        }
        RelocType::Condbr19 | RelocType::LdPrelLo19 => {
            if delta % 4 == 0 && fits_signed(21, delta) {
                Ok(set_bits(insn, 5, 19, delta >> 2))
            } else {
                bail!("CONDBR19/LD_PREL_LO19 target misaligned or out of range")
            }
        }
        RelocType::Tstbr14 => {
            if delta % 4 == 0 && fits_signed(16, delta) {
                Ok(set_bits(insn, 5, 14, delta >> 2))
            } else {
                bail!("TSTBR14 target misaligned or out of range")
            }
        }
        RelocType::AdrPrelLo21 => {
            if fits_signed(21, delta) {
                Ok(set_bits(set_bits(insn, 29, 2, delta), 5, 19, delta >> 2))
            } else {
                bail!("ADR_PREL_LO21 target out of range")
            }
        }
        RelocType::AdrPrelPgHi21 | RelocType::AdrGotPage | RelocType::TlsieAdrGottprelPage21 => {
            if fits_signed(33, page_delta) {
                Ok(set_bits(
                    set_bits(insn, 29, 2, page_delta >> 12),
                    5,
                    19,
                    page_delta >> 14,
                ))
            } else {
                bail!("ADRP target out of range")
            }
        }
        RelocType::AdrPrelPgHi21Nc => Ok(set_bits(
            set_bits(insn, 29, 2, page_delta >> 12),
            5,
            19,
            page_delta >> 14,
        )),
        RelocType::AddAbsLo12Nc | RelocType::Ldst8AbsLo12Nc => lo(0),
        RelocType::Ldst16AbsLo12Nc => lo(1),
        RelocType::Ldst32AbsLo12Nc => lo(2),
        RelocType::Ldst64AbsLo12Nc
        | RelocType::Ld64GotLo12Nc
        | RelocType::TlsieLd64GottprelLo12Nc => lo(3),
        RelocType::Ldst128AbsLo12Nc => lo(4),
        _ => bail!("relocation type {ty:?} not allowed in code"),
    }
}

fn reloc_width(kind: SecKind, t: RelocType) -> u64 {
    match (kind, t) {
        (_, RelocType::None) => 0,
        (SecKind::Text, _) => 4,
        (_, RelocType::Prel32 | RelocType::Plt32 | RelocType::Abs32) => 4,
        _ => 8,
    }
}

struct Fixup {
    offset: u64,
    rtype: RelocType,
    target: u64,
}

/// Data and GOT placement policy for [`link_with_layout`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DataLayout {
    #[default]
    Interleaved,
    PageSeparated,
}

/// Compute the pinned section layout of `objs` and `externs` under `layout`, optionally shifting
/// `.text` and `.rodata`/`.data`/`.bss` offsets by `perturb_bytes` (must be a multiple of 4).
pub fn link_with_layout(
    objs: &[ObjObject],
    externs: &[ExternDecl],
    perturb_bytes: u64,
    layout: DataLayout,
) -> Result<LinkedImage> {
    if perturb_bytes % 4 != 0 {
        bail!("layout perturbation byte count ({perturb_bytes}) must be a multiple of 4");
    }
    check_inputs(objs, externs)?;
    let base_li = if perturb_bytes > 0 {
        Some(link_with_layout(objs, externs, 0, layout)?)
    } else {
        None
    };

    let mut sec_off: Vec<Vec<Option<u64>>> =
        objs.iter().map(|o| vec![None; o.sections.len()]).collect();
    let text_end = place_secs(|k| k == SecKind::Text, objs, &mut sec_off, perturb_bytes);
    let (stubs3, code_end) = place_externs(externs, ExternKind::Func, align_up(text_end, 4));
    let stubs: Vec<(String, u64)> = stubs3.into_iter().map(|(n, o, _)| (n, o)).collect();
    let (data_off, data_bytes_end, data_end, extern_data, got_off, page_sep_rw_off) = match layout {
        DataLayout::Interleaved => {
            let has_data_or_bss = objs.iter().any(|o| {
                o.sections.iter().any(|s| {
                    matches!(
                        s.kind(),
                        Some(SecKind::Rodata | SecKind::Data | SecKind::Bss)
                    )
                })
            });
            let (data_off, data_start) = match &base_li {
                Some(b) if has_data_or_bss => {
                    let min_data_start = b
                        .data_off
                        .checked_add(perturb_bytes)
                        .ok_or_else(|| anyhow!("layout perturbation byte count overflows u64"))?;
                    let d_off = align_up(code_end, PAGE_SIZE).max(min_data_start & !(PAGE_SIZE - 1));
                    (d_off, d_off + (perturb_bytes % PAGE_SIZE))
                }
                _ => {
                    let d_off = align_up(code_end, PAGE_SIZE);
                    (d_off, d_off)
                }
            };
            let data_bytes_end = place_secs(
                |k| matches!(k, SecKind::Rodata | SecKind::Data),
                objs,
                &mut sec_off,
                data_start,
            );
            let data_end = place_secs(|k| k == SecKind::Bss, objs, &mut sec_off, data_bytes_end);
            let (extern_data, xd_end) = place_externs(externs, ExternKind::Object, data_end);
            let got_off = align_up(xd_end, 8);
            (data_off, data_bytes_end, data_end, extern_data, got_off, None)
        }
        DataLayout::PageSeparated => {
            let has_rodata = objs.iter().any(|o| {
                o.sections
                    .iter()
                    .any(|s| s.kind() == Some(SecKind::Rodata) && s.size > 0)
            });
            let has_writable = objs.iter().any(|o| {
                o.sections
                    .iter()
                    .any(|s| matches!(s.kind(), Some(SecKind::Data | SecKind::Bss)) && s.size > 0)
            }) || externs.iter().any(|x| x.kind == ExternKind::Object);
            let has_data_or_bss = has_rodata
                || has_writable
                || objs.iter().any(|o| {
                    o.sections.iter().any(|s| {
                        matches!(
                            s.kind(),
                            Some(SecKind::Rodata | SecKind::Data | SecKind::Bss)
                        )
                    })
                });
            let sub_page = perturb_bytes % PAGE_SIZE;
            let (data_off, data_start) = match &base_li {
                Some(b) if has_data_or_bss => {
                    let min_data_start = b
                        .data_off
                        .checked_add(perturb_bytes)
                        .ok_or_else(|| anyhow!("layout perturbation byte count overflows u64"))?;
                    let d_off = align_up(code_end, PAGE_SIZE).max(min_data_start & !(PAGE_SIZE - 1));
                    (d_off, d_off + sub_page)
                }
                _ => {
                    let d_off = align_up(code_end, PAGE_SIZE);
                    (d_off, d_off)
                }
            };
            let placed_ro_end = place_secs(|k| k == SecKind::Rodata, objs, &mut sec_off, data_start);
            let ro_end = if has_rodata {
                placed_ro_end
            } else {
                data_start
            };
            let (rw_off, rw_start) = if !has_rodata {
                (data_off, data_start)
            } else if has_writable {
                let rw_off = align_up(ro_end, PAGE_SIZE);
                (rw_off, rw_off + sub_page)
            } else {
                (ro_end, ro_end)
            };
            let (data_bytes_end, data_end) = if has_writable {
                let d_bytes_end = place_secs(|k| k == SecKind::Data, objs, &mut sec_off, rw_start);
                let d_end = place_secs(|k| k == SecKind::Bss, objs, &mut sec_off, d_bytes_end);
                (d_bytes_end, d_end)
            } else {
                place_secs(|k| k == SecKind::Data, objs, &mut sec_off, rw_start);
                place_secs(|k| k == SecKind::Bss, objs, &mut sec_off, rw_start);
                (rw_start, rw_start)
            };
            let (extern_data, xd_end) = place_externs(externs, ExternKind::Object, data_end);
            let got_shift = align_up(sub_page, 8) % PAGE_SIZE;
            let got_off = if has_writable {
                align_up(xd_end, PAGE_SIZE) + got_shift
            } else if has_rodata {
                align_up(xd_end, 8)
            } else {
                align_up(xd_end, 8) + got_shift
            };
            (
                data_off,
                data_bytes_end,
                data_end,
                extern_data,
                got_off,
                has_rodata.then_some(rw_off),
            )
        }
    };

    let (tls3, _) = place_externs(externs, ExternKind::Tls, 0);
    let tls_align = externs
        .iter()
        .filter(|x| x.kind == ExternKind::Tls)
        .map(|x| x.align)
        .fold(1, u64::max);
    let tp_off = align_up(16, tls_align);
    let extern_tls: Vec<(String, u64)> =
        tls3.into_iter().map(|(n, o, _)| (n, tp_off + o)).collect();
    let tls_externs: HashMap<&str, u64> =
        extern_tls.iter().map(|(n, o)| (n.as_str(), *o)).collect();

    let mut globals: HashMap<&str, u64> = HashMap::new();
    for want in [SymBind::Global, SymBind::Weak] {
        for (o, offs) in objs.iter().zip(&sec_off) {
            for s in &o.symbols {
                if s.bind != want {
                    continue;
                }
                if let SymSection::Sec(i) = s.sec
                    && let Some(off) = offs.get(i).copied().flatten()
                {
                    globals.entry(s.name.as_str()).or_insert(off + s.value);
                }
            }
        }
    }
    let mut mem_externs: HashMap<&str, u64> = HashMap::new();
    for (n, o) in &stubs {
        mem_externs.entry(n.as_str()).or_insert(*o);
    }
    for (n, o, _) in &extern_data {
        mem_externs.entry(n.as_str()).or_insert(*o);
    }
    for x in externs {
        if globals.contains_key(x.name.as_str()) {
            bail!("extern {} is also defined", x.name);
        }
    }

    let resolve = |o: &ObjObject, offs: &[Option<u64>], idx: usize| -> Result<u64> {
        let s = o
            .symbols
            .get(idx)
            .ok_or_else(|| anyhow!("{}: bad symbol index {idx}", o.name))?;
        match s.sec {
            SymSection::Sec(i) => {
                if s.bind != SymBind::Local
                    && let Some(off) = globals.get(s.name.as_str())
                {
                    return Ok(*off);
                }
                match offs.get(i).copied().flatten() {
                    Some(off) => Ok(off + s.value),
                    None => bail!(
                        "{}: symbol {} is in a section that is not loaded",
                        o.name,
                        s.name
                    ),
                }
            }
            SymSection::Abs => bail!(
                "{}: relocation against absolute symbol {} is not supported",
                o.name,
                s.name
            ),
            SymSection::Common => bail!(
                "unsupported (common_symbol): {}: relocation against common symbol {}",
                o.name,
                s.name
            ),
            SymSection::Other => bail!(
                "{}: relocation against unsupported symbol {}",
                o.name,
                s.name
            ),
            SymSection::Undef => globals
                .get(s.name.as_str())
                .or_else(|| mem_externs.get(s.name.as_str()))
                .copied()
                .ok_or_else(|| anyhow!("{}: undefined symbol {}", o.name, s.name)),
        }
    };

    let mut got: Vec<GotEntry> = Vec::new();
    let mut got_index: HashMap<GotEntry, u64> = HashMap::new();
    let mut got_slot = |e: GotEntry| -> u64 {
        *got_index.entry(e).or_insert_with(|| {
            got.push(e);
            got.len() as u64 - 1
        })
    };
    let mut secs: Vec<(SecKind, u64, &[u8], u64, Vec<Fixup>)> = Vec::new();
    for (o, offs) in objs.iter().zip(&sec_off) {
        for (s, off) in o.sections.iter().zip(offs) {
            let Some(off) = *off else { continue };
            let Some(kind) = s.kind() else {
                bail!("{}: loaded section {} has no kind", o.name, s.name)
            };
            let mut fixups = Vec::with_capacity(s.relocs.len());
            for r in &s.relocs {
                let ok = match kind {
                    SecKind::Text => is_code(r.rtype),
                    SecKind::Rodata | SecKind::Data => is_data(r.rtype),
                    _ => false,
                };
                if !ok {
                    bail!(
                        "{}: relocation {:?} not allowed in a {:?} section ({})",
                        o.name,
                        r.rtype,
                        kind,
                        s.name
                    );
                }
                if r.rtype == RelocType::None {
                    continue;
                }
                let target = if is_tls_ie(r.rtype) {
                    let s = o
                        .symbols
                        .get(r.sym)
                        .ok_or_else(|| anyhow!("{}: bad symbol index {}", o.name, r.sym))?;
                    let tp = match (s.sec, tls_externs.get(s.name.as_str())) {
                        (SymSection::Undef, Some(tp)) => *tp,
                        _ => bail!(
                            "unsupported (tls): {}: TLS relocation against {}, which is not an extern TLS variable",
                            o.name,
                            s.name
                        ),
                    };
                    got_off + 8 * got_slot(GotEntry::TpOff(tp.wrapping_add(r.addend as u64)))
                } else {
                    let t = resolve(o, offs, r.sym)?.wrapping_add(r.addend as u64);
                    if is_got(r.rtype) {
                        got_off + 8 * got_slot(GotEntry::Addr(t))
                    } else {
                        t
                    }
                };
                fixups.push(Fixup {
                    offset: r.offset,
                    rtype: r.rtype,
                    target,
                });
            }
            fixups.sort_by_key(|f| f.offset);
            let mut next = 0u64;
            for f in &fixups {
                if f.offset < next {
                    bail!(
                        "{}: overlapping relocations at {:#x} in section {}",
                        o.name,
                        f.offset,
                        s.name
                    );
                }
                next = f.offset.saturating_add(reloc_width(kind, f.rtype));
                if next > s.size {
                    bail!(
                        "{}: relocation at {:#x} past the end of section {}",
                        o.name,
                        f.offset,
                        s.name
                    );
                }
            }
            secs.push((kind, off, &s.bytes, s.size, fixups));
        }
    }

    let mut code = vec![0u8; code_end as usize];
    if perturb_bytes > 0 {
        let nop_end = align_up(text_end, 4) as usize;
        for chunk in code[..nop_end].chunks_exact_mut(4) {
            chunk.copy_from_slice(&ARM64_NOP_WORD.to_le_bytes());
        }
    }
    let mut data = vec![0u8; (data_bytes_end - data_off) as usize];
    let mut relocs = Vec::new();
    let mut ro_data = Vec::new();
    for (kind, off, bytes, size, fixups) in &secs {
        match kind {
            SecKind::Text => {
                let at = *off as usize;
                code[at..at + bytes.len()].copy_from_slice(bytes);
                for f in fixups {
                    let o = at + f.offset as usize;
                    let w = u32::from_le_bytes(code[o..o + 4].try_into().unwrap());
                    let w = patch_code(f.rtype, w, f.target, off + f.offset)?;
                    code[o..o + 4].copy_from_slice(&w.to_le_bytes());
                }
            }
            SecKind::Rodata | SecKind::Data => {
                match layout {
                    DataLayout::Interleaved => {
                        if *kind == SecKind::Rodata {
                            ro_data.push((*off, *size));
                        }
                    }
                    DataLayout::PageSeparated => {
                        if *kind == SecKind::Rodata && *size > 0 {
                            ro_data.push((*off, *size));
                        }
                    }
                }
                let at = (off - data_off) as usize;
                data[at..at + bytes.len()].copy_from_slice(bytes);
                for f in fixups {
                    let o = at + f.offset as usize;
                    let place = off + f.offset;
                    match f.rtype {
                        RelocType::Abs64 | RelocType::Abs32 => relocs.push(DataReloc {
                            off: o as u64,
                            width: reloc_width(*kind, f.rtype),
                            target: f.target,
                        }),
                        RelocType::Prel64 => {
                            let v = f.target.wrapping_sub(place);
                            data[o..o + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        RelocType::Prel32 | RelocType::Plt32 => {
                            let v = f.target.wrapping_sub(place);
                            if !(-(1i64 << 31)..(1i64 << 32)).contains(&(v as i64)) {
                                bail!("PREL32 out of range at {place:#x}");
                            }
                            data[o..o + 4].copy_from_slice(&v.to_le_bytes()[..4]);
                        }
                        t => bail!("relocation type {t:?} not allowed in data"),
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(rw_off) = page_sep_rw_off {
        let mut sorted_ro = ro_data.clone();
        sorted_ro.sort_by_key(|&(o, _)| o);
        let mut cur = data_off;
        for (o, n) in sorted_ro {
            if cur < o {
                ro_data.push((cur, o - cur));
            }
            cur = cur.max(o + n);
        }
        if cur < rw_off {
            ro_data.push((cur, rw_off - cur));
        }
    }

    let mut symbols = Vec::new();
    for (o, offs) in objs.iter().zip(&sec_off) {
        let mut syms = Vec::new();
        for s in &o.symbols {
            if !matches!(s.kind, SymKind::Func | SymKind::Object) {
                continue;
            }
            let SymSection::Sec(i) = s.sec else { continue };
            let Some(off) = offs.get(i).copied().flatten() else {
                continue;
            };
            let at = off + s.value;
            if s.bind != SymBind::Local && globals.get(s.name.as_str()) != Some(&at) {
                continue;
            }
            syms.push((s.name.clone(), at));
        }
        syms.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        symbols.extend(syms);
    }

    let li = LinkedImage {
        code,
        data_off,
        data,
        bss: data_end - data_bytes_end,
        ro_data,
        extern_data,
        got_off,
        got,
        relocs,
        symbols,
        stubs,
        sec_off,
        extern_tls,
    };
    check_well_formed(&li)?;
    Ok(li)
}

fn check_well_formed(li: &LinkedImage) -> Result<()> {
    let code_len = li.code.len() as u64;
    let data_len = li.data.len() as u64;
    let ok = code_len <= li.data_off
        && li.data_off % PAGE_SIZE == 0
        && li.data_end() <= li.got_off
        && li.got_off % 8 == 0
        && li
            .ro_data
            .iter()
            .all(|&(o, n)| li.data_off <= o && o + n <= li.data_end())
        && li
            .extern_data
            .iter()
            .all(|(_, o, n)| li.data_end() <= *o && o + n <= li.got_off)
        && li
            .relocs
            .iter()
            .all(|r| (r.width == 8 || r.width == 4) && r.off + r.width <= data_len)
        && li.stubs.iter().all(|(_, s)| s + 4 <= code_len);
    if !ok {
        bail!("internal error: the linked image is malformed");
    }
    Ok(())
}
