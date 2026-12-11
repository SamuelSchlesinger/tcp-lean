// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Static `.rodata` constant and indexed lookup-table inlining for High-IR emission.
//!
//! Tracks symbolic `.rodata` address expressions (`SymConst` and `SymIndexed`) during
//! High-IR lowering, resolves relocation-free scalar loads and contiguous indexed tables
//! against [`RodataStore`], and emits Lean 4 definitions, expressions, and slice
//! requirements targeting `ProofLib.VDec.High.Rodata`.

#![allow(dead_code)]

use crate::atoms::{RodataStore, TargetRef};
use crate::decode::MemWidth;
use crate::emit::fmt_int;
use crate::fn_lift::CallSig;
use std::fmt::Write;

/// Default upper bound on the number of elements extracted from a single `.rodata`
/// lookup table so huge binary blobs never blow up generated Lean module sizes.
pub const DEFAULT_MAX_TABLE_ENTRIES: usize = 256;

/// Byte width of a [`MemWidth`] access (`1`, `2`, `4`, or `8`).
#[inline]
pub const fn mem_width_bytes(width: MemWidth) -> u64 {
    match width {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

/// Bit width of a [`MemWidth`] access (`8`, `16`, `32`, or `64`).
#[inline]
pub const fn mem_width_bits(width: MemWidth) -> u32 {
    match width {
        MemWidth::B8 => 8,
        MemWidth::H16 => 16,
        MemWidth::W32 => 32,
        MemWidth::X64 => 64,
    }
}

/// Returns `true` when `stride` is a valid scalar element stride (`1`, `2`, `4`, or `8` bytes).
#[inline]
const fn is_valid_elem_stride(stride: u64) -> bool {
    matches!(stride, 1 | 2 | 4 | 8)
}

/// Extract a human-readable atom or symbol identifier from a [`TargetRef`].
fn target_ident(target: &TargetRef) -> String {
    match target {
        TargetRef::Atom { id_expr, .. } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            short.strip_suffix("AtomId").unwrap_or(short).to_string()
        }
        TargetRef::Sym { name, .. } => name.clone(),
    }
}

/// Decode a raw little-endian scalar bit pattern (`raw_le`) according to `Op::Load`'s
/// `(width, signed, out64)` semantics, matching `emit_decode_load`.
pub const fn decode_scalar_load_value(
    width: MemWidth,
    signed: bool,
    out64: bool,
    raw_le: u64,
) -> u64 {
    match (width, signed, out64) {
        (MemWidth::B8, false, false) => raw_le & 0xff,
        (MemWidth::B8, false, true) => raw_le & 0xff,
        (MemWidth::B8, true, false) => ((raw_le as u8 as i8) as i32) as u32 as u64,
        (MemWidth::B8, true, true) => ((raw_le as u8 as i8) as i64) as u64,
        (MemWidth::H16, false, false) => raw_le & 0xffff,
        (MemWidth::H16, false, true) => raw_le & 0xffff,
        (MemWidth::H16, true, false) => ((raw_le as u16 as i16) as i32) as u32 as u64,
        (MemWidth::H16, true, true) => ((raw_le as u16 as i16) as i64) as u64,
        (MemWidth::W32, false, false) => raw_le & 0xffff_ffff,
        (MemWidth::W32, false, true) => raw_le & 0xffff_ffff,
        (MemWidth::W32, true, false) => raw_le & 0xffff_ffff,
        (MemWidth::W32, true, true) => ((raw_le as u32 as i32) as i64) as u64,
        (MemWidth::X64, _, false) => raw_le & 0xffff_ffff,
        (MemWidth::X64, _, true) => raw_le,
    }
}

/// Read a little-endian integer of `width` bytes from the start of `bytes`.
fn read_le_at_start(bytes: &[u8], width: MemWidth) -> Option<u64> {
    let n = mem_width_bytes(width) as usize;
    let slice = bytes.get(..n)?;
    let mut buf = [0u8; 8];
    buf[..n].copy_from_slice(slice);
    Some(u64::from_le_bytes(buf))
}

// ---------------------------------------------------------------------------
// 1. Address-origin tracking for High-IR lowering
// ---------------------------------------------------------------------------

/// An index SSA expression optionally scaled by a constant shift (`lsl #0..#3`,
/// yielding stride `1`, `2`, `4`, or `8` bytes) before being added to a symbolic base.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScaledIndex {
    /// Lean expression computing the unscaled element index.
    pub idx_expr: String,
    /// Bit width of `idx_expr` (`32` or `64`).
    pub idx_width: u32,
    /// Element stride in bytes (`1`, `2`, `4`, or `8`).
    pub elem_stride: u64,
}

impl ScaledIndex {
    /// Create an unscaled (`elem_stride = 1`) index descriptor.
    pub fn unscaled(idx_expr: impl Into<String>, idx_width: u32) -> Self {
        Self {
            idx_expr: idx_expr.into(),
            idx_width,
            elem_stride: 1,
        }
    }

    /// Create a scaled index from `shl idx, #shift` (`shift ∈ 0..=3`).
    pub fn from_shift_const(
        idx_expr: impl Into<String>,
        idx_width: u32,
        shift: u8,
    ) -> Option<Self> {
        if shift > 3 {
            return None;
        }
        Some(Self {
            idx_expr: idx_expr.into(),
            idx_width,
            elem_stride: 1u64 << shift,
        })
    }

    /// Multiply the current stride by `2^shift` (e.g., `shl #k`), returning `None` if the
    /// resulting stride exceeds 8 bytes.
    pub fn with_shift(&self, shift: u8) -> Option<Self> {
        if shift > 3 {
            return None;
        }
        let next_stride = self.elem_stride.checked_shl(shift as u32)?;
        if !is_valid_elem_stride(next_stride) {
            return None;
        }
        Some(Self {
            idx_expr: self.idx_expr.clone(),
            idx_width: self.idx_width,
            elem_stride: next_stride,
        })
    }
}

/// Symbolic `.rodata` address origin tracked on High-IR SSA values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RodataAddrOrigin {
    /// Exact constant address `symAddr sym_id + BitVec.ofInt 64 byte_offset`.
    SymConst { sym_id: usize, byte_offset: i64 },
    /// Indexed table address
    /// `symAddr sym_id + BitVec.ofInt 64 base_offset + idx_expr * elem_stride`.
    ///
    /// Covers `add base, idx`, `add base, idx, lsl #1/#2/#3`, and `shl idx, #k` + `add`.
    SymIndexed {
        sym_id: usize,
        base_offset: i64,
        idx_expr: String,
        idx_width: u32,
        elem_stride: u64,
    },
}

impl RodataAddrOrigin {
    /// Construct a constant symbolic address origin from `PureOp::SymAddr(sym_id, byte_offset)`.
    pub const fn sym_const(sym_id: usize, byte_offset: i64) -> Self {
        Self::SymConst {
            sym_id,
            byte_offset,
        }
    }

    /// Shift the address by a signed constant byte delta (`base + delta`).
    pub fn add_const(&self, delta: i64) -> Option<Self> {
        match self {
            Self::SymConst {
                sym_id,
                byte_offset,
            } => Some(Self::SymConst {
                sym_id: *sym_id,
                byte_offset: byte_offset.checked_add(delta)?,
            }),
            Self::SymIndexed {
                sym_id,
                base_offset,
                idx_expr,
                idx_width,
                elem_stride,
            } => Some(Self::SymIndexed {
                sym_id: *sym_id,
                base_offset: base_offset.checked_add(delta)?,
                idx_expr: idx_expr.clone(),
                idx_width: *idx_width,
                elem_stride: *elem_stride,
            }),
        }
    }

    /// Shift the address by `-delta` (`base - delta`).
    pub fn sub_const(&self, delta: i64) -> Option<Self> {
        let neg = delta.checked_neg()?;
        self.add_const(neg)
    }

    /// Combine a `SymConst` base with an element index and byte stride (`1`, `2`, `4`, or `8`).
    pub fn add_index(
        &self,
        idx_expr: impl Into<String>,
        idx_width: u32,
        elem_stride: u64,
    ) -> Option<Self> {
        if !is_valid_elem_stride(elem_stride) {
            return None;
        }
        match self {
            Self::SymConst {
                sym_id,
                byte_offset,
            } => Some(Self::SymIndexed {
                sym_id: *sym_id,
                base_offset: *byte_offset,
                idx_expr: idx_expr.into(),
                idx_width,
                elem_stride,
            }),
            Self::SymIndexed { .. } => None,
        }
    }

    /// Combine a `SymConst` base with a [`ScaledIndex`].
    pub fn add_scaled_index(&self, scaled: &ScaledIndex) -> Option<Self> {
        self.add_index(scaled.idx_expr.clone(), scaled.idx_width, scaled.elem_stride)
    }

    /// Commutatively combine two operands of an `Add64` instruction into a new
    /// [`RodataAddrOrigin`] when one side is a `.rodata` base and the other is either a
    /// constant byte offset or a (possibly shifted) index expression.
    pub fn combine_add(
        lhs_origin: Option<&RodataAddrOrigin>,
        rhs_origin: Option<&RodataAddrOrigin>,
        lhs_const: Option<i64>,
        rhs_const: Option<i64>,
        lhs_idx: Option<&ScaledIndex>,
        rhs_idx: Option<&ScaledIndex>,
    ) -> Option<RodataAddrOrigin> {
        match (lhs_origin, rhs_origin) {
            (Some(base), None) => {
                if let Some(delta) = rhs_const {
                    base.add_const(delta)
                } else if let Some(idx) = rhs_idx {
                    base.add_scaled_index(idx)
                } else {
                    None
                }
            }
            (None, Some(base)) => {
                if let Some(delta) = lhs_const {
                    base.add_const(delta)
                } else if let Some(idx) = lhs_idx {
                    base.add_scaled_index(idx)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Resolved `.rodata` loads, slice requirements, and per-function plan
// ---------------------------------------------------------------------------

/// Backing `.rodata` byte slice required in `VDec.High.RodataTablesOk` to justify
/// inlined scalar constants or indexed lookup tables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RodataRequirement {
    /// Symbol table index (`VDec.IR.SymId`) matching `PureOp::SymAddr(sym_id, _)`.
    pub sym_id: usize,
    /// Signed byte offset from `symAddr sym_id`.
    pub byte_offset: i64,
    /// Exact immutable `.rodata` bytes starting at `symAddr sym_id + byte_offset`.
    pub bytes: Vec<u8>,
}

/// Resolved constant scalar `.rodata` load.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRodataScalar {
    /// Symbol table index (`VDec.IR.SymId`).
    pub sym_id: usize,
    /// Signed byte offset from `symAddr sym_id`.
    pub byte_offset: i64,
    /// Target atom or symbol identifier.
    pub target_ident: String,
    /// Load width in memory.
    pub width: MemWidth,
    /// Whether the load sign-extends (`LDRSB`/`LDRSH`/`LDRSW`).
    pub signed: bool,
    /// Whether the SSA result is 64-bit (`true`) or 32-bit (`false`).
    pub out64: bool,
    /// Raw little-endian unsigned value of the loaded `width.bytes()` bytes.
    pub raw_value: u64,
    /// Exact decoded result bit pattern at the output width (`32` or `64` bits).
    pub value: u64,
    /// Backing `.rodata` slice requirement for `VDec.High.RodataTablesOk`.
    pub requirement: RodataRequirement,
}

impl ResolvedRodataScalar {
    /// Output SSA bit width (`64` if `out64`, else `32`).
    #[inline]
    pub const fn out_bits(&self) -> u32 {
        if self.out64 { 64 } else { 32 }
    }
}

/// Resolved contiguous indexed `.rodata` lookup table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRodataTable {
    /// Per-function table definition index (used in `<fn_prefix>RodataTable_<table_idx>`).
    pub table_idx: usize,
    /// Symbol table index (`VDec.IR.SymId`).
    pub sym_id: usize,
    /// Signed byte offset of element `0` from `symAddr sym_id`.
    pub base_offset: i64,
    /// Target atom or symbol identifier.
    pub target_ident: String,
    /// Element load width (`B8`, `H16`, `W32`, or `X64`).
    pub width: MemWidth,
    /// Whether the load sign-extends (`LDRSB`/`LDRSH`/`LDRSW`).
    pub signed: bool,
    /// Whether the SSA result is 64-bit (`true`) or 32-bit (`false`).
    pub out64: bool,
    /// Element stride in bytes (always equals `mem_width_bytes(width)`).
    pub elem_stride: u64,
    /// Little-endian unsigned bit pattern of each extracted table entry.
    pub entries: Vec<u64>,
    /// Backing `.rodata` slice requirement covering all `entries.len()` elements.
    pub requirement: RodataRequirement,
}

impl ResolvedRodataTable {
    /// Lean identifier `<fn_prefix>RodataTable_<table_idx>` for this table's definition.
    pub fn def_name(&self, fn_prefix: &str) -> String {
        format!("{}RodataTable_{}", fn_prefix, self.table_idx)
    }

    /// Number of elements in the extracted table.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` if the table has no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Result of resolving an `Op::Load` whose address has a tracked [`RodataAddrOrigin`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedRodataLoad {
    Scalar(ResolvedRodataScalar),
    Table {
        table: ResolvedRodataTable,
        idx_expr: String,
        idx_width: u32,
    },
}

/// Lookup context pairing a [`RodataStore`] with a function's symbol table (`CallSig`s).
#[derive(Debug, Clone, Copy)]
pub struct RodataContext<'a> {
    rodata: &'a RodataStore,
    sym_sigs: &'a [CallSig],
    default_max_table_entries: usize,
}

impl<'a> RodataContext<'a> {
    /// Construct a new [`RodataContext`] with [`DEFAULT_MAX_TABLE_ENTRIES`].
    pub const fn new(rodata: &'a RodataStore, sym_sigs: &'a [CallSig]) -> Self {
        Self {
            rodata,
            sym_sigs,
            default_max_table_entries: DEFAULT_MAX_TABLE_ENTRIES,
        }
    }

    /// Override the default maximum entry cap for indexed table extraction.
    pub const fn with_max_table_entries(mut self, cap: usize) -> Self {
        self.default_max_table_entries = cap;
        self
    }

    /// Returns `true` if the backing [`RodataStore`] has no `.rodata` atoms.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.rodata.is_empty()
    }

    /// Look up the [`CallSig`] entry for `sym_id` (O(1) when ordered by `sym_id`, with linear fallback).
    fn lookup_sig(&self, sym_id: usize) -> Option<&'a CallSig> {
        self.sym_sigs
            .get(sym_id)
            .filter(|s| s.sym_id == sym_id)
            .or_else(|| self.sym_sigs.iter().find(|s| s.sym_id == sym_id))
    }

    /// Resolve a constant-address scalar load `(symAddr sym_id + byte_offset)` against `.rodata`.
    pub fn resolve_scalar_load(
        &self,
        sym_id: usize,
        byte_offset: i64,
        width: MemWidth,
        signed: bool,
        out64: bool,
    ) -> Option<ResolvedRodataScalar> {
        let sig = self.lookup_sig(sym_id)?;
        let slice = self.rodata.lookup(&sig.target, byte_offset)?;
        let n = mem_width_bytes(width) as usize;
        let raw_bytes = slice.get(..n)?;
        let raw_value = read_le_at_start(raw_bytes, width)?;
        let value = decode_scalar_load_value(width, signed, out64, raw_value);
        let requirement = RodataRequirement {
            sym_id,
            byte_offset,
            bytes: raw_bytes.to_vec(),
        };
        Some(ResolvedRodataScalar {
            sym_id,
            byte_offset,
            target_ident: target_ident(&sig.target),
            width,
            signed,
            out64,
            raw_value,
            value,
            requirement,
        })
    }

    /// Resolve an indexed lookup-table load `(symAddr sym_id + base_offset + idx * elem_stride)`
    /// against `.rodata`.
    ///
    /// Validates that `elem_stride` is a power-of-two contiguous stride matching `width`,
    /// extracts `min(available_elems, cap)` little-endian entries (defaulting `cap` to
    /// `self.default_max_table_entries`), and returns a [`ResolvedRodataTable`].
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_table_load(
        &self,
        sym_id: usize,
        base_offset: i64,
        width: MemWidth,
        signed: bool,
        out64: bool,
        elem_stride: u64,
        max_entries: Option<usize>,
    ) -> Option<ResolvedRodataTable> {
        let elem_bytes = mem_width_bytes(width);
        if elem_stride != elem_bytes || !elem_stride.is_power_of_two() {
            return None;
        }
        let cap = max_entries.unwrap_or(self.default_max_table_entries);
        if cap == 0 {
            return None;
        }
        let sig = self.lookup_sig(sym_id)?;
        let slice = self.rodata.lookup(&sig.target, base_offset)?;
        let stride_usize = elem_bytes as usize;
        let available_elems = slice.len() / stride_usize;
        if available_elems == 0 {
            return None;
        }
        let num_entries = available_elems.min(cap);
        let byte_len = num_entries * stride_usize;
        let table_bytes = &slice[..byte_len];
        let mut entries = Vec::with_capacity(num_entries);
        for chunk in table_bytes.chunks_exact(stride_usize) {
            let mut buf = [0u8; 8];
            buf[..stride_usize].copy_from_slice(chunk);
            entries.push(u64::from_le_bytes(buf));
        }
        let requirement = RodataRequirement {
            sym_id,
            byte_offset: base_offset,
            bytes: table_bytes.to_vec(),
        };
        Some(ResolvedRodataTable {
            table_idx: 0,
            sym_id,
            base_offset,
            target_ident: target_ident(&sig.target),
            width,
            signed,
            out64,
            elem_stride,
            entries,
            requirement,
        })
    }

    /// Dispatch a tracked [`RodataAddrOrigin`] to [`Self::resolve_scalar_load`] or
    /// [`Self::resolve_table_load`].
    pub fn resolve_origin_load(
        &self,
        origin: &RodataAddrOrigin,
        width: MemWidth,
        signed: bool,
        out64: bool,
        max_entries: Option<usize>,
    ) -> Option<ResolvedRodataLoad> {
        match origin {
            RodataAddrOrigin::SymConst {
                sym_id,
                byte_offset,
            } => self
                .resolve_scalar_load(*sym_id, *byte_offset, width, signed, out64)
                .map(ResolvedRodataLoad::Scalar),
            RodataAddrOrigin::SymIndexed {
                sym_id,
                base_offset,
                idx_expr,
                idx_width,
                elem_stride,
            } => self
                .resolve_table_load(
                    *sym_id,
                    *base_offset,
                    width,
                    signed,
                    out64,
                    *elem_stride,
                    max_entries,
                )
                .map(|table| ResolvedRodataLoad::Table {
                    table,
                    idx_expr: idx_expr.clone(),
                    idx_width: *idx_width,
                }),
        }
    }
}

/// Per-function accumulator collecting deduplicated `.rodata` table definitions and
/// `VDec.High.RodataTablesOk` slice requirements during High-IR emission.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RodataPlan {
    /// Deduplicated lookup tables emitted as `private def <fn>RodataTable_<idx>`.
    pub tables: Vec<ResolvedRodataTable>,
    /// Deduplicated `.rodata` slice requirements emitted in `VDec.High.RodataTablesOk`.
    pub requirements: Vec<RodataRequirement>,
}

impl RodataPlan {
    /// Create an empty [`RodataPlan`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when no `.rodata` constants or tables were inlined.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.requirements.is_empty() && self.tables.is_empty()
    }

    /// Record a [`RodataRequirement`], deduplicating exact matches and subsume-extending
    /// shorter slices anchored at the same `(sym_id, byte_offset)`.
    ///
    /// Returns the index in `self.requirements`.
    pub fn record_requirement(&mut self, req: RodataRequirement) -> usize {
        for (idx, existing) in self.requirements.iter_mut().enumerate() {
            if existing.sym_id == req.sym_id && existing.byte_offset == req.byte_offset {
                if existing.bytes == req.bytes || existing.bytes.starts_with(&req.bytes) {
                    return idx;
                }
                if req.bytes.starts_with(&existing.bytes) {
                    existing.bytes = req.bytes;
                    return idx;
                }
            }
        }
        let idx = self.requirements.len();
        self.requirements.push(req);
        idx
    }

    /// Record the backing requirement of an inlined scalar load.
    pub fn record_scalar(&mut self, scalar: &ResolvedRodataScalar) -> usize {
        self.record_requirement(scalar.requirement.clone())
    }

    /// Register a [`ResolvedRodataTable`], reusing an existing table definition when
    /// `(sym_id, base_offset, width, entries)` already matches, and recording its backing
    /// requirement.
    ///
    /// Returns `(table_idx, req_idx)`.
    pub fn record_table_with_req(&mut self, mut tbl: ResolvedRodataTable) -> (usize, usize) {
        let req_idx = self.record_requirement(tbl.requirement.clone());
        if let Some(existing) = self.tables.iter().find(|t| {
            t.sym_id == tbl.sym_id
                && t.base_offset == tbl.base_offset
                && t.width == tbl.width
                && t.entries == tbl.entries
        }) {
            return (existing.table_idx, req_idx);
        }
        let idx = self.tables.len();
        tbl.table_idx = idx;
        self.tables.push(tbl);
        (idx, req_idx)
    }

    /// Register a [`ResolvedRodataTable`], reusing an existing table definition when
    /// `(sym_id, base_offset, width, entries)` already matches, and recording its backing
    /// requirement.
    ///
    /// Returns the assigned `table_idx` (for `<fn_prefix>RodataTable_<table_idx>`).
    pub fn record_table(&mut self, tbl: ResolvedRodataTable) -> usize {
        self.record_table_with_req(tbl).0
    }

    /// Emit all deduplicated `private def <fn_prefix>RodataTable_<idx>` definitions.
    pub fn emit_table_defs(&self, fn_prefix: &str) -> String {
        let mut out = String::new();
        for (i, tbl) in self.tables.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            out.push_str(&emit_rodata_table_def(fn_prefix, tbl));
            out.push('\n');
        }
        out
    }

    /// Emit `VDec.High.RodataTablesOk <sym_fn> <ro_var> [...]` if any `.rodata` slices were
    /// inlined, or `None` when no extra hypothesis is needed.
    pub fn emit_req_prop(&self, sym_fn: &str, ro_var: &str) -> Option<String> {
        if self.requirements.is_empty() {
            None
        } else {
            Some(emit_rodata_req_prop(&self.requirements, sym_fn, ro_var))
        }
    }
}

/// Deduplicate a slice of [`RodataRequirement`]s in deterministic first-seen order.
pub fn deduplicate_requirements(reqs: &[RodataRequirement]) -> Vec<RodataRequirement> {
    let mut plan = RodataPlan::new();
    for req in reqs {
        plan.record_requirement(req.clone());
    }
    plan.requirements
}

// ---------------------------------------------------------------------------
// 3. Lean 4 emission helpers (`ProofLib.VDec.High.Rodata`)
// ---------------------------------------------------------------------------

/// Format a fixed-width hexadecimal `BitVec` literal matching `width`.
fn fmt_bv_elem(width: MemWidth, val: u64) -> String {
    match width {
        MemWidth::B8 => format!("0x{:02x}#8", val & 0xff),
        MemWidth::H16 => format!("0x{:04x}#16", val & 0xffff),
        MemWidth::W32 => format!("0x{:08x}#32", val & 0xffff_ffff),
        MemWidth::X64 => format!("0x{:016x}#64", val),
    }
}

/// Format a Lean byte list `[0x01#8, 0x02#8, ...]`.
fn fmt_byte_list(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 + bytes.len() * 8);
    out.push('[');
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write!(out, "0x{:02x}#8", b).unwrap();
    }
    out.push(']');
    out
}

/// Wrap `expr` in parentheses unless it is already an atomic Lean identifier/literal/projection
/// or wrapped in matching outer parentheses.
fn wrap_lean_arg(expr: &str) -> String {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return "()".to_string();
    }
    if trimmed
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '\'' | '#'))
    {
        return trimmed.to_string();
    }
    if trimmed.starts_with('(') && trimmed.ends_with(')') {
        let mut depth = 0i32;
        let mut wraps_all = true;
        for (i, ch) in trimmed.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i + 1 < trimmed.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            return trimmed.to_string();
        }
    }
    format!("({})", trimmed)
}

/// Emit `@[expose] def <fn_prefix>RodataTable_<idx> : List (BitVec <W>) := [...]`.
///
/// Small tables are formatted on a single line; larger tables wrap cleanly across lines.
pub fn emit_rodata_table_def(fn_prefix: &str, tbl: &ResolvedRodataTable) -> String {
    let def_name = tbl.def_name(fn_prefix);
    let elem_bits = mem_width_bits(tbl.width);
    let per_line = match tbl.width {
        MemWidth::B8 => 12,
        MemWidth::H16 => 8,
        MemWidth::W32 => 6,
        MemWidth::X64 => 4,
    };
    let inline_limit = match tbl.width {
        MemWidth::B8 => 8,
        MemWidth::H16 => 6,
        MemWidth::W32 => 4,
        MemWidth::X64 => 2,
    };

    let mut out = String::new();
    if tbl.entries.len() <= inline_limit {
        write!(
            out,
            "@[expose] def {} : List (BitVec {}) := [",
            def_name, elem_bits
        )
        .unwrap();
        for (i, &v) in tbl.entries.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(&fmt_bv_elem(tbl.width, v));
        }
        out.push(']');
    } else {
        writeln!(
            out,
            "@[expose] def {} : List (BitVec {}) := [",
            def_name, elem_bits
        )
        .unwrap();
        for (row_idx, chunk) in tbl.entries.chunks(per_line).enumerate() {
            let is_last_row = (row_idx + 1) * per_line >= tbl.entries.len();
            out.push_str("  ");
            for (j, &v) in chunk.iter().enumerate() {
                if j > 0 {
                    out.push_str(", ");
                }
                out.push_str(&fmt_bv_elem(tbl.width, v));
            }
            if !is_last_row {
                out.push(',');
            }
            out.push('\n');
        }
        out.push(']');
    }
    out
}

/// Emit the exact Lean `BitVec` constant expression for a resolved scalar `.rodata` load
/// (already zero-/sign-extended or truncated to `32` or `64` bits).
pub fn emit_rodata_scalar_expr(scalar: &ResolvedRodataScalar) -> String {
    format!("0x{:x}#{}", scalar.value, scalar.out_bits())
}

/// Return the `VDec.High.roTableLookup{8,16,32,64}` helper name for `width`.
#[inline]
pub const fn ro_table_lookup_fn(width: MemWidth) -> &'static str {
    match width {
        MemWidth::B8 => "VDec.High.roTableLookup8",
        MemWidth::H16 => "VDec.High.roTableLookup16",
        MemWidth::W32 => "VDec.High.roTableLookup32",
        MemWidth::X64 => "VDec.High.roTableLookup64",
    }
}

/// Emit the unextended `VDec.High.roTableLookup{8,16,32,64} <table_def_name> <idx>` call.
pub fn emit_rodata_lookup_raw(table_def_name: &str, width: MemWidth, idx_expr: &str) -> String {
    format!(
        "{} {} {}",
        ro_table_lookup_fn(width),
        table_def_name,
        wrap_lean_arg(idx_expr)
    )
}

/// Emit an indexed `.rodata` table lookup expression using `VDec.High.roTableLookup{8,16,32,64}`,
/// including sign/zero extension or truncation matching `Op::Load`'s `(width, signed, out64)`.
pub fn emit_rodata_lookup_expr(
    table_def_name: &str,
    tbl: &ResolvedRodataTable,
    idx_expr: &str,
) -> String {
    let raw = emit_rodata_lookup_raw(table_def_name, tbl.width, idx_expr);
    match (tbl.width, tbl.signed, tbl.out64) {
        (MemWidth::B8, false, false) | (MemWidth::H16, false, false) => {
            format!("({}).map (·.zeroExtend 32)", raw)
        }
        (MemWidth::B8, false, true)
        | (MemWidth::H16, false, true)
        | (MemWidth::W32, false, true) => {
            format!("({}).map (·.zeroExtend 64)", raw)
        }
        (MemWidth::B8, true, false) | (MemWidth::H16, true, false) => {
            format!("({}).map (·.signExtend 32)", raw)
        }
        (MemWidth::B8, true, true)
        | (MemWidth::H16, true, true)
        | (MemWidth::W32, true, true) => {
            format!("({}).map (·.signExtend 64)", raw)
        }
        (MemWidth::W32, false, false)
        | (MemWidth::W32, true, false)
        | (MemWidth::X64, _, true) => raw,
        (MemWidth::X64, _, false) => format!("({}).map (·.truncate 32)", raw),
    }
}

/// Emit a single `VDec.High.RodataSliceSpec` record literal matching `req`.
pub fn emit_rodata_spec_entry(req: &RodataRequirement) -> String {
    format!(
        "{{ symId := {}, byteOffset := {}, bytes := {} }}",
        req.sym_id,
        fmt_int(req.byte_offset),
        fmt_byte_list(&req.bytes)
    )
}

/// Emit `VDec.High.RodataTablesOk <sym_fn> <ro_var> [<spec_0>, ...]`.
pub fn emit_rodata_req_prop(reqs: &[RodataRequirement], sym_fn: &str, ro_var: &str) -> String {
    let deduped = deduplicate_requirements(reqs);
    let mut out = format!(
        "VDec.High.RodataTablesOk {} {} [",
        wrap_lean_arg(sym_fn),
        wrap_lean_arg(ro_var)
    );
    for (i, req) in deduped.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&emit_rodata_spec_entry(req));
    }
    out.push(']');
    out
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_atom_sig(sym_id: usize, id_expr: &str, sec_off: u64) -> CallSig {
        CallSig {
            sym_id,
            target: TargetRef::Atom {
                id_expr: id_expr.to_string(),
                sec_off,
            },
            arg_count: 0,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }
    }

    fn mk_sym_sig(sym_id: usize, name: &str) -> CallSig {
        CallSig {
            sym_id,
            target: TargetRef::Sym {
                name: name.to_string(),
                weak: false,
            },
            arg_count: 0,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }
    }

    #[test]
    fn scalar_loads_unsigned_and_signed_all_widths() {
        let mut store = RodataStore::default();
        // Bytes:
        // [0]     = 0xfe (u8=254, i8=-2)
        // [2..4]  = 0xfe, 0xff (LE u16=0xfffe, i16=-2)
        // [4..8]  = 0x01, 0x00, 0x00, 0x80 (LE u32=0x80000001, i32=-2147483647)
        // [8..16] = 0x78, 0x56, 0x34, 0x12, 0xef, 0xcd, 0xab, 0x90 (LE u64=0x90abcdef12345678)
        let bytes = vec![
            0xfe, 0x00, 0xfe, 0xff, 0x01, 0x00, 0x00, 0x80, 0x78, 0x56, 0x34, 0x12, 0xef, 0xcd,
            0xab, 0x90,
        ];
        store.insert_rodata("constPool", bytes);
        let sigs = vec![mk_atom_sig(0, "MyMod.constPoolAtomId", 0)];
        let ctx = RodataContext::new(&store, &sigs);

        // u8 -> 32 & 64
        let u8_32 = ctx
            .resolve_scalar_load(0, 0, MemWidth::B8, false, false)
            .unwrap();
        assert_eq!(u8_32.raw_value, 0xfe);
        assert_eq!(u8_32.value, 0xfe);
        assert_eq!(u8_32.target_ident, "constPool");
        assert_eq!(emit_rodata_scalar_expr(&u8_32), "0xfe#32");

        let u8_64 = ctx
            .resolve_scalar_load(0, 0, MemWidth::B8, false, true)
            .unwrap();
        assert_eq!(u8_64.value, 0xfe);
        assert_eq!(emit_rodata_scalar_expr(&u8_64), "0xfe#64");

        // i8 -> 32 & 64 (sign-extended)
        let i8_32 = ctx
            .resolve_scalar_load(0, 0, MemWidth::B8, true, false)
            .unwrap();
        assert_eq!(i8_32.value, 0xffff_fffe);
        assert_eq!(emit_rodata_scalar_expr(&i8_32), "0xfffffffe#32");

        let i8_64 = ctx
            .resolve_scalar_load(0, 0, MemWidth::B8, true, true)
            .unwrap();
        assert_eq!(i8_64.value, 0xffff_ffff_ffff_fffe);
        assert_eq!(emit_rodata_scalar_expr(&i8_64), "0xfffffffffffffffe#64");

        // u16 / i16 -> 32 & 64
        let u16_32 = ctx
            .resolve_scalar_load(0, 2, MemWidth::H16, false, false)
            .unwrap();
        assert_eq!(u16_32.raw_value, 0xfffe);
        assert_eq!(u16_32.value, 0xfffe);
        assert_eq!(emit_rodata_scalar_expr(&u16_32), "0xfffe#32");

        let i16_32 = ctx
            .resolve_scalar_load(0, 2, MemWidth::H16, true, false)
            .unwrap();
        assert_eq!(i16_32.value, 0xffff_fffe);
        assert_eq!(emit_rodata_scalar_expr(&i16_32), "0xfffffffe#32");

        let i16_64 = ctx
            .resolve_scalar_load(0, 2, MemWidth::H16, true, true)
            .unwrap();
        assert_eq!(i16_64.value, 0xffff_ffff_ffff_fffe);
        assert_eq!(emit_rodata_scalar_expr(&i16_64), "0xfffffffffffffffe#64");

        // u32 / i32 -> 32 & 64
        let u32_64 = ctx
            .resolve_scalar_load(0, 4, MemWidth::W32, false, true)
            .unwrap();
        assert_eq!(u32_64.value, 0x8000_0001);
        assert_eq!(emit_rodata_scalar_expr(&u32_64), "0x80000001#64");

        let i32_64 = ctx
            .resolve_scalar_load(0, 4, MemWidth::W32, true, true)
            .unwrap();
        assert_eq!(i32_64.value, 0xffff_ffff_8000_0001);
        assert_eq!(emit_rodata_scalar_expr(&i32_64), "0xffffffff80000001#64");

        let i32_32 = ctx
            .resolve_scalar_load(0, 4, MemWidth::W32, true, false)
            .unwrap();
        assert_eq!(i32_32.value, 0x8000_0001);
        assert_eq!(emit_rodata_scalar_expr(&i32_32), "0x80000001#32");

        // u64 -> 64 & truncated 32
        let u64_64 = ctx
            .resolve_scalar_load(0, 8, MemWidth::X64, false, true)
            .unwrap();
        assert_eq!(u64_64.value, 0x90ab_cdef_1234_5678);
        assert_eq!(emit_rodata_scalar_expr(&u64_64), "0x90abcdef12345678#64");

        let u64_32 = ctx
            .resolve_scalar_load(0, 8, MemWidth::X64, false, false)
            .unwrap();
        assert_eq!(u64_32.value, 0x1234_5678);
        assert_eq!(emit_rodata_scalar_expr(&u64_32), "0x12345678#32");
        assert_eq!(
            u64_32.requirement,
            RodataRequirement {
                sym_id: 0,
                byte_offset: 8,
                bytes: vec![0x78, 0x56, 0x34, 0x12, 0xef, 0xcd, 0xab, 0x90],
            }
        );
    }

    #[test]
    fn scalar_load_rejects_out_of_bounds_and_missing_targets() {
        let mut store = RodataStore::default();
        store.insert_rodata("tiny", vec![0x11, 0x22, 0x33]);
        let sigs = vec![
            mk_atom_sig(0, "tinyAtomId", 0),
            mk_atom_sig(1, "tinyAtomId", 2),
            mk_sym_sig(2, "missing_sym"),
        ];
        let ctx = RodataContext::new(&store, &sigs);

        // Partial out-of-bounds: only 3 bytes, asking for 4.
        assert!(
            ctx.resolve_scalar_load(0, 0, MemWidth::W32, false, false)
                .is_none()
        );
        // Exact boundary passes, 1 past fails.
        assert!(
            ctx.resolve_scalar_load(0, 1, MemWidth::H16, false, false)
                .is_some()
        );
        assert!(
            ctx.resolve_scalar_load(0, 2, MemWidth::H16, false, false)
                .is_none()
        );
        // Negative effective offset fails.
        assert!(
            ctx.resolve_scalar_load(0, -1, MemWidth::B8, false, false)
                .is_none()
        );
        // Negative relative offset on non-zero sec_off succeeds when effective offset >= 0.
        let neg_ok = ctx
            .resolve_scalar_load(1, -2, MemWidth::H16, false, false)
            .unwrap();
        assert_eq!(neg_ok.value, 0x2211);
        assert_eq!(neg_ok.requirement.byte_offset, -2);
        // Missing target and unknown sym_id fail closed.
        assert!(
            ctx.resolve_scalar_load(2, 0, MemWidth::B8, false, false)
                .is_none()
        );
        assert!(
            ctx.resolve_scalar_load(99, 0, MemWidth::B8, false, false)
                .is_none()
        );
    }

    #[test]
    fn indexed_table_loads_all_widths_and_lean_emission() {
        let mut store = RodataStore::default();
        store.insert_rodata("tbl8", vec![0x0a, 0x1b, 0xff, 0x80]);
        store.insert_rodata(
            "tbl16",
            vec![0x01, 0x00, 0x02, 0x01, 0xfe, 0xff], // 0x0001, 0x0102, 0xfffe
        );
        // 3 full u32 entries + 2 trailing bytes (must extract exactly 3 entries = 12 bytes).
        store.insert_rodata(
            "tbl32",
            vec![
                0x00, 0x00, 0x00, 0x00, 0x96, 0x30, 0x07, 0x77, 0x2c, 0x61, 0x0e, 0xee, 0xaa, 0xbb,
            ],
        );
        store.insert_rodata(
            "tbl64",
            vec![
                0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0xf0, 0xde, 0xbc, 0x9a, 0x78, 0x56,
                0x34, 0x12,
            ],
        );

        let sigs = vec![
            mk_sym_sig(0, "tbl8"),
            mk_sym_sig(1, "tbl16"),
            mk_sym_sig(2, "tbl32"),
            mk_sym_sig(3, "tbl64"),
        ];
        let ctx = RodataContext::new(&store, &sigs);

        // u8 unsigned -> 32-bit
        let t8 = ctx
            .resolve_table_load(0, 0, MemWidth::B8, false, false, 1, None)
            .unwrap();
        assert_eq!(t8.entries, vec![0x0a, 0x1b, 0xff, 0x80]);
        assert_eq!(
            emit_rodata_table_def("foo", &t8),
            "@[expose] def fooRodataTable_0 : List (BitVec 8) := [0x0a#8, 0x1b#8, 0xff#8, 0x80#8]"
        );
        assert_eq!(
            emit_rodata_lookup_expr("fooRodataTable_0", &t8, "idx"),
            "(VDec.High.roTableLookup8 fooRodataTable_0 idx).map (·.zeroExtend 32)"
        );

        // i8 signed -> 64-bit
        let t8s = ctx
            .resolve_table_load(0, 0, MemWidth::B8, true, true, 1, None)
            .unwrap();
        assert_eq!(
            emit_rodata_lookup_expr("fooRodataTable_0", &t8s, "x + 1#64"),
            "(VDec.High.roTableLookup8 fooRodataTable_0 (x + 1#64)).map (·.signExtend 64)"
        );

        // u16 signed -> 32-bit
        let mut t16 = ctx
            .resolve_table_load(1, 0, MemWidth::H16, true, false, 2, None)
            .unwrap();
        t16.table_idx = 1;
        assert_eq!(t16.entries, vec![0x0001, 0x0102, 0xfffe]);
        assert_eq!(
            emit_rodata_table_def("foo", &t16),
            "@[expose] def fooRodataTable_1 : List (BitVec 16) := [0x0001#16, 0x0102#16, 0xfffe#16]"
        );
        assert_eq!(
            emit_rodata_lookup_expr("fooRodataTable_1", &t16, "i"),
            "(VDec.High.roTableLookup16 fooRodataTable_1 i).map (·.signExtend 32)"
        );

        // u32 unsigned -> 32-bit (no extension) and -> 64-bit (zeroExtend 64)
        let mut t32 = ctx
            .resolve_table_load(2, 0, MemWidth::W32, false, false, 4, None)
            .unwrap();
        t32.table_idx = 2;
        assert_eq!(t32.entries, vec![0x0000_0000, 0x7707_3096, 0xee0e_612c]);
        assert_eq!(t32.requirement.bytes.len(), 12);
        assert_eq!(
            emit_rodata_table_def("crc", &t32),
            "@[expose] def crcRodataTable_2 : List (BitVec 32) := [0x00000000#32, 0x77073096#32, 0xee0e612c#32]"
        );
        assert_eq!(
            emit_rodata_lookup_expr("crcRodataTable_2", &t32, "b"),
            "VDec.High.roTableLookup32 crcRodataTable_2 b"
        );
        let t32_64 = ctx
            .resolve_table_load(2, 0, MemWidth::W32, false, true, 4, Some(2))
            .unwrap();
        assert_eq!(t32_64.entries, vec![0x0000_0000, 0x7707_3096]);
        assert_eq!(t32_64.requirement.bytes.len(), 8);
        assert_eq!(
            emit_rodata_lookup_expr("crcRodataTable_2", &t32_64, "b"),
            "(VDec.High.roTableLookup32 crcRodataTable_2 b).map (·.zeroExtend 64)"
        );

        // u64 -> 64-bit (no cast) and -> 32-bit (truncate 32)
        let mut t64 = ctx
            .resolve_table_load(3, 0, MemWidth::X64, false, true, 8, None)
            .unwrap();
        t64.table_idx = 3;
        assert_eq!(
            t64.entries,
            vec![0x0807_0605_0403_0201, 0x1234_5678_9abc_def0]
        );
        assert_eq!(
            emit_rodata_table_def("hash", &t64),
            "@[expose] def hashRodataTable_3 : List (BitVec 64) := [0x0807060504030201#64, 0x123456789abcdef0#64]"
        );
        assert_eq!(
            emit_rodata_lookup_expr("hashRodataTable_3", &t64, "k"),
            "VDec.High.roTableLookup64 hashRodataTable_3 k"
        );
        let t64_32 = ctx
            .resolve_table_load(3, 0, MemWidth::X64, false, false, 8, None)
            .unwrap();
        assert_eq!(
            emit_rodata_lookup_expr("hashRodataTable_3", &t64_32, "k"),
            "(VDec.High.roTableLookup64 hashRodataTable_3 k).map (·.truncate 32)"
        );

        // Mismatched stride or cap == 0 rejected.
        assert!(
            ctx.resolve_table_load(2, 0, MemWidth::W32, false, false, 2, None)
                .is_none()
        );
        assert!(
            ctx.resolve_table_load(2, 0, MemWidth::W32, false, false, 8, None)
                .is_none()
        );
        assert!(
            ctx.resolve_table_load(2, 0, MemWidth::W32, false, false, 4, Some(0))
                .is_none()
        );
    }

    #[test]
    fn addr_origin_tracking_and_dispatch() {
        let mut store = RodataStore::default();
        store.insert_rodata(
            "tab",
            vec![
                0x10, 0x00, 0x00, 0x00, // offset 0
                0x20, 0x00, 0x00, 0x00, // offset 4
                0x30, 0x00, 0x00, 0x00, // offset 8
            ],
        );
        let sigs = vec![mk_sym_sig(0, "tab")];
        let ctx = RodataContext::new(&store, &sigs);

        let base = RodataAddrOrigin::sym_const(0, 0);
        let shifted = base.add_const(4).unwrap();
        assert_eq!(
            shifted,
            RodataAddrOrigin::SymConst {
                sym_id: 0,
                byte_offset: 4,
            }
        );

        // Scalar dispatch via SymConst
        match ctx
            .resolve_origin_load(&shifted, MemWidth::W32, false, false, None)
            .unwrap()
        {
            ResolvedRodataLoad::Scalar(s) => assert_eq!(s.value, 0x20),
            _ => panic!("expected scalar load"),
        }

        // Indexed dispatch via shl idx, #2 + add base, scaled_idx
        let scaled = ScaledIndex::unscaled("idx", 64).with_shift(2).unwrap();
        assert_eq!(scaled.elem_stride, 4);
        assert!(ScaledIndex::unscaled("idx", 64).with_shift(4).is_none());

        let indexed =
            RodataAddrOrigin::combine_add(None, Some(&base), None, None, Some(&scaled), None)
                .unwrap();
        assert_eq!(
            indexed,
            RodataAddrOrigin::SymIndexed {
                sym_id: 0,
                base_offset: 0,
                idx_expr: "idx".to_string(),
                idx_width: 64,
                elem_stride: 4,
            }
        );

        // Adding a constant bias after indexing shifts base_offset.
        let biased = indexed.add_const(4).unwrap();
        match ctx
            .resolve_origin_load(&biased, MemWidth::W32, false, false, None)
            .unwrap()
        {
            ResolvedRodataLoad::Table {
                table,
                idx_expr,
                idx_width,
            } => {
                assert_eq!(idx_expr, "idx");
                assert_eq!(idx_width, 64);
                assert_eq!(table.entries, vec![0x20, 0x30]);
            }
            _ => panic!("expected table load"),
        }
    }

    #[test]
    fn requirement_deduplication_and_plan_emission() {
        let mut store = RodataStore::default();
        store.insert_rodata(
            "pool",
            vec![0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08],
        );
        let sigs = vec![mk_sym_sig(0, "pool")];
        let ctx = RodataContext::new(&store, &sigs);

        let mut plan = RodataPlan::new();
        assert!(plan.is_empty());
        assert!(plan.emit_req_prop("symAddr", "ro").is_none());

        // Scalar u8 at offset 0, then duplicate scalar u8 at offset 0.
        let s1 = ctx
            .resolve_scalar_load(0, 0, MemWidth::B8, false, false)
            .unwrap();
        let i1 = plan.record_scalar(&s1);
        let i2 = plan.record_scalar(&s1);
        assert_eq!(i1, 0);
        assert_eq!(i2, 0);
        assert_eq!(plan.requirements.len(), 1);
        assert_eq!(plan.requirements[0].bytes, vec![0x01]);

        // Longer u32 table at the same (sym_id=0, byte_offset=0) subsumes the 1-byte prefix.
        let t_u32 = ctx
            .resolve_table_load(0, 0, MemWidth::W32, false, false, 4, None)
            .unwrap();
        let tid0 = plan.record_table(t_u32.clone());
        assert_eq!(tid0, 0);
        assert_eq!(plan.requirements.len(), 1);
        assert_eq!(
            plan.requirements[0].bytes,
            vec![0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]
        );

        // Same table loaded with signed/64-bit extension reuses table_idx 0 and requirement 0.
        let t_i32_64 = ctx
            .resolve_table_load(0, 0, MemWidth::W32, true, true, 4, None)
            .unwrap();
        let tid_dup = plan.record_table(t_i32_64);
        assert_eq!(tid_dup, 0);
        assert_eq!(plan.tables.len(), 1);
        assert_eq!(plan.requirements.len(), 1);

        // Separate offset adds a second requirement entry.
        let s_off4 = ctx
            .resolve_scalar_load(0, 4, MemWidth::H16, false, false)
            .unwrap();
        let i_off4 = plan.record_scalar(&s_off4);
        assert_eq!(i_off4, 1);
        assert_eq!(plan.requirements.len(), 2);

        let prop = plan.emit_req_prop("symAddr", "ro").unwrap();
        assert_eq!(
            prop,
            "VDec.High.RodataTablesOk symAddr ro [\
             { symId := 0, byteOffset := 0, bytes := [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8] }, \
             { symId := 0, byteOffset := 4, bytes := [0x05#8, 0x06#8] }]"
        );

        // Negative offset formatting check.
        let neg_req = RodataRequirement {
            sym_id: 2,
            byte_offset: -4,
            bytes: vec![0xab, 0xcd],
        };
        assert_eq!(
            emit_rodata_spec_entry(&neg_req),
            "{ symId := 2, byteOffset := (-4), bytes := [0xab#8, 0xcd#8] }"
        );
    }

    #[test]
    fn table_cap_and_multiline_formatting() {
        let mut store = RodataStore::default();
        // 300 u8 entries -> default cap (256) truncates cleanly.
        let blob: Vec<u8> = (0u16..300).map(|i| (i & 0xff) as u8).collect();
        store.insert_rodata("big", blob);
        let sigs = vec![mk_sym_sig(0, "big")];
        let ctx = RodataContext::new(&store, &sigs);

        let tbl = ctx
            .resolve_table_load(0, 0, MemWidth::B8, false, false, 1, None)
            .unwrap();
        assert_eq!(tbl.len(), DEFAULT_MAX_TABLE_ENTRIES);
        assert_eq!(tbl.requirement.bytes.len(), DEFAULT_MAX_TABLE_ENTRIES);

        let def_str = emit_rodata_table_def("fn0", &tbl);
        assert!(def_str.starts_with("@[expose] def fn0RodataTable_0 : List (BitVec 8) := [\n"));
        assert!(def_str.ends_with("\n]"));
        assert!(def_str.contains("0x00#8, 0x01#8"));
        assert!(def_str.contains("0xff#8"));
    }
}
