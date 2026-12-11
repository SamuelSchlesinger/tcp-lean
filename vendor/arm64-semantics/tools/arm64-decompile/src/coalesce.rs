// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Byte-map store coalescing for contiguous and out-of-order scalar and SIMD
//! (`stp x,x`, `str q`, `stp q,q`) struct initialization in VDec's High-IR and
//! Monadic-High emitters.
//!
//! Tracks straight-line sequences of memory stores targeting a single symbolic
//! [`StoreBase`] at byte granularity ([`RegionByteMap`]), respecting overwrite
//! semantics and conservative aliasing barriers (`Load*`, `Call*`, `Atomic*`,
//! or stores to a different base). Contiguous runs reconstruct into canonical
//! ascending-offset [`CoalescedWrite::ContiguousBytes`] payloads or 8-byte-aligned
//! [`CoalescedWrite::WordPatches`] windows with Lean emission helpers targeting
//! `VDec.Extract.writeRWRegions`, `MProg.store`, and `ProofLib.VDec.High.StoreCoalesce`.

#![allow(dead_code)]

use crate::decode::MemWidth;
use crate::lift::{BasicBlock, Op, ParamTy, PureOp};
use std::collections::{BTreeMap, BTreeSet};

/// Default maximum 8-byte word window size (`512` bytes) for [`CoalescedWrite::WordPatches`],
/// avoiding unbounded `None` padding when two writes have a large gap.
pub const DEFAULT_MAX_WORD_WINDOW: usize = 64;

/// Symbolic base pointer for tracked memory stores.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StoreBase {
    /// Block / function pointer parameter at index `i`.
    Param(usize),
    /// Stack frame alloca slot at index `i`.
    Alloca(usize),
    /// Arbitrary base pointer Lean expression (e.g., an SSA variable name).
    Expr(String),
}

impl StoreBase {
    /// Render this base pointer as a Lean expression using optional parameter names.
    pub fn lean_expr(&self, param_names: &[String]) -> String {
        match self {
            StoreBase::Param(i) => param_names
                .get(*i)
                .cloned()
                .unwrap_or_else(|| format!("p{}", i)),
            StoreBase::Alloca(i) => format!("a{}", i),
            StoreBase::Expr(expr) => expr.clone(),
        }
    }
}

/// Symbolic value of a single stored byte in a [`RegionByteMap`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ByteVal {
    /// Known constant zero byte (`0#8`).
    Zero,
    /// Known constant byte (`0xNN#8`).
    Const(u8),
    /// Byte `byte_idx` (`0 <= byte_idx < width_bytes`, little-endian) of a multi-byte
    /// scalar/vector Lean expression `expr` of width `width_bytes` bytes.
    ExprByte {
        expr: String,
        width_bytes: usize,
        byte_idx: usize,
    },
    /// Aligned full scalar/vector Lean expression `expr` of width `width_bytes` bytes
    /// (stored at byte 0 of its span; subsequent bytes `1..width_bytes` hold matching
    /// [`ByteVal::ExprByte`] entries).
    FullExpr { expr: String, width_bytes: usize },
}

impl ByteVal {
    /// Construct a constant byte, normalizing `0` to [`ByteVal::Zero`].
    pub fn from_u8(b: u8) -> Self {
        if b == 0 {
            ByteVal::Zero
        } else {
            ByteVal::Const(b)
        }
    }

    /// Return the concrete byte value if this byte is constant (`Zero` or `Const`).
    pub fn as_const_byte(&self) -> Option<u8> {
        match self {
            ByteVal::Zero => Some(0),
            ByteVal::Const(b) => Some(*b),
            ByteVal::ExprByte { .. } | ByteVal::FullExpr { .. } => None,
        }
    }

    /// Return `true` iff this byte is statically known to be `0`.
    pub fn is_zero(&self) -> bool {
        matches!(self, ByteVal::Zero | ByteVal::Const(0))
    }

    /// View an expression-backed byte uniformly as `(expr, width_bytes, byte_idx)`.
    ///
    /// [`ByteVal::FullExpr`] represents byte index `0` of its multi-byte expression.
    pub fn as_expr_byte(&self) -> Option<(&str, usize, usize)> {
        match self {
            ByteVal::FullExpr { expr, width_bytes } => Some((expr.as_str(), *width_bytes, 0)),
            ByteVal::ExprByte {
                expr,
                width_bytes,
                byte_idx,
            } => Some((expr.as_str(), *width_bytes, *byte_idx)),
            ByteVal::Zero | ByteVal::Const(_) => None,
        }
    }
}

/// Resolved constant or symbolic value for a single store operand.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreVal {
    /// Statically known integer constant (little-endian bytes truncated to store width).
    Const(u128),
    /// Symbolic Lean expression typed at the store's exact width (`BitVec (8 * width_bytes)`).
    Expr(String),
}

impl StoreVal {
    /// Expand this store operand into `width_bytes` little-endian [`ByteVal`] entries.
    pub fn expand_bytes(&self, width_bytes: usize) -> Vec<ByteVal> {
        match self {
            StoreVal::Const(v) => (0..width_bytes)
                .map(|i| {
                    let shift = i * 8;
                    let b = if shift < 128 {
                        ((v >> shift) & 0xff) as u8
                    } else {
                        0
                    };
                    ByteVal::from_u8(b)
                })
                .collect(),
            StoreVal::Expr(expr) => {
                if width_bytes == 0 {
                    return Vec::new();
                }
                let mut out = Vec::with_capacity(width_bytes);
                out.push(ByteVal::FullExpr {
                    expr: expr.clone(),
                    width_bytes,
                });
                for byte_idx in 1..width_bytes {
                    out.push(ByteVal::ExprByte {
                        expr: expr.clone(),
                        width_bytes,
                        byte_idx,
                    });
                }
                out
            }
        }
    }
}

/// A single resolved store operation recorded inside a [`RegionByteMap`] / [`StoreRun`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PendingStore {
    /// Index of the originating [`Op`] inside [`BasicBlock::ops`].
    pub op_idx: usize,
    /// Target base pointer.
    pub base: StoreBase,
    /// Non-negative byte offset relative to `base`.
    pub offset: u64,
    /// Width of the store in bytes (`1`, `2`, `4`, `8`, `16`, or `32`).
    pub width_bytes: usize,
    /// Little-endian symbolic bytes written by this store (`bytes.len() == width_bytes`).
    pub bytes: Vec<ByteVal>,
}

impl PendingStore {
    /// Construct a [`PendingStore`] from a single operand value of `width_bytes` bytes.
    pub fn from_val(
        op_idx: usize,
        base: StoreBase,
        offset: u64,
        width_bytes: usize,
        val: &StoreVal,
    ) -> Self {
        Self {
            op_idx,
            base,
            offset,
            width_bytes,
            bytes: val.expand_bytes(width_bytes),
        }
    }

    /// Construct a [`PendingStore`] from an adjacent pair of store operands
    /// (e.g., `StorePair64` with `lane_bytes = 8` or `StorePairQ` with `lane_bytes = 16`).
    pub fn from_pair(
        op_idx: usize,
        base: StoreBase,
        offset: u64,
        lane_bytes: usize,
        val1: &StoreVal,
        val2: &StoreVal,
    ) -> Self {
        let mut bytes = val1.expand_bytes(lane_bytes);
        bytes.extend(val2.expand_bytes(lane_bytes));
        Self {
            op_idx,
            base,
            offset,
            width_bytes: lane_bytes * 2,
            bytes,
        }
    }

    /// Exclusive end offset (`offset + width_bytes`), returning `None` on `u64` overflow.
    pub fn end_offset(&self) -> Option<u64> {
        self.offset.checked_add(self.width_bytes as u64)
    }
}

/// Byte-level symbolic store accumulator for a single [`StoreBase`].
///
/// Implements last-write-wins overwrite semantics across arbitrary store widths and
/// out-of-order offsets while retaining the chronological list of [`PendingStore`]s.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegionByteMap {
    /// Latest symbolic [`ByteVal`] at each written byte offset.
    pub bytes: BTreeMap<u64, ByteVal>,
    /// Chronological list of stores applied to this region.
    pub stores: Vec<PendingStore>,
}

impl RegionByteMap {
    /// Create an empty byte map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Record a [`PendingStore`], overwriting any previously written bytes at overlapping offsets.
    ///
    /// Returns `false` (leaving the map unchanged) if `store.offset + store.bytes.len()`
    /// overflows `u64` or if `store.bytes.is_empty()`.
    pub fn record_store(&mut self, store: PendingStore) -> bool {
        if store.bytes.is_empty() || store.bytes.len() != store.width_bytes {
            return false;
        }
        if store.end_offset().is_none() {
            return false;
        }
        for (i, bv) in store.bytes.iter().enumerate() {
            self.bytes.insert(store.offset + i as u64, bv.clone());
        }
        self.stores.push(store);
        true
    }

    /// Return `true` if no bytes have been recorded.
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Return the bounding byte range `(min_offset, max_offset_exclusive)`, or `None` if empty
    /// or if `max_offset + 1` overflows `u64`.
    pub fn byte_range(&self) -> Option<(u64, u64)> {
        let (&lo, _) = self.bytes.first_key_value()?;
        let (&hi_inc, _) = self.bytes.last_key_value()?;
        let hi = hi_inc.checked_add(1)?;
        Some((lo, hi))
    }

    /// Return `true` iff the written bytes form a single non-empty contiguous interval `[lo, hi)`.
    pub fn is_contiguous(&self) -> bool {
        let Some((lo, hi)) = self.byte_range() else {
            return false;
        };
        (hi - lo) == self.bytes.len() as u64
    }

    /// Partition all written byte offsets into maximal contiguous `(start_offset, byte_len)` spans,
    /// ordered by ascending offset.
    pub fn contiguous_spans(&self) -> Vec<(u64, usize)> {
        let mut spans = Vec::new();
        let mut cur: Option<(u64, u64)> = None;
        for &off in self.bytes.keys() {
            match cur {
                Some((start, end)) if off == end => {
                    cur = Some((start, end + 1));
                }
                Some((start, end)) => {
                    spans.push((start, (end - start) as usize));
                    cur = Some((off, off + 1));
                }
                None => {
                    cur = Some((off, off + 1));
                }
            }
        }
        if let Some((start, end)) = cur {
            spans.push((start, (end - start) as usize));
        }
        spans
    }

    /// Return sorted unique originating op indices recorded in this region.
    pub fn op_indices(&self) -> Vec<usize> {
        let set: BTreeSet<usize> = self.stores.iter().map(|s| s.op_idx).collect();
        set.into_iter().collect()
    }

    /// Return sorted unique originating op indices whose stores fall within `[start, start + len)`.
    pub fn op_indices_in_span(&self, start: u64, byte_len: usize) -> Vec<usize> {
        let Some(end) = start.checked_add(byte_len as u64) else {
            return Vec::new();
        };
        let set: BTreeSet<usize> = self
            .stores
            .iter()
            .filter(|s| {
                let Some(s_end) = s.end_offset() else {
                    return false;
                };
                s.offset < end && s_end > start
            })
            .map(|s| s.op_idx)
            .collect();
        set.into_iter().collect()
    }

    /// Reconstruct canonical ascending-offset [`CoalescedChunk`]s covering
    /// `[start_offset, start_offset + byte_len)`.
    ///
    /// Returns `None` if any byte in the range is missing or if `start_offset + byte_len`
    /// overflows `u64`.
    pub fn reconstruct_chunks(
        &self,
        start_offset: u64,
        byte_len: usize,
    ) -> Option<Vec<CoalescedChunk>> {
        if byte_len == 0 {
            return Some(Vec::new());
        }
        start_offset.checked_add(byte_len as u64)?;
        let mut slice = Vec::with_capacity(byte_len);
        for i in 0..byte_len {
            slice.push(self.bytes.get(&(start_offset + i as u64))?.clone());
        }
        Some(reconstruct_chunks_from_slice(&slice))
    }

    /// Build a [`CoalescedWrite::ContiguousBytes`] for a specific contiguous span
    /// `[start_offset, start_offset + byte_len)`.
    pub fn to_contiguous_write_for_span(
        &self,
        base: StoreBase,
        start_offset: u64,
        byte_len: usize,
    ) -> Option<CoalescedWrite> {
        if byte_len == 0 {
            return None;
        }
        let chunks = self.reconstruct_chunks(start_offset, byte_len)?;
        let original_op_indices = self.op_indices_in_span(start_offset, byte_len);
        if original_op_indices.is_empty() {
            return None;
        }
        Some(CoalescedWrite::ContiguousBytes {
            base,
            start_offset,
            byte_len,
            chunks,
            original_op_indices,
        })
    }

    /// Build a [`CoalescedWrite::ContiguousBytes`] covering the entire region if all written
    /// bytes form a single contiguous interval with no gaps.
    pub fn to_contiguous_write(&self, base: StoreBase) -> Option<CoalescedWrite> {
        if !self.is_contiguous() {
            return None;
        }
        let (lo, hi) = self.byte_range()?;
        let byte_len = usize::try_from(hi - lo).ok()?;
        self.to_contiguous_write_for_span(base, lo, byte_len)
    }

    /// Build an 8-byte-aligned [`CoalescedWrite::WordPatches`] covering all written bytes.
    ///
    /// Every 8-byte word in `[start_offset, start_offset + num_words * 8)` must be either
    /// completely written (`Some(word64_expr)`) or completely unwritten (`None`). Returns
    /// `None` if any word is partially written or if `num_words > max_words`.
    pub fn to_word_patches(&self, base: StoreBase, max_words: usize) -> Option<CoalescedWrite> {
        let (lo, hi) = self.byte_range()?;
        let start_offset = (lo / 8) * 8;
        let end_aligned = hi.checked_add(7).map(|x| (x / 8) * 8)?;
        let num_words = usize::try_from((end_aligned - start_offset) / 8).ok()?;
        if num_words == 0 || num_words > max_words {
            return None;
        }

        let mut word_exprs = Vec::with_capacity(num_words);
        for w in 0..num_words {
            let w_base = start_offset + (w as u64) * 8;
            let mut present = 0usize;
            let mut word_bytes: [Option<ByteVal>; 8] = Default::default();
            for (k, slot) in word_bytes.iter_mut().enumerate() {
                if let Some(bv) = self.bytes.get(&(w_base + k as u64)) {
                    *slot = Some(bv.clone());
                    present += 1;
                }
            }
            match present {
                0 => word_exprs.push(None),
                8 => {
                    let full: [ByteVal; 8] =
                        std::array::from_fn(|k| word_bytes[k].take().expect("all 8 bytes present"));
                    word_exprs.push(Some(reconstruct_word64_expr(&full)));
                }
                _ => return None,
            }
        }

        let original_op_indices = self.op_indices();
        if original_op_indices.is_empty() {
            return None;
        }
        Some(CoalescedWrite::WordPatches {
            base,
            start_offset,
            num_words,
            word_exprs,
            original_op_indices,
        })
    }
}

/// Maximal straight-line batch of stores targeting a single [`StoreBase`] with no
/// intervening aliasing barrier (`Load*`, `Call*`, `Atomic*`, or store to a different base).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreRun {
    /// Common base pointer for all stores in this run.
    pub base: StoreBase,
    /// Accumulated byte-level image and pending stores.
    pub byte_map: RegionByteMap,
}

impl StoreRun {
    /// Start a new empty store run for `base`.
    pub fn new(base: StoreBase) -> Self {
        Self {
            base,
            byte_map: RegionByteMap::new(),
        }
    }

    /// Record a store into this run.
    pub fn push_store(&mut self, store: PendingStore) -> bool {
        debug_assert_eq!(store.base, self.base);
        self.byte_map.record_store(store)
    }

    /// Number of original store ops accumulated in this run.
    pub fn store_count(&self) -> usize {
        self.byte_map.stores.len()
    }

    /// Sorted unique originating op indices in this run.
    pub fn op_indices(&self) -> Vec<usize> {
        self.byte_map.op_indices()
    }

    /// First originating op index in this run.
    pub fn first_op_idx(&self) -> Option<usize> {
        self.byte_map.stores.iter().map(|s| s.op_idx).min()
    }

    /// Last originating op index in this run.
    pub fn last_op_idx(&self) -> Option<usize> {
        self.byte_map.stores.iter().map(|s| s.op_idx).max()
    }

    /// Convert the entire run into a single [`CoalescedWrite::ContiguousBytes`] if contiguous.
    pub fn to_contiguous_write(&self) -> Option<CoalescedWrite> {
        self.byte_map.to_contiguous_write(self.base.clone())
    }

    /// Convert the entire run into an 8-byte-aligned [`CoalescedWrite::WordPatches`] view.
    pub fn to_word_patches(&self, max_words: usize) -> Option<CoalescedWrite> {
        self.byte_map.to_word_patches(self.base.clone(), max_words)
    }
}

/// A single contiguous piece of a [`CoalescedWrite::ContiguousBytes`] payload,
/// ordered by ascending byte offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoalescedChunk {
    /// Contiguous run of `len` zero bytes (`List.replicate <len> 0#8`).
    ZeroRun { len: usize },
    /// Contiguous run of concrete constant bytes (with at least one non-zero byte).
    ConstBytes { bytes: Vec<u8> },
    /// Full typed scalar or 128-bit vector expression (`width_bytes` in `{1, 2, 4, 8, 16}`).
    Scalar { expr: String, width_bytes: usize },
    /// Sub-slice of a wider expression after a partial overwrite:
    /// bytes `[byte_offset .. byte_offset + slice_len)` of `expr` (total width `src_width_bytes`).
    ExprSlice {
        expr: String,
        src_width_bytes: usize,
        byte_offset: usize,
        slice_len: usize,
    },
}

impl CoalescedChunk {
    /// Byte length contributed by this chunk.
    pub fn byte_len(&self) -> usize {
        match self {
            CoalescedChunk::ZeroRun { len } => *len,
            CoalescedChunk::ConstBytes { bytes } => bytes.len(),
            CoalescedChunk::Scalar { width_bytes, .. } => *width_bytes,
            CoalescedChunk::ExprSlice { slice_len, .. } => *slice_len,
        }
    }
}

/// Output representation of a coalesced batch of memory stores.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoalescedWrite {
    /// Contiguous byte range `[start_offset, start_offset + byte_len)` decomposed into
    /// ascending-offset chunks (zero runs, constant bytes, or typed scalar/vector expressions).
    ContiguousBytes {
        base: StoreBase,
        start_offset: u64,
        byte_len: usize,
        chunks: Vec<CoalescedChunk>,
        original_op_indices: Vec<usize>,
    },
    /// 8-byte-aligned word-window view matching `ProofLib.VDec.High.StoreCoalesce`
    /// (`tabulateWords` / `tabulateOptWords` / `writeOptPatches` / `wordsToOptBytes`),
    /// where `None` is an untouched gap word and `Some(expr)` is a `BitVec 64` Lean expression.
    WordPatches {
        base: StoreBase,
        start_offset: u64,
        num_words: usize,
        word_exprs: Vec<Option<String>>,
        original_op_indices: Vec<usize>,
    },
}

impl CoalescedWrite {
    /// Return the target [`StoreBase`].
    pub fn base(&self) -> &StoreBase {
        match self {
            CoalescedWrite::ContiguousBytes { base, .. }
            | CoalescedWrite::WordPatches { base, .. } => base,
        }
    }

    /// Return the starting byte offset relative to `base`.
    pub fn start_offset(&self) -> u64 {
        match self {
            CoalescedWrite::ContiguousBytes { start_offset, .. }
            | CoalescedWrite::WordPatches { start_offset, .. } => *start_offset,
        }
    }

    /// Return the originating op indices folded into this write.
    pub fn original_op_indices(&self) -> &[usize] {
        match self {
            CoalescedWrite::ContiguousBytes {
                original_op_indices,
                ..
            }
            | CoalescedWrite::WordPatches {
                original_op_indices,
                ..
            } => original_op_indices,
        }
    }
}

/// Output mode controlling how coalescable [`StoreRun`]s are materialized in a [`CoalescePlan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoalesceMode {
    /// Emit [`CoalescedWrite::ContiguousBytes`] for each contiguous span covered by `>= 2` stores.
    ContiguousBytes,
    /// Emit [`CoalescedWrite::WordPatches`] when a run of `>= 2` stores aligns cleanly to 8-byte
    /// words (allowing untouched `None` gap words), falling back to `ContiguousBytes` per span
    /// otherwise.
    WordPatches,
}

/// Configuration for block-level store coalescing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoalesceConfig {
    /// Target coalesced write representation.
    pub mode: CoalesceMode,
    /// Maximum 8-byte word count allowed in a [`CoalescedWrite::WordPatches`] window.
    pub max_word_window: usize,
}

impl Default for CoalesceConfig {
    fn default() -> Self {
        Self {
            mode: CoalesceMode::ContiguousBytes,
            max_word_window: DEFAULT_MAX_WORD_WINDOW,
        }
    }
}

/// One step in a [`CoalescePlan`] over a [`BasicBlock`]'s op sequence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoalesceStep {
    /// Emit the original op at index `op_idx` unchanged.
    Single(usize),
    /// Emit a coalesced write replacing all of `write.original_op_indices()`.
    Coalesced(CoalescedWrite),
}

/// Partition of a [`BasicBlock`]'s op sequence into original ops and coalesced writes.
///
/// Pure ops remain at their original positions as [`CoalesceStep::Single`]; whenever a run of
/// stores coalesces, earlier absorbed store ops are omitted and the [`CoalesceStep::Coalesced`]
/// step is placed at the last absorbed store's position so all operand SSA values are in scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoalescePlan {
    /// Ordered execution steps covering the block.
    pub steps: Vec<CoalesceStep>,
    /// All maximal straight-line [`StoreRun`]s discovered in the block (for diagnostics or
    /// alternate view extraction such as [`StoreRun::to_word_patches`]).
    pub runs: Vec<StoreRun>,
}

impl CoalescePlan {
    /// Count how many [`CoalesceStep::Coalesced`] writes appear in this plan.
    pub fn coalesced_count(&self) -> usize {
        self.steps
            .iter()
            .filter(|s| matches!(s, CoalesceStep::Coalesced(_)))
            .count()
    }
}

/// Known address and constant metadata for an SSA value during block-level store analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaValInfo {
    /// Rendered Lean expression for this SSA value.
    pub expr: String,
    /// Bit-width of the expression (`32`, `64`, `128`), if applicable.
    pub bits: Option<u8>,
    /// Compile-time constant value, if statically known.
    pub const_val: Option<u128>,
    /// Base pointer and static non-negative byte offset, if statically known.
    pub addr: Option<(StoreBase, u64)>,
}

/// Byte width of a scalar [`MemWidth`].
pub fn mem_width_bytes(width: MemWidth) -> usize {
    match width {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

/// Number of SSA values produced by `op`.
pub fn op_result_count(op: &Op) -> usize {
    match op {
        Op::Pure(_, _)
        | Op::Undef64
        | Op::Load { .. }
        | Op::LoadD { .. }
        | Op::LoadQ { .. }
        | Op::LoadAtomic { .. }
        | Op::AtomicRmw { .. }
        | Op::Cas { .. }
        | Op::Stxr { .. } => 1,
        Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => 2,
        Op::LoadVecN { n, .. } => *n,
        Op::Store { .. }
        | Op::StoreD { .. }
        | Op::StoreQ { .. }
        | Op::StorePair64 { .. }
        | Op::StorePairQ { .. }
        | Op::StoreVecN { .. }
        | Op::StoreAtomic { .. } => 0,
        Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => *ret_count,
    }
}

/// Return `true` iff `op` is a pure (memory-independent) operation that does not act as a
/// store-coalescing barrier.
pub fn is_pure_non_barrier(op: &Op) -> bool {
    matches!(op, Op::Pure(_, _) | Op::Undef64)
}

/// Return `true` iff `op` is one of the store instructions eligible for byte-map coalescing.
pub fn is_coalesceable_store_op(op: &Op) -> bool {
    matches!(
        op,
        Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
    )
}

fn lookup_db(env: &[SsaValInfo], db: usize) -> Option<&SsaValInfo> {
    if db >= env.len() {
        return None;
    }
    Some(&env[env.len() - 1 - db])
}

fn infer_pure_op_bits(op: &PureOp) -> Option<u8> {
    match op {
        PureOp::Const32(_)
        | PureOp::Add32
        | PureOp::Sub32
        | PureOp::Adc32
        | PureOp::Sbc32
        | PureOp::Mul32
        | PureOp::Madd32
        | PureOp::Msub32
        | PureOp::Udiv32
        | PureOp::Sdiv32
        | PureOp::And32
        | PureOp::Or32
        | PureOp::Xor32
        | PureOp::Bic32
        | PureOp::Orn32
        | PureOp::Eon32
        | PureOp::Not32
        | PureOp::Shl32
        | PureOp::Lsr32
        | PureOp::Asr32
        | PureOp::Ror32
        | PureOp::Shl32Imm(_)
        | PureOp::Lsr32Imm(_)
        | PureOp::Asr32Imm(_)
        | PureOp::Ubfm32(_, _)
        | PureOp::Sbfm32(_, _)
        | PureOp::Bfm32(_, _)
        | PureOp::Extr32(_)
        | PureOp::Rbit32
        | PureOp::Rev32
        | PureOp::Rev16_32
        | PureOp::Clz32
        | PureOp::Cls32
        | PureOp::Trunc64to32
        | PureOp::Zext8to32
        | PureOp::Zext16to32
        | PureOp::Sext8to32
        | PureOp::Sext16to32
        | PureOp::Csel32(_)
        | PureOp::Csinc32(_)
        | PureOp::Csinv32(_)
        | PureOp::Csneg32(_)
        | PureOp::Fmov32FromS => Some(32),
        PureOp::SimdInsDup { q, op, imm4, .. } if !op && (*imm4 == 0b0111 || *imm4 == 0b0101) => {
            Some(if *q { 64 } else { 32 })
        }
        PureOp::SimdGetLane { esize, .. } => Some(if *esize == 8 { 64 } else { 32 }),
        PureOp::Const128(_)
        | PureOp::Dup8b
        | PureOp::Cmeq8b
        | PureOp::CmltZero8b
        | PureOp::Umaxv8b
        | PureOp::FmovDFrom64
        | PureOp::FmovSFrom32
        | PureOp::FmovHiDFrom64
        | PureOp::SimdThreeSame { .. }
        | PureOp::SimdTwoRegMisc { .. }
        | PureOp::SimdImmShift { .. }
        | PureOp::SimdModImmRmw { .. }
        | PureOp::SimdInsDup { .. }
        | PureOp::SimdAcrossLanes { .. }
        | PureOp::SimdPermute { .. }
        | PureOp::SimdExt { .. }
        | PureOp::SimdTbl { .. }
        | PureOp::SimdThreeDiff { .. }
        | PureOp::SimdDupScalar { .. }
        | PureOp::SimdAddpScalar
        | PureOp::SimdShlScalar { .. }
        | PureOp::SimdPmull { .. }
        | PureOp::SimdReplicate { .. }
        | PureOp::SimdSetLane { .. }
        | PureOp::SimdDeinterleave { .. }
        | PureOp::SimdInterleave { .. }
        | PureOp::SimdLd4rLane { .. }
        | PureOp::SimdSetLaneFromChunk { .. } => Some(128),
        PureOp::SimdPackSingle { .. } => None,
        PureOp::AddFlags32
        | PureOp::AddFlags64
        | PureOp::SubFlags32
        | PureOp::SubFlags64
        | PureOp::AdcFlags32
        | PureOp::AdcFlags64
        | PureOp::SbcFlags32
        | PureOp::SbcFlags64
        | PureOp::AndFlags32
        | PureOp::AndFlags64
        | PureOp::Ccmp32(_, _)
        | PureOp::Ccmp64(_, _)
        | PureOp::Ccmn32(_, _)
        | PureOp::Ccmn64(_, _) => None,
        _ => Some(64),
    }
}

fn adjust_signed_offset(base_off: u64, delta_u64: u64) -> Option<u64> {
    if delta_u64 <= i64::MAX as u64 {
        base_off.checked_add(delta_u64)
    } else {
        base_off.checked_sub(delta_u64.wrapping_neg())
    }
}

fn eval_pure_ssa_info(pure_op: &PureOp, args: &[usize], env: &[SsaValInfo]) -> SsaValInfo {
    let id = env.len();
    let default_expr = format!("v{}", id);
    let bits = infer_pure_op_bits(pure_op);
    match pure_op {
        PureOp::Const32(c) => SsaValInfo {
            expr: format!("{}#32", c),
            bits: Some(32),
            const_val: Some(*c as u128),
            addr: None,
        },
        PureOp::Const64(c) => SsaValInfo {
            expr: format!("{}#64", c),
            bits: Some(64),
            const_val: Some(*c as u128),
            addr: None,
        },
        PureOp::Const128(c) => SsaValInfo {
            expr: format!("{}#128", c),
            bits: Some(128),
            const_val: Some(*c),
            addr: None,
        },
        PureOp::AllocaAddr(slot, off) => {
            let addr = u64::try_from(*off)
                .ok()
                .map(|u| (StoreBase::Alloca(*slot), u));
            SsaValInfo {
                expr: default_expr,
                bits: Some(64),
                const_val: None,
                addr,
            }
        }
        PureOp::Add64 if args.len() == 2 => {
            let a = lookup_db(env, args[0]);
            let b = lookup_db(env, args[1]);
            let const_val = match (a.and_then(|v| v.const_val), b.and_then(|v| v.const_val)) {
                (Some(x), Some(y)) => Some((x as u64).wrapping_add(y as u64) as u128),
                _ => None,
            };
            let addr = match (a.and_then(|v| v.addr.clone()), b.and_then(|v| v.const_val)) {
                (Some((base, off)), Some(c)) => {
                    adjust_signed_offset(off, c as u64).map(|o| (base, o))
                }
                _ => match (b.and_then(|v| v.addr.clone()), a.and_then(|v| v.const_val)) {
                    (Some((base, off)), Some(c)) => {
                        adjust_signed_offset(off, c as u64).map(|o| (base, o))
                    }
                    _ => None,
                },
            };
            SsaValInfo {
                expr: default_expr,
                bits: Some(64),
                const_val,
                addr,
            }
        }
        PureOp::Sub64 if args.len() == 2 => {
            let a = lookup_db(env, args[0]);
            let b = lookup_db(env, args[1]);
            let const_val = match (a.and_then(|v| v.const_val), b.and_then(|v| v.const_val)) {
                (Some(x), Some(y)) => Some((x as u64).wrapping_sub(y as u64) as u128),
                _ => None,
            };
            let addr = match (a.and_then(|v| v.addr.clone()), b.and_then(|v| v.const_val)) {
                (Some((base, off)), Some(c)) if (c as u64) <= i64::MAX as u64 => {
                    off.checked_sub(c as u64).map(|o| (base, o))
                }
                _ => None,
            };
            SsaValInfo {
                expr: default_expr,
                bits: Some(64),
                const_val,
                addr,
            }
        }
        PureOp::Xor32 if args.len() == 2 && args[0] == args[1] => SsaValInfo {
            expr: "0#32".to_string(),
            bits: Some(32),
            const_val: Some(0),
            addr: None,
        },
        PureOp::Xor64 if args.len() == 2 && args[0] == args[1] => SsaValInfo {
            expr: "0#64".to_string(),
            bits: Some(64),
            const_val: Some(0),
            addr: None,
        },
        PureOp::Zext32to64 if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| (x as u32) as u128);
            SsaValInfo {
                expr: default_expr,
                bits: Some(64),
                const_val: c,
                addr: None,
            }
        }
        PureOp::Trunc64to32 if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| (x as u32) as u128);
            SsaValInfo {
                expr: default_expr,
                bits: Some(32),
                const_val: c,
                addr: None,
            }
        }
        PureOp::Zext8to32 | PureOp::Zext8to64 if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| (x as u8) as u128);
            SsaValInfo {
                expr: default_expr,
                bits,
                const_val: c,
                addr: None,
            }
        }
        PureOp::Zext16to32 | PureOp::Zext16to64 if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| (x as u16) as u128);
            SsaValInfo {
                expr: default_expr,
                bits,
                const_val: c,
                addr: None,
            }
        }
        PureOp::Dup8b if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| u64::from_le_bytes([(x & 0xff) as u8; 8]) as u128);
            SsaValInfo {
                expr: default_expr,
                bits: Some(128),
                const_val: c,
                addr: None,
            }
        }
        PureOp::FmovDFrom64 if args.len() == 1 => {
            let c = lookup_db(env, args[0])
                .and_then(|v| v.const_val)
                .map(|x| (x as u64) as u128);
            SsaValInfo {
                expr: default_expr,
                bits: Some(128),
                const_val: c,
                addr: None,
            }
        }
        _ => SsaValInfo {
            expr: default_expr,
            bits,
            const_val: None,
            addr: None,
        },
    }
}

fn store_val_for_width(info: &SsaValInfo, width_bytes: usize) -> StoreVal {
    if let Some(c) = info.const_val {
        return StoreVal::Const(c);
    }
    let target_bits = (width_bytes * 8) as u8;
    let expr = match (info.bits, target_bits) {
        (Some(b), t) if b == t => info.expr.clone(),
        (Some(b), t) if b < t => format!("({}.zeroExtend {})", dot_recv(&info.expr), t),
        (Some(b), t) if b > t => format!("({}.truncate {})", dot_recv(&info.expr), t),
        (None, t) => format!("({}.truncate {})", dot_recv(&info.expr), t),
        _ => info.expr.clone(),
    };
    StoreVal::Expr(expr)
}

fn resolve_store_from_env(op_idx: usize, op: &Op, env: &[SsaValInfo]) -> Option<PendingStore> {
    match op {
        Op::Store { width, addr, val } => {
            let (base, off) = lookup_db(env, *addr)?.addr.clone()?;
            let width_bytes = mem_width_bytes(*width);
            let sv = store_val_for_width(lookup_db(env, *val)?, width_bytes);
            Some(PendingStore::from_val(op_idx, base, off, width_bytes, &sv))
        }
        Op::StoreD { addr, val } => {
            let (base, off) = lookup_db(env, *addr)?.addr.clone()?;
            let sv = store_val_for_width(lookup_db(env, *val)?, 8);
            Some(PendingStore::from_val(op_idx, base, off, 8, &sv))
        }
        Op::StoreQ { addr, val } => {
            let (base, off) = lookup_db(env, *addr)?.addr.clone()?;
            let sv = store_val_for_width(lookup_db(env, *val)?, 16);
            Some(PendingStore::from_val(op_idx, base, off, 16, &sv))
        }
        Op::StorePair64 { addr, val1, val2 } => {
            let (base, off) = lookup_db(env, *addr)?.addr.clone()?;
            let sv1 = store_val_for_width(lookup_db(env, *val1)?, 8);
            let sv2 = store_val_for_width(lookup_db(env, *val2)?, 8);
            Some(PendingStore::from_pair(op_idx, base, off, 8, &sv1, &sv2))
        }
        Op::StorePairQ { addr, val1, val2 } => {
            let (base, off) = lookup_db(env, *addr)?.addr.clone()?;
            let sv1 = store_val_for_width(lookup_db(env, *val1)?, 16);
            let sv2 = store_val_for_width(lookup_db(env, *val2)?, 16);
            Some(PendingStore::from_pair(op_idx, base, off, 16, &sv1, &sv2))
        }
        _ => None,
    }
}

/// Partition `blk.ops` into [`CoalesceStep::Single`] and [`CoalesceStep::Coalesced`] steps
/// using built-in SSA address and constant propagation.
pub fn plan_block_coalesce(
    blk: &BasicBlock,
    param_names: &[String],
    config: &CoalesceConfig,
) -> CoalescePlan {
    let mut env: Vec<SsaValInfo> = blk
        .params
        .iter()
        .enumerate()
        .map(|(pi, &ty)| {
            let expr = param_names
                .get(pi)
                .cloned()
                .unwrap_or_else(|| format!("p{}", pi));
            let bits = match ty {
                ParamTy::I32 => Some(32),
                ParamTy::I64 => Some(64),
                ParamTy::V128 => Some(128),
                ParamTy::Flags => None,
            };
            let addr = (ty == ParamTy::I64).then_some((StoreBase::Param(pi), 0));
            SsaValInfo {
                expr,
                bits,
                const_val: None,
                addr,
            }
        })
        .collect();

    plan_block_coalesce_with_resolver(blk, config, |op_idx, op| {
        let resolved = resolve_store_from_env(op_idx, op, &env);
        match op {
            Op::Pure(pure_op, args) => {
                let info = eval_pure_ssa_info(pure_op, args, &env);
                env.push(info);
            }
            Op::Undef64 => {
                let id = env.len();
                env.push(SsaValInfo {
                    expr: format!("v{}", id),
                    bits: Some(64),
                    const_val: None,
                    addr: None,
                });
            }
            _ => {
                let n = op_result_count(op);
                for _ in 0..n {
                    let id = env.len();
                    let bits = match op {
                        Op::Load { out64, .. }
                        | Op::LoadAtomic { out64, .. }
                        | Op::AtomicRmw { out64, .. }
                        | Op::Cas { out64, .. } => Some(if *out64 { 64 } else { 32 }),
                        Op::LoadD { .. }
                        | Op::LoadQ { .. }
                        | Op::LoadPairQ { .. }
                        | Op::LoadVecN { .. } => Some(128),
                        Op::Stxr { .. } => Some(32),
                        _ => Some(64),
                    };
                    env.push(SsaValInfo {
                        expr: format!("v{}", id),
                        bits,
                        const_val: None,
                        addr: None,
                    });
                }
            }
        }
        resolved
    })
}

/// Partition `blk.ops` into [`CoalesceStep::Single`] and [`CoalesceStep::Coalesced`] steps
/// using a caller-supplied closure `resolve_store(op_idx, op) -> Option<PendingStore>`.
///
/// The closure is called once per op in ascending `op_idx` order so emitters can keep their own
/// symbolic environment synchronized while returning resolved [`PendingStore`]s for coalesceable
/// store ops (`Store`, `StoreD`, `StoreQ`, `StorePair64`, `StorePairQ`).
pub fn plan_block_coalesce_with_resolver<F>(
    blk: &BasicBlock,
    config: &CoalesceConfig,
    mut resolve_store: F,
) -> CoalescePlan
where
    F: FnMut(usize, &Op) -> Option<PendingStore>,
{
    let mut runs: Vec<StoreRun> = Vec::new();
    let mut active_run: Option<StoreRun> = None;

    let flush = |active: &mut Option<StoreRun>, out: &mut Vec<StoreRun>| {
        if let Some(run) = active.take() {
            if !run.byte_map.is_empty() {
                out.push(run);
            }
        }
    };

    for (op_idx, op) in blk.ops.iter().enumerate() {
        let maybe_store = resolve_store(op_idx, op);
        if is_pure_non_barrier(op) {
            continue;
        }
        if is_coalesceable_store_op(op) {
            if let Some(store) = maybe_store {
                if store.end_offset().is_some() && !store.bytes.is_empty() {
                    let same_base = active_run
                        .as_ref()
                        .is_some_and(|r| r.base == store.base);
                    if !same_base {
                        flush(&mut active_run, &mut runs);
                        active_run = Some(StoreRun::new(store.base.clone()));
                    }
                    if let Some(run) = active_run.as_mut() {
                        if !run.push_store(store) {
                            flush(&mut active_run, &mut runs);
                        }
                    }
                    continue;
                }
            }
            // Unresolved store (dynamic address or overflow) is a conservative aliasing barrier.
            flush(&mut active_run, &mut runs);
        } else {
            // Load*, Call*, Atomic*, Stxr, etc. — conservative aliasing barrier.
            flush(&mut active_run, &mut runs);
        }
    }
    flush(&mut active_run, &mut runs);

    let mut absorbed: BTreeSet<usize> = BTreeSet::new();
    let mut emit_at: BTreeMap<usize, CoalescedWrite> = BTreeMap::new();

    for run in &runs {
        if run.store_count() < 2 {
            continue;
        }
        match config.mode {
            CoalesceMode::WordPatches => {
                if let Some(wp) = run.to_word_patches(config.max_word_window) {
                    let ops = wp.original_op_indices();
                    if ops.len() >= 2 {
                        let last = *ops.last().expect("ops non-empty");
                        absorbed.extend(ops.iter().copied());
                        emit_at.insert(last, wp);
                        continue;
                    }
                }
                // Fall back to contiguous-byte coalescing per maximal contiguous span.
                collect_contiguous_spans(run, &mut absorbed, &mut emit_at);
            }
            CoalesceMode::ContiguousBytes => {
                collect_contiguous_spans(run, &mut absorbed, &mut emit_at);
            }
        }
    }

    let mut steps = Vec::with_capacity(blk.ops.len());
    for op_idx in 0..blk.ops.len() {
        if let Some(write) = emit_at.remove(&op_idx) {
            steps.push(CoalesceStep::Coalesced(write));
        } else if !absorbed.contains(&op_idx) {
            steps.push(CoalesceStep::Single(op_idx));
        }
    }

    CoalescePlan { steps, runs }
}

fn collect_contiguous_spans(
    run: &StoreRun,
    absorbed: &mut BTreeSet<usize>,
    emit_at: &mut BTreeMap<usize, CoalescedWrite>,
) {
    for (span_start, span_len) in run.byte_map.contiguous_spans() {
        let Some(cw) =
            run.byte_map
                .to_contiguous_write_for_span(run.base.clone(), span_start, span_len)
        else {
            continue;
        };
        let ops = cw.original_op_indices();
        if ops.len() >= 2 {
            let last = *ops.last().expect("ops non-empty");
            absorbed.extend(ops.iter().copied());
            emit_at.insert(last, cw);
        }
    }
}

// ---------------------------------------------------------------------------
// Chunk & 64-bit word reconstruction
// ---------------------------------------------------------------------------

/// Minimum consecutive zero run length inside a mixed constant run that is split out
/// into a standalone `CoalescedChunk::ZeroRun` (`List.replicate`).
const MIN_EMBEDDED_ZERO_RUN: usize = 4;

fn count_leading_zeros(slice: &[ByteVal]) -> usize {
    slice.iter().take_while(|b| b.is_zero()).count()
}

fn reconstruct_chunks_from_slice(slice: &[ByteVal]) -> Vec<CoalescedChunk> {
    let n = slice.len();
    let mut chunks = Vec::new();
    let mut i = 0;

    while i < n {
        if slice[i].as_const_byte().is_some() {
            if slice[i].is_zero() {
                let zlen = count_leading_zeros(&slice[i..]);
                let next_is_nonzero_const = slice
                    .get(i + zlen)
                    .and_then(ByteVal::as_const_byte)
                    .is_some_and(|b| b != 0);
                if zlen >= MIN_EMBEDDED_ZERO_RUN || !next_is_nonzero_const {
                    chunks.push(CoalescedChunk::ZeroRun { len: zlen });
                    i += zlen;
                    continue;
                }
            }
            // Accumulate concrete constant bytes until a non-const byte or a large zero run.
            let mut bytes = Vec::new();
            while i < n {
                let Some(b) = slice[i].as_const_byte() else {
                    break;
                };
                if b == 0 {
                    let zlen = count_leading_zeros(&slice[i..]);
                    let next_is_nonzero_const = slice
                        .get(i + zlen)
                        .and_then(ByteVal::as_const_byte)
                        .is_some_and(|nb| nb != 0);
                    if zlen >= MIN_EMBEDDED_ZERO_RUN || !next_is_nonzero_const {
                        break;
                    }
                }
                bytes.push(b);
                i += 1;
            }
            if !bytes.is_empty() {
                chunks.push(CoalescedChunk::ConstBytes { bytes });
            }
            continue;
        }

        if let Some((expr, width_bytes, start_byte_idx)) = slice[i].as_expr_byte() {
            let mut len = 1usize;
            while i + len < n && start_byte_idx + len < width_bytes {
                if slice[i + len].as_expr_byte() == Some((expr, width_bytes, start_byte_idx + len))
                {
                    len += 1;
                } else {
                    break;
                }
            }
            if start_byte_idx == 0
                && len == width_bytes
                && matches!(width_bytes, 1 | 2 | 4 | 8 | 16)
            {
                chunks.push(CoalescedChunk::Scalar {
                    expr: expr.to_string(),
                    width_bytes,
                });
            } else {
                chunks.push(CoalescedChunk::ExprSlice {
                    expr: expr.to_string(),
                    src_width_bytes: width_bytes,
                    byte_offset: start_byte_idx,
                    slice_len: len,
                });
            }
            i += len;
            continue;
        }

        unreachable!("every ByteVal is either const or expr-backed");
    }

    chunks
}

/// Reconstruct a canonical `BitVec 64` Lean expression from 8 little-endian [`ByteVal`]s.
pub fn reconstruct_word64_expr(bytes: &[ByteVal; 8]) -> String {
    if bytes.iter().all(ByteVal::is_zero) {
        return "0#64".to_string();
    }
    if bytes.iter().all(|b| b.as_const_byte().is_some()) {
        let mut arr = [0u8; 8];
        for (i, b) in bytes.iter().enumerate() {
            arr[i] = b.as_const_byte().unwrap();
        }
        let val = u64::from_le_bytes(arr);
        return if val < 16 {
            format!("{}#64", val)
        } else {
            format!("0x{:x}#64", val)
        };
    }

    // Check full 8-byte expression or aligned 8-byte slice of a wider expression (e.g. V128).
    if let Some((expr, width_bytes, start_idx)) = bytes[0].as_expr_byte() {
        let all_contig = (1..8).all(|k| {
            start_idx + k < width_bytes
                && bytes[k].as_expr_byte() == Some((expr, width_bytes, start_idx + k))
        });
        if all_contig {
            if width_bytes == 8 && start_idx == 0 {
                return expr.to_string();
            }
            if start_idx == 0 {
                return format!("({}.truncate 64)", dot_recv(expr));
            }
            return format!(
                "({}.extractLsb' {} 64)",
                dot_recv(expr),
                start_idx * 8
            );
        }
    }

    // General sub-word little-endian packing via zeroExtend + left-shift + bitwise OR.
    let mut parts: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < 8 {
        if bytes[i].is_zero() {
            i += 1;
            continue;
        }
        if bytes[i].as_const_byte().is_some() {
            let start = i;
            let mut v = 0u64;
            while i < 8 {
                let Some(b) = bytes[i].as_const_byte() else {
                    break;
                };
                v |= u64::from(b) << ((i - start) * 8);
                i += 1;
            }
            if v != 0 {
                let shifted = v << (start * 8);
                let lit = if shifted < 16 {
                    format!("{}#64", shifted)
                } else {
                    format!("0x{:x}#64", shifted)
                };
                parts.push(lit);
            }
            continue;
        }
        if let Some((expr, width_bytes, start_idx)) = bytes[i].as_expr_byte() {
            let start = i;
            let mut len = 1usize;
            while i + len < 8 && start_idx + len < width_bytes {
                if bytes[i + len].as_expr_byte() == Some((expr, width_bytes, start_idx + len)) {
                    len += 1;
                } else {
                    break;
                }
            }
            let piece_bits = len * 8;
            let piece_expr = if start_idx == 0 && len == width_bytes {
                expr.to_string()
            } else if start_idx == 0 {
                format!("({}.truncate {})", dot_recv(expr), piece_bits)
            } else {
                format!(
                    "({}.extractLsb' {} {})",
                    dot_recv(expr),
                    start_idx * 8,
                    piece_bits
                )
            };
            let ext64 = if piece_bits == 64 {
                piece_expr
            } else {
                format!("({}.zeroExtend 64)", dot_recv(&piece_expr))
            };
            let shifted = if start == 0 {
                ext64
            } else {
                format!("({} <<< {})", ext64, start * 8)
            };
            parts.push(shifted);
            i += len;
        }
    }

    match parts.as_slice() {
        [] => "0#64".to_string(),
        [single] => single.clone(),
        many => many.join(" ||| "),
    }
}

// ---------------------------------------------------------------------------
// Lean emission helpers
// ---------------------------------------------------------------------------

fn is_atomic_lean_expr(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    if s.starts_with('(') && s.ends_with(')') {
        let mut depth = 0i32;
        for (idx, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < s.len() {
                        return false;
                    }
                }
                _ => {}
            }
        }
        return depth == 0;
    }
    if s.starts_with('[') && s.ends_with(']') {
        return !s.contains(" ++ ");
    }
    !s.chars().any(char::is_whitespace)
}

fn paren_atom(s: &str) -> String {
    if is_atomic_lean_expr(s) {
        s.to_string()
    } else {
        format!("({})", s)
    }
}

fn dot_recv(s: &str) -> String {
    let p = paren_atom(s);
    if !p.starts_with('(') && p.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
        format!("({})", p)
    } else {
        p
    }
}

fn fmt_byte_lit(b: u8) -> String {
    if b == 0 {
        "0#8".to_string()
    } else {
        format!("0x{:02x}#8", b)
    }
}

fn emit_single_chunk(chunk: &CoalescedChunk) -> String {
    match chunk {
        CoalescedChunk::ZeroRun { len } => match *len {
            0 => "[]".to_string(),
            n => format!("List.replicate {} 0#8", n),
        },
        CoalescedChunk::ConstBytes { bytes } => {
            if bytes.is_empty() {
                "[]".to_string()
            } else {
                let elems: Vec<String> = bytes.iter().copied().map(fmt_byte_lit).collect();
                format!("[{}]", elems.join(", "))
            }
        }
        CoalescedChunk::Scalar { expr, width_bytes } => {
            let arg = paren_atom(expr);
            match *width_bytes {
                1 => format!("[{}]", expr),
                2 => format!("Arm64.leBytes16 {}", arg),
                4 => format!("Arm64.leBytes32 {}", arg),
                8 => format!("Arm64.leBytes64 {}", arg),
                16 => format!("Arm64.leBytes128 {}", arg),
                w => {
                    let elems: Vec<String> = (0..w)
                        .map(|k| format!("{}.extractLsb' {} 8", arg, k * 8))
                        .collect();
                    format!("[{}]", elems.join(", "))
                }
            }
        }
        CoalescedChunk::ExprSlice {
            expr,
            byte_offset,
            slice_len,
            ..
        } => {
            let arg = dot_recv(expr);
            let slice_expr = |bits: usize| {
                if *byte_offset == 0 {
                    format!("({}.truncate {})", arg, bits)
                } else {
                    format!("({}.extractLsb' {} {})", arg, byte_offset * 8, bits)
                }
            };
            match *slice_len {
                0 => "[]".to_string(),
                1 => format!("[{}]", slice_expr(8)),
                2 => format!("Arm64.leBytes16 {}", slice_expr(16)),
                4 => format!("Arm64.leBytes32 {}", slice_expr(32)),
                8 => format!("Arm64.leBytes64 {}", slice_expr(64)),
                16 => format!("Arm64.leBytes128 {}", slice_expr(128)),
                w => {
                    let elems: Vec<String> = (0..w)
                        .map(|k| format!("{}.extractLsb' {} 8", arg, (byte_offset + k) * 8))
                        .collect();
                    format!("[{}]", elems.join(", "))
                }
            }
        }
    }
}

/// Emit a Lean `List (BitVec 8)` expression for a sequence of [`CoalescedChunk`]s.
///
/// Examples:
/// - `[ZeroRun { len: 48 }]` → `"List.replicate 48 0#8"`
/// - `[Scalar { expr: "v1", width_bytes: 8 }, Scalar { expr: "v2", width_bytes: 8 }]`
///   → `"(Arm64.leBytes64 v1) ++ (Arm64.leBytes64 v2)"`
pub fn emit_coalesced_bytes_expr(chunks: &[CoalescedChunk]) -> String {
    match chunks {
        [] => "[]".to_string(),
        [only] => emit_single_chunk(only),
        many => many
            .iter()
            .map(|c| paren_atom(&emit_single_chunk(c)))
            .collect::<Vec<_>>()
            .join(" ++ "),
    }
}

/// Format `<base>` or `(<base> + <off>#64)` as an address argument to `writeRWRegions` / `MProg.store`.
pub fn emit_base_plus_offset(base_expr: &str, offset: u64) -> String {
    if offset == 0 {
        paren_atom(base_expr)
    } else {
        format!("({} + {}#64)", base_expr, offset)
    }
}

/// Emit a Lean `List (Option (BitVec 64))` expression for a [`CoalescedWrite::WordPatches`] window,
/// matching `ProofLib.VDec.High.StoreCoalesce` (`wordsToOptBytes` / `tabulateOptWords`).
pub fn emit_opt_words_expr(word_exprs: &[Option<String>]) -> String {
    let elems: Vec<String> = word_exprs
        .iter()
        .map(|opt| match opt {
            None => "none".to_string(),
            Some(expr) => format!("some {}", paren_atom(expr)),
        })
        .collect();
    format!("[{}]", elems.join(", "))
}

fn word_run_chunks(words: &[&str]) -> Vec<CoalescedChunk> {
    let mut chunks = Vec::new();
    let mut i = 0;
    while i < words.len() {
        if words[i] == "0#64" {
            let mut z = 0;
            while i + z < words.len() && words[i + z] == "0#64" {
                z += 1;
            }
            chunks.push(CoalescedChunk::ZeroRun { len: z * 8 });
            i += z;
        } else {
            chunks.push(CoalescedChunk::Scalar {
                expr: words[i].to_string(),
                width_bytes: 8,
            });
            i += 1;
        }
    }
    chunks
}

/// Emit a `VDec.Extract.writeRWRegions` Lean expression for `write`.
///
/// For [`CoalescedWrite::ContiguousBytes`], emits:
/// `VDec.Extract.writeRWRegions <rw_var> <addr> (<bytes>)`
///
/// For [`CoalescedWrite::WordPatches`], emits a single `VDec.Extract.writeRWRegions` when all
/// words are present, or an `Option.bind` chain over maximal contiguous non-`None` word runs
/// when gaps exist.
pub fn emit_coalesced_rw_write(
    rw_var: &str,
    base_expr: &str,
    write: &CoalescedWrite,
) -> String {
    match write {
        CoalescedWrite::ContiguousBytes {
            start_offset,
            chunks,
            ..
        } => {
            let addr = emit_base_plus_offset(base_expr, *start_offset);
            let bytes = emit_coalesced_bytes_expr(chunks);
            format!(
                "VDec.Extract.writeRWRegions {} {} ({})",
                rw_var, addr, bytes
            )
        }
        CoalescedWrite::WordPatches {
            start_offset,
            word_exprs,
            ..
        } => {
            let mut sub_writes: Vec<String> = Vec::new();
            let mut i = 0;
            while i < word_exprs.len() {
                if word_exprs[i].is_none() {
                    i += 1;
                    continue;
                }
                let run_start = i;
                let mut words: Vec<&str> = Vec::new();
                while let Some(Some(w)) = word_exprs.get(i) {
                    words.push(w.as_str());
                    i += 1;
                }
                let off = start_offset + (run_start as u64) * 8;
                let addr = emit_base_plus_offset(base_expr, off);
                let chunks = word_run_chunks(&words);
                let bytes = emit_coalesced_bytes_expr(&chunks);
                sub_writes.push(format!(
                    "VDec.Extract.writeRWRegions {} {} ({})",
                    rw_var, addr, bytes
                ));
            }
            match sub_writes.as_slice() {
                [] => format!("some {}", rw_var),
                [single] => single.clone(),
                many => {
                    let mut acc = many[0].clone();
                    for next in &many[1..] {
                        acc = format!("({}).bind (fun {} => {})", acc, rw_var, next);
                    }
                    acc
                }
            }
        }
    }
}

/// Emit `MProg.store` statement(s) for Monadic-High emission of `write`.
pub fn emit_coalesced_mprog_store(base_expr: &str, write: &CoalescedWrite) -> Vec<String> {
    match write {
        CoalescedWrite::ContiguousBytes {
            start_offset,
            chunks,
            ..
        } => {
            let addr = emit_base_plus_offset(base_expr, *start_offset);
            let bytes = emit_coalesced_bytes_expr(chunks);
            vec![format!("MProg.store {} ({})", addr, bytes)]
        }
        CoalescedWrite::WordPatches {
            start_offset,
            word_exprs,
            ..
        } => {
            let mut stmts = Vec::new();
            let mut i = 0;
            while i < word_exprs.len() {
                if word_exprs[i].is_none() {
                    i += 1;
                    continue;
                }
                let run_start = i;
                let mut words: Vec<&str> = Vec::new();
                while let Some(Some(w)) = word_exprs.get(i) {
                    words.push(w.as_str());
                    i += 1;
                }
                let off = start_offset + (run_start as u64) * 8;
                let addr = emit_base_plus_offset(base_expr, off);
                let chunks = word_run_chunks(&words);
                let bytes = emit_coalesced_bytes_expr(&chunks);
                stmts.push(format!("MProg.store {} ({})", addr, bytes));
            }
            stmts
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::Term;

    /// Helper to build a `BasicBlock` using absolute SSA value IDs converted to De Bruijn indices.
    struct BlockBuilder {
        params: Vec<ParamTy>,
        ops: Vec<Op>,
        next_id: usize,
    }

    impl BlockBuilder {
        fn new(params: Vec<ParamTy>) -> Self {
            let next_id = params.len();
            Self {
                params,
                ops: Vec::new(),
                next_id,
            }
        }

        fn db(&self, id: usize) -> usize {
            self.next_id - 1 - id
        }

        fn pure(&mut self, op: PureOp, args: &[usize]) -> usize {
            let db_args = args.iter().map(|&id| self.db(id)).collect();
            self.ops.push(Op::Pure(op, db_args));
            let id = self.next_id;
            self.next_id += 1;
            id
        }

        fn add_const64(&mut self, base_id: usize, off: u64) -> usize {
            let c = self.pure(PureOp::Const64(off), &[]);
            self.pure(PureOp::Add64, &[base_id, c])
        }

        fn store(&mut self, width: MemWidth, addr_id: usize, val_id: usize) -> usize {
            let op_idx = self.ops.len();
            let a = self.db(addr_id);
            let v = self.db(val_id);
            self.ops.push(Op::Store {
                width,
                addr: a,
                val: v,
            });
            op_idx
        }

        fn store_pair64(&mut self, addr_id: usize, v1_id: usize, v2_id: usize) -> usize {
            let op_idx = self.ops.len();
            let a = self.db(addr_id);
            let v1 = self.db(v1_id);
            let v2 = self.db(v2_id);
            self.ops.push(Op::StorePair64 {
                addr: a,
                val1: v1,
                val2: v2,
            });
            op_idx
        }

        fn store_q(&mut self, addr_id: usize, val_id: usize) -> usize {
            let op_idx = self.ops.len();
            let a = self.db(addr_id);
            let v = self.db(val_id);
            self.ops.push(Op::StoreQ { addr: a, val: v });
            op_idx
        }

        fn store_pair_q(&mut self, addr_id: usize, v1_id: usize, v2_id: usize) -> usize {
            let op_idx = self.ops.len();
            let a = self.db(addr_id);
            let v1 = self.db(v1_id);
            let v2 = self.db(v2_id);
            self.ops.push(Op::StorePairQ {
                addr: a,
                val1: v1,
                val2: v2,
            });
            op_idx
        }

        fn load64(&mut self, addr_id: usize) -> usize {
            let a = self.db(addr_id);
            self.ops.push(Op::Load {
                width: MemWidth::X64,
                signed: false,
                out64: true,
                addr: a,
            });
            let id = self.next_id;
            self.next_id += 1;
            id
        }

        fn call0(&mut self, sym: usize, args: &[usize]) {
            let db_args = args.iter().map(|&id| self.db(id)).collect();
            self.ops.push(Op::Call {
                sym,
                args: db_args,
                ret_count: 0,
                vret_count: 0,
            });
        }

        fn finish(self) -> BasicBlock {
            BasicBlock {
                id: 0,
                params: self.params,
                ops: self.ops,
                term: Term::Ret(Vec::new()),
            }
        }
    }

    #[test]
    fn out_of_order_scalar_stores_coalesce_to_16_bytes() {
        // Params: dst (p0: I64), a (p1: I32), b (p2: I32), c (p3: I64)
        // Store order: off=8 (u64 c), off=0 (u32 a), off=4 (u32 b) -> contiguous [0, 16)
        let mut bb = BlockBuilder::new(vec![
            ParamTy::I64,
            ParamTy::I32,
            ParamTy::I32,
            ParamTy::I64,
        ]);
        let p_off8 = bb.add_const64(0, 8);
        let st8 = bb.store(MemWidth::X64, p_off8, 3);
        let st0 = bb.store(MemWidth::W32, 0, 1);
        let p_off4 = bb.add_const64(0, 4);
        let st4 = bb.store(MemWidth::W32, p_off4, 2);

        let blk = bb.finish();
        let names: Vec<String> = ["dst", "a", "b", "c"]
            .into_iter()
            .map(String::from)
            .collect();
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.coalesced_count(), 1);
        assert_eq!(plan.runs.len(), 1);

        let coalesced = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .expect("expected one coalesced write");

        assert_eq!(
            coalesced,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 16,
                chunks: vec![
                    CoalescedChunk::Scalar {
                        expr: "a".to_string(),
                        width_bytes: 4,
                    },
                    CoalescedChunk::Scalar {
                        expr: "b".to_string(),
                        width_bytes: 4,
                    },
                    CoalescedChunk::Scalar {
                        expr: "c".to_string(),
                        width_bytes: 8,
                    },
                ],
                original_op_indices: vec![st8, st0, st4],
            }
        );

        let rw_expr = emit_coalesced_rw_write("rw", "dst", coalesced);
        assert_eq!(
            rw_expr,
            "VDec.Extract.writeRWRegions rw dst ((Arm64.leBytes32 a) ++ (Arm64.leBytes32 b) ++ (Arm64.leBytes64 c))"
        );

        // Also check WordPatches view packs the two u32 fields into word 0.
        let wp = plan.runs[0]
            .to_word_patches(DEFAULT_MAX_WORD_WINDOW)
            .expect("aligned 16-byte word patches");
        assert_eq!(
            wp,
            CoalescedWrite::WordPatches {
                base: StoreBase::Param(0),
                start_offset: 0,
                num_words: 2,
                word_exprs: vec![
                    Some("(a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)".to_string()),
                    Some("c".to_string()),
                ],
                original_op_indices: vec![st8, st0, st4],
            }
        );
    }

    #[test]
    fn out_of_order_24_byte_run_off8_off0_off16() {
        let mut bb = BlockBuilder::new(vec![
            ParamTy::I64,
            ParamTy::I64,
            ParamTy::I64,
            ParamTy::I64,
        ]);
        let p8 = bb.add_const64(0, 8);
        let st8 = bb.store(MemWidth::X64, p8, 2);
        let st0 = bb.store(MemWidth::X64, 0, 1);
        let p16 = bb.add_const64(0, 16);
        let st16 = bb.store(MemWidth::X64, p16, 3);

        let blk = bb.finish();
        let names: Vec<String> = ["ptr", "w0", "w1", "w2"]
            .into_iter()
            .map(String::from)
            .collect();
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.coalesced_count(), 1);
        let coalesced = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            coalesced,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 24,
                chunks: vec![
                    CoalescedChunk::Scalar {
                        expr: "w0".to_string(),
                        width_bytes: 8,
                    },
                    CoalescedChunk::Scalar {
                        expr: "w1".to_string(),
                        width_bytes: 8,
                    },
                    CoalescedChunk::Scalar {
                        expr: "w2".to_string(),
                        width_bytes: 8,
                    },
                ],
                original_op_indices: vec![st8, st0, st16],
            }
        );
    }

    #[test]
    fn simd_store_pair_q_and_store_pair64_zero_init_collapses_to_replicate_48() {
        // stp q0, q0, [dst] (32 zero bytes at 0..32) + stp xzr, xzr, [dst, #32] (16 zero bytes at 32..48)
        let mut bb = BlockBuilder::new(vec![ParamTy::I64]);
        let zero128 = bb.pure(PureOp::Const128(0), &[]);
        let st_q = bb.store_pair_q(0, zero128, zero128);
        let zero64 = bb.pure(PureOp::Const64(0), &[]);
        let p32 = bb.add_const64(0, 32);
        let st_x = bb.store_pair64(p32, zero64, zero64);

        let blk = bb.finish();
        let names = vec!["dst".to_string()];
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.coalesced_count(), 1);
        let coalesced = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .expect("expected coalesced 48-byte zero-init");

        assert_eq!(
            coalesced,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 48,
                chunks: vec![CoalescedChunk::ZeroRun { len: 48 }],
                original_op_indices: vec![st_q, st_x],
            }
        );

        let bytes_expr = emit_coalesced_bytes_expr(&[CoalescedChunk::ZeroRun { len: 48 }]);
        assert_eq!(bytes_expr, "List.replicate 48 0#8");

        let rw_expr = emit_coalesced_rw_write("rw", "dst", coalesced);
        assert_eq!(
            rw_expr,
            "VDec.Extract.writeRWRegions rw dst (List.replicate 48 0#8)"
        );

        let mprog = emit_coalesced_mprog_store("dst", coalesced);
        assert_eq!(mprog, vec!["MProg.store dst (List.replicate 48 0#8)"]);
    }

    #[test]
    fn store_overwrite_second_wins_and_zero_init_mid_overwrite() {
        // Case 1: off=0 written twice with two different 64-bit values -> second wins.
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64, ParamTy::I64]);
        let st_first = bb.store(MemWidth::X64, 0, 1);
        let st_second = bb.store(MemWidth::X64, 0, 2);

        let blk = bb.finish();
        let names: Vec<String> = ["dst", "old_v", "new_v"]
            .into_iter()
            .map(String::from)
            .collect();
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.coalesced_count(), 1);
        let coalesced = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            coalesced,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 8,
                chunks: vec![CoalescedChunk::Scalar {
                    expr: "new_v".to_string(),
                    width_bytes: 8,
                }],
                original_op_indices: vec![st_first, st_second],
            }
        );

        // Case 2: 16-byte SIMD zero-init followed by overwriting offset 8..16 with `hdr`.
        let mut bb2 = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64]);
        let z128 = bb2.pure(PureOp::Const128(0), &[]);
        let st_z = bb2.store_q(0, z128);
        let p8 = bb2.add_const64(0, 8);
        let st_hdr = bb2.store(MemWidth::X64, p8, 1);

        let blk2 = bb2.finish();
        let names2 = vec!["dst".to_string(), "hdr".to_string()];
        let plan2 = plan_block_coalesce(&blk2, &names2, &CoalesceConfig::default());
        let c2 = plan2
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            c2,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 16,
                chunks: vec![
                    CoalescedChunk::ZeroRun { len: 8 },
                    CoalescedChunk::Scalar {
                        expr: "hdr".to_string(),
                        width_bytes: 8,
                    },
                ],
                original_op_indices: vec![st_z, st_hdr],
            }
        );
    }

    #[test]
    fn partial_mid_word_overwrite_preserves_remaining_bytes() {
        let mut map = RegionByteMap::new();
        assert!(map.record_store(PendingStore::from_val(
            0,
            StoreBase::Param(0),
            0,
            8,
            &StoreVal::Expr("x".to_string()),
        )));
        assert!(map.record_store(PendingStore::from_val(
            1,
            StoreBase::Param(0),
            4,
            4,
            &StoreVal::Expr("hi".to_string()),
        )));

        let cw = map
            .to_contiguous_write(StoreBase::Param(0))
            .expect("contiguous 8-byte write");
        assert_eq!(
            cw,
            CoalescedWrite::ContiguousBytes {
                base: StoreBase::Param(0),
                start_offset: 0,
                byte_len: 8,
                chunks: vec![
                    CoalescedChunk::ExprSlice {
                        expr: "x".to_string(),
                        src_width_bytes: 8,
                        byte_offset: 0,
                        slice_len: 4,
                    },
                    CoalescedChunk::Scalar {
                        expr: "hi".to_string(),
                        width_bytes: 4,
                    },
                ],
                original_op_indices: vec![0, 1],
            }
        );
        assert_eq!(
            emit_coalesced_rw_write("rw", "dst", &cw),
            "VDec.Extract.writeRWRegions rw dst ((Arm64.leBytes32 (x.truncate 32)) ++ (Arm64.leBytes32 hi))"
        );
    }

    #[test]
    fn aliasing_barriers_split_runs_cleanly() {
        // Intervening Load between store at off=0 and store at off=8 splits runs.
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64, ParamTy::I64]);
        let st0 = bb.store(MemWidth::X64, 0, 1);
        let _ld = bb.load64(0);
        let p8 = bb.add_const64(0, 8);
        let st8 = bb.store(MemWidth::X64, p8, 2);

        let blk = bb.finish();
        let names: Vec<String> = ["dst", "v1", "v2"].into_iter().map(String::from).collect();
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.runs.len(), 2);
        assert_eq!(plan.coalesced_count(), 0);
        assert!(plan.steps.contains(&CoalesceStep::Single(st0)));
        assert!(plan.steps.contains(&CoalesceStep::Single(st8)));

        // Intervening store to a different base (p1) splits p0's run cleanly.
        let mut bb2 = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64, ParamTy::I64]);
        let s_a0 = bb2.store(MemWidth::X64, 0, 2);
        let s_b0 = bb2.store(MemWidth::X64, 1, 2);
        let p0_8 = bb2.add_const64(0, 8);
        let s_a8 = bb2.store(MemWidth::X64, p0_8, 2);

        let blk2 = bb2.finish();
        let names2: Vec<String> = ["p0", "p1", "v"].into_iter().map(String::from).collect();
        let plan2 = plan_block_coalesce(&blk2, &names2, &CoalesceConfig::default());

        assert_eq!(plan2.runs.len(), 3);
        assert_eq!(plan2.coalesced_count(), 0);
        assert!(plan2.steps.contains(&CoalesceStep::Single(s_a0)));
        assert!(plan2.steps.contains(&CoalesceStep::Single(s_b0)));
        assert!(plan2.steps.contains(&CoalesceStep::Single(s_a8)));

        // Intervening Call also splits runs.
        let mut bb3 = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64]);
        let _c0 = bb3.store(MemWidth::X64, 0, 1);
        bb3.call0(0, &[0]);
        let p3_8 = bb3.add_const64(0, 8);
        let _c8 = bb3.store(MemWidth::X64, p3_8, 1);
        let plan3 = plan_block_coalesce(
            &bb3.finish(),
            &["dst".into(), "v".into()],
            &CoalesceConfig::default(),
        );
        assert_eq!(plan3.runs.len(), 2);
        assert_eq!(plan3.coalesced_count(), 0);
    }

    #[test]
    fn gap_preservation_in_contiguous_bytes_vs_word_patches() {
        // Stores at off=0 (w0) and off=16 (w2) with an untouched 8-byte gap at 8..16.
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64, ParamTy::I64]);
        let st0 = bb.store(MemWidth::X64, 0, 1);
        let p16 = bb.add_const64(0, 16);
        let st16 = bb.store(MemWidth::X64, p16, 2);

        let blk = bb.finish();
        let names: Vec<String> = ["dst", "w0", "w2"].into_iter().map(String::from).collect();

        // ContiguousBytes mode keeps the two separated stores uncoalesced.
        let contig_plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());
        assert_eq!(contig_plan.runs.len(), 1);
        assert_eq!(contig_plan.coalesced_count(), 0);
        assert!(contig_plan.steps.contains(&CoalesceStep::Single(st0)));
        assert!(contig_plan.steps.contains(&CoalesceStep::Single(st16)));
        assert!(contig_plan.runs[0].to_contiguous_write().is_none());

        // WordPatches mode records `[Some("w0"), None, Some("w2")]`.
        let wp_cfg = CoalesceConfig {
            mode: CoalesceMode::WordPatches,
            max_word_window: DEFAULT_MAX_WORD_WINDOW,
        };
        let wp_plan = plan_block_coalesce(&blk, &names, &wp_cfg);
        assert_eq!(wp_plan.coalesced_count(), 1);
        let wp = wp_plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .expect("expected WordPatches write");

        assert_eq!(
            wp,
            &CoalescedWrite::WordPatches {
                base: StoreBase::Param(0),
                start_offset: 0,
                num_words: 3,
                word_exprs: vec![Some("w0".to_string()), None, Some("w2".to_string())],
                original_op_indices: vec![st0, st16],
            }
        );

        assert_eq!(
            emit_opt_words_expr(&[Some("w0".to_string()), None, Some("w2".to_string())]),
            "[some w0, none, some w2]"
        );

        let rw_expr = emit_coalesced_rw_write("rw", "dst", wp);
        assert_eq!(
            rw_expr,
            "(VDec.Extract.writeRWRegions rw dst (Arm64.leBytes64 w0)).bind (fun rw => VDec.Extract.writeRWRegions rw (dst + 16#64) (Arm64.leBytes64 w2))"
        );
    }

    #[test]
    fn non_zero_start_offset_and_alloca_base_emission() {
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64]);
        let a0 = bb.pure(PureOp::AllocaAddr(0, 16), &[]);
        let st16 = bb.store(MemWidth::X64, a0, 0);
        let a0_24 = bb.add_const64(a0, 8);
        let st24 = bb.store(MemWidth::X64, a0_24, 1);

        let blk = bb.finish();
        let names = vec!["x0".to_string(), "x1".to_string()];
        let plan = plan_block_coalesce(&blk, &names, &CoalesceConfig::default());

        assert_eq!(plan.coalesced_count(), 1);
        let cw = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            cw,
            &CoalescedWrite::ContiguousBytes {
                base: StoreBase::Alloca(0),
                start_offset: 16,
                byte_len: 16,
                chunks: vec![
                    CoalescedChunk::Scalar {
                        expr: "x0".to_string(),
                        width_bytes: 8,
                    },
                    CoalescedChunk::Scalar {
                        expr: "x1".to_string(),
                        width_bytes: 8,
                    },
                ],
                original_op_indices: vec![st16, st24],
            }
        );
        assert_eq!(
            emit_coalesced_rw_write("rw", "a0", cw),
            "VDec.Extract.writeRWRegions rw (a0 + 16#64) ((Arm64.leBytes64 x0) ++ (Arm64.leBytes64 x1))"
        );
    }

    #[test]
    fn offset_overflow_is_rejected_conservatively() {
        let mut map = RegionByteMap::new();
        let ok = map.record_store(PendingStore::from_val(
            0,
            StoreBase::Param(0),
            u64::MAX - 3,
            8,
            &StoreVal::Const(0),
        ));
        assert!(!ok);
        assert!(map.is_empty());
    }

    #[test]
    fn lone_store_pair_stays_single_uncoalesced() {
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::I64, ParamTy::I64]);
        let st = bb.store_pair64(0, 1, 2);
        let plan = plan_block_coalesce(
            &bb.finish(),
            &["dst".into(), "x".into(), "y".into()],
            &CoalesceConfig::default(),
        );
        assert_eq!(plan.coalesced_count(), 0);
        assert_eq!(plan.steps, vec![CoalesceStep::Single(st)]);
    }

    #[test]
    fn symbolic_store_q_pair_emits_lebytes128_and_word_patches() {
        let mut bb = BlockBuilder::new(vec![ParamTy::I64, ParamTy::V128, ParamTy::V128]);
        let st0 = bb.store_q(0, 1);
        let p16 = bb.add_const64(0, 16);
        let st16 = bb.store_q(p16, 2);

        let plan = plan_block_coalesce(
            &bb.finish(),
            &["dst".into(), "q0".into(), "q1".into()],
            &CoalesceConfig::default(),
        );
        assert_eq!(plan.coalesced_count(), 1);
        let cw = plan
            .steps
            .iter()
            .find_map(|s| match s {
                CoalesceStep::Coalesced(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            emit_coalesced_rw_write("rw", "dst", cw),
            "VDec.Extract.writeRWRegions rw dst ((Arm64.leBytes128 q0) ++ (Arm64.leBytes128 q1))"
        );

        let wp = plan.runs[0]
            .to_word_patches(DEFAULT_MAX_WORD_WINDOW)
            .expect("aligned 32-byte word patches");
        assert_eq!(
            wp,
            CoalescedWrite::WordPatches {
                base: StoreBase::Param(0),
                start_offset: 0,
                num_words: 4,
                word_exprs: vec![
                    Some("(q0.truncate 64)".to_string()),
                    Some("(q0.extractLsb' 64 64)".to_string()),
                    Some("(q1.truncate 64)".to_string()),
                    Some("(q1.extractLsb' 64 64)".to_string()),
                ],
                original_op_indices: vec![st0, st16],
            }
        );
    }

    #[test]
    fn partial_word_rejects_word_patches() {
        let mut map = RegionByteMap::new();
        assert!(map.record_store(PendingStore::from_val(
            0,
            StoreBase::Param(0),
            0,
            4,
            &StoreVal::Expr("a".to_string()),
        )));
        assert!(map.record_store(PendingStore::from_val(
            1,
            StoreBase::Param(0),
            8,
            8,
            &StoreVal::Expr("b".to_string()),
        )));
        // Word 0 has only 4 of 8 bytes -> cannot form a sound 64-bit word patch.
        assert!(map
            .to_word_patches(StoreBase::Param(0), DEFAULT_MAX_WORD_WINDOW)
            .is_none());
    }
}
