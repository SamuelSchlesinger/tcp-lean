// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Full-function CFG builder, automatic `FrameLayout` inference, forward symbolic + backward
//! liveness hint synthesis, and bit-exact Rust mirror of `ProofLib/VDec/Lift/FnLift.lean` (`liftFn`).

mod abs_state;
mod alu;
mod frame;
mod jump_table;
mod lift;
mod liveness;
mod mach_cfg;
mod mem;
pub(crate) mod simd;
mod state;

pub use frame::{infer_frame_layout, infer_frame_layout_with_dwarf};
pub use lift::lift_fn;
pub(crate) use liveness::simd_vreg_effects;
pub use liveness::{
    compute_fn_hints, compute_fn_hints_with_masks, compute_fn_hints_with_masks_and_vregs,
    compute_fn_hints_with_vregs,
};
pub(crate) use mach_cfg::build_succs;
pub use mach_cfg::{
    build_fn_mach_cfg, build_fn_mach_cfg_ex, build_fn_mach_cfg_with_max_block,
    build_fn_mach_cfg_with_options, build_fn_mach_cfg_with_overrides,
    build_fn_mach_cfg_with_rodata, build_fn_mach_cfg_with_self,
};

use crate::atoms::{RelocKind, TargetRef};
use crate::cfg::IrTy;
use crate::decode::{Instr, Reg};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IndirectSigs {
    pub blr_by_off: BTreeMap<usize, (usize, usize)>,
    pub blr_sret_by_off: BTreeMap<usize, bool>,
    pub blr_v_by_off: BTreeMap<usize, (usize, usize)>,
    pub blr_default: Option<(usize, usize)>,
    pub blr_default_sret: Option<bool>,
    pub blr_v_default: Option<(usize, usize)>,
    pub tail_br_by_off: BTreeMap<usize, usize>,
    pub tail_br_v_by_off: BTreeMap<usize, usize>,
    pub tail_br_default: Option<usize>,
    pub tail_br_v_default: Option<usize>,
}

impl IndirectSigs {
    pub fn lookup_blr(&self, off: usize) -> Option<(usize, usize)> {
        self.blr_by_off.get(&off).copied().or(self.blr_default)
    }

    pub fn lookup_blr_sret(&self, off: usize) -> Option<bool> {
        if let Some(&sret) = self.blr_sret_by_off.get(&off) {
            Some(sret)
        } else if self.blr_by_off.contains_key(&off) {
            None
        } else {
            self.blr_default_sret
        }
    }

    pub fn lookup_blr_v(&self, off: usize) -> (usize, usize) {
        if let Some(&v) = self.blr_v_by_off.get(&off) {
            v
        } else if self.blr_by_off.contains_key(&off) {
            (0, 0)
        } else {
            self.blr_v_default.unwrap_or((0, 0))
        }
    }

    pub fn lookup_tail_br(&self, off: usize) -> Option<usize> {
        self.tail_br_by_off
            .get(&off)
            .copied()
            .or(self.tail_br_default)
    }

    pub fn lookup_tail_br_v(&self, off: usize) -> usize {
        if let Some(&v) = self.tail_br_v_by_off.get(&off) {
            v
        } else if self.tail_br_by_off.contains_key(&off) {
            0
        } else {
            self.tail_br_v_default.unwrap_or(0)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSig {
    pub sym_id: usize,
    pub target: TargetRef,
    pub arg_count: usize,
    pub ret_count: usize,
    pub varg_count: usize,
    pub vret_count: usize,
    pub uses_sret: bool,
    /// Explicit CLI/TOML override for `uses_sret`:
    /// `Some(true)` (`:sret`), `Some(false)` (`:nosret`), or `None` (preserve inferred `uses_sret`).
    pub sret_override: Option<bool>,
}

/// Fold a non-negative `.call26`/`.jump26` relocation addend into an `.atom` target's section
/// offset (`effectiveCallTarget` mirror). Returns `None` for negative addends or non-zero addends
/// on `.sym` targets.
pub fn effective_call_target(target: &TargetRef, addend: i64) -> Option<TargetRef> {
    if addend == 0 {
        return Some(target.clone());
    }
    if addend < 0 {
        return None;
    }
    match target {
        TargetRef::Atom { id_expr, sec_off } => Some(TargetRef::Atom {
            id_expr: id_expr.clone(),
            sec_off: sec_off.checked_add(addend as u64)?,
        }),
        TargetRef::Sym { .. } => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocExpect {
    None,
    Call26 {
        sym_id: usize,
        target: TargetRef,
        arg_count: usize,
        ret_count: usize,
        preserve_d_mask: u8,
        addend: i64,
        varg_count: usize,
        vret_count: usize,
    },
    Call26Sret {
        sym_id: usize,
        target: TargetRef,
        arg_count: usize,
        ret_count: usize,
        preserve_d_mask: u8,
        addend: i64,
        varg_count: usize,
        vret_count: usize,
    },
    Jump26 {
        sym_id: usize,
        target: TargetRef,
        arg_count: usize,
        addend: i64,
        varg_count: usize,
    },
    Jump26Sret {
        sym_id: usize,
        target: TargetRef,
        arg_count: usize,
        addend: i64,
        varg_count: usize,
    },
    AdrpAdd {
        sym_id: usize,
        target: TargetRef,
        addend: i64,
        rd: u8,
    },
    AdrpPage {
        sym_id: usize,
        target: TargetRef,
        addend: i64,
        rd: Reg,
    },
    AddLo12 {
        sym_id: usize,
        target: TargetRef,
        addend: i64,
        rd: Reg,
        rn: Reg,
    },
    LdstLo12 {
        sym_id: usize,
        target: TargetRef,
        addend: i64,
        kind: RelocKind,
    },
    GotPair {
        sym_id: usize,
        target: TargetRef,
        rd: u8,
    },
    AdrGotPage {
        sym_id: usize,
        target: TargetRef,
        rd: Reg,
    },
    Ld64GotLo12 {
        sym_id: usize,
        target: TargetRef,
        rt: Reg,
        rn: Reg,
    },
    Blr {
        arg_count: usize,
        ret_count: usize,
        preserve_d_mask: u8,
        is_sret: bool,
        varg_count: usize,
        vret_count: usize,
    },
    TailBr {
        arg_count: usize,
        varg_count: usize,
    },
    AdrAnchor {
        anchor_off: usize,
    },
    JumpTable {
        cases: Vec<(u64, usize)>,
    },
    SelfCall {
        sym_id: usize,
        arg_count: usize,
        ret_count: usize,
        is_sret: bool,
        preserve_d_mask: u8,
        varg_count: usize,
        vret_count: usize,
    },
    SelfTailCall {
        sym_id: usize,
        arg_count: usize,
        is_sret: bool,
        varg_count: usize,
    },
    StackProbeLoop {
        lim_reg: u8,
        step_pages: u16,
        str_before_cmp: bool,
    },
}

impl RelocExpect {
    pub fn byte_len(&self) -> usize {
        match self {
            RelocExpect::AdrpAdd { .. } | RelocExpect::GotPair { .. } => 8,
            RelocExpect::StackProbeLoop { .. } => 16,
            _ => 4,
        }
    }

    pub fn is_got(&self) -> bool {
        matches!(
            self,
            RelocExpect::GotPair { .. }
                | RelocExpect::AdrGotPage { .. }
                | RelocExpect::Ld64GotLo12 { .. }
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnMachInst {
    pub inst: Instr,
    pub reloc: RelocExpect,
}

impl FnMachInst {
    pub fn byte_len(&self) -> usize {
        self.reloc.byte_len()
    }
}

#[derive(Debug, Clone)]
pub struct FnMachBlock {
    pub start_off: usize,
    pub insts: Vec<FnMachInst>,
    pub term: Option<FnMachInst>,
    pub is_unreachable: bool,
}

/// Heuristic symbol-name matcher for noreturn trap/panic/abort helpers.
/// Soundness never depends on this heuristic: a block lifted as `Term.unreachable`
/// requires the caller proof to show the block is dynamically unreachable (`wpTerm .unreachable = False`).
pub fn is_noreturn_symbol(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const SUBSTRS: &[&str] = &[
        "panic", "slice_index_fail", "slice_error_fail", "len_mismatch_fail",
        "unwrap_failed", "expect_failed", "assert_failed", "raw_vec12handle_error",
        "handle_alloc_error", "capacity_overflow", "alloc_err", "handle_oom",
        "abort_oom", "abort_with_zero_code", "abort", "__assert_fail",
        "__stack_chk_fail", "stack_chk_fail", "unreachable",
        "longjmp", "__cxa_throw", "_unwind_resume", "throw_length_error",
        "throw_bad_array_new_length", "throw_out_of_range", "throw_bad_variant_access",
        "throw_bad_function_call", "__libc_start_main", "7process4exit",
        "__throw_", "__cxa_rethrow", "__cxa_pure_virtual", "__cxa_bad_cast",
        "__cxa_bad_typeid", "9terminatev", "rust_begin_unwind", "core9panicking",
        "panicking::", "rt::begin_panic", "begin_panic", "core::result::unwrap",
        "llvm.trap", "abort_internal", "alloc_error_handler", "rust_oom",
        "outlined_function", "something_went_wrong",
    ];
    SUBSTRS.iter().any(|p| lower.contains(p))
        || matches!(lower.as_str(), "exit" | "_exit" | "__exit" | "quick_exit")
}

pub fn is_noreturn_target(target: &TargetRef) -> bool {
    let name = match target {
        TargetRef::Sym { name, .. } => name.as_str(),
        TargetRef::Atom { id_expr, .. } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            short.strip_suffix("AtomId").unwrap_or(short)
        }
    };
    is_noreturn_symbol(name)
}

impl FnMachBlock {
    pub fn insts_byte_len(&self) -> usize {
        self.insts.iter().map(|mi| mi.byte_len()).sum()
    }

    pub fn term_off(&self) -> usize {
        self.start_off + self.insts_byte_len()
    }

    pub fn total_byte_len(&self) -> usize {
        self.insts_byte_len() + self.term.as_ref().map_or(0, |t| t.byte_len())
    }
}

#[derive(Debug, Clone)]
pub struct FnMachCfg {
    pub entry: usize,
    pub entry_off: usize,
    pub sym_sigs: Vec<CallSig>,
    pub sret_syms: Vec<usize>,
    pub blocks: Vec<FnMachBlock>,
}

impl FnMachCfg {
    pub fn has_got_relocs(&self) -> bool {
        self.blocks.iter().any(|b| {
            b.insts.iter().any(|mi| mi.reloc.is_got())
                || b.term.as_ref().is_some_and(|t| t.reloc.is_got())
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CalleeReg {
    X19,
    X20,
    X21,
    X22,
    X23,
    X24,
    X25,
    X26,
    X27,
    X28,
    X29,
    X30,
}

impl CalleeReg {
    pub const ALL: [CalleeReg; 12] = [
        CalleeReg::X19,
        CalleeReg::X20,
        CalleeReg::X21,
        CalleeReg::X22,
        CalleeReg::X23,
        CalleeReg::X24,
        CalleeReg::X25,
        CalleeReg::X26,
        CalleeReg::X27,
        CalleeReg::X28,
        CalleeReg::X29,
        CalleeReg::X30,
    ];

    pub fn to_idx(self) -> u8 {
        match self {
            CalleeReg::X19 => 19,
            CalleeReg::X20 => 20,
            CalleeReg::X21 => 21,
            CalleeReg::X22 => 22,
            CalleeReg::X23 => 23,
            CalleeReg::X24 => 24,
            CalleeReg::X25 => 25,
            CalleeReg::X26 => 26,
            CalleeReg::X27 => 27,
            CalleeReg::X28 => 28,
            CalleeReg::X29 => 29,
            CalleeReg::X30 => 30,
        }
    }

    pub fn lean_name(self) -> &'static str {
        match self {
            CalleeReg::X19 => ".x19",
            CalleeReg::X20 => ".x20",
            CalleeReg::X21 => ".x21",
            CalleeReg::X22 => ".x22",
            CalleeReg::X23 => ".x23",
            CalleeReg::X24 => ".x24",
            CalleeReg::X25 => ".x25",
            CalleeReg::X26 => ".x26",
            CalleeReg::X27 => ".x27",
            CalleeReg::X28 => ".x28",
            CalleeReg::X29 => ".x29",
            CalleeReg::X30 => ".x30",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymVal {
    Ssa(usize, IrTy),
    EntrySp(i64),
    SavedCallee(CalleeReg),
    SavedD(u8),
    SymPage {
        sym_id: usize,
        target: TargetRef,
        addend: i64,
    },
    GotPage {
        sym_id: usize,
        target: TargetRef,
    },
    CodeAnchor {
        anchor_off: usize,
    },
    CodeTarget {
        anchor_off: usize,
        off_id: usize,
        shift: usize,
    },
}

impl SymVal {
    pub fn is_symbolic(&self) -> bool {
        matches!(
            self,
            SymVal::EntrySp(_)
                | SymVal::SavedCallee(_)
                | SymVal::SavedD(_)
                | SymVal::SymPage { .. }
                | SymVal::GotPage { .. }
                | SymVal::CodeAnchor { .. }
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Loc {
    Gpr(u8),
    Vreg(u8),
    Slot(usize),
    /// Read-only 8-byte incoming caller stack argument slot at `[entry_sp + 8 * idx, entry_sp + 8 * idx + 8)`.
    StackArg(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameRegion {
    Alloca { id: usize, off: usize, sz: usize },
    Slot { id: usize, off: usize, width: usize },
    Pad { off: usize, sz: usize },
}

#[derive(Debug, Clone)]
pub struct FrameLayout {
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub regions: Vec<FrameRegion>,
    /// Byte size (multiple of 8) of read-only incoming caller stack arg region `[entry_sp + 0 .. stack_args_bytes)`.
    pub stack_args_bytes: usize,
}

impl FrameLayout {
    pub fn num_stack_args(&self) -> usize {
        self.stack_args_bytes / 8
    }

    pub fn alloca_sizes(&self) -> Vec<usize> {
        self.regions
            .iter()
            .filter_map(|r| match *r {
                FrameRegion::Alloca { sz, .. } => Some(sz),
                _ => None,
            })
            .collect()
    }

    pub fn num_slots(&self) -> usize {
        self.regions
            .iter()
            .filter(|r| matches!(r, FrameRegion::Slot { .. }))
            .count()
    }

    pub fn find_slot_exact(&self, off: usize, width: usize) -> Option<usize> {
        for r in &self.regions {
            if let FrameRegion::Slot {
                id,
                off: s_off,
                width: s_w,
            } = *r
            {
                if s_off == off && s_w == width {
                    return Some(id);
                }
            }
        }
        None
    }

    pub fn is_in_pad(&self, off: usize, width: usize) -> bool {
        let Some(end) = off.checked_add(width) else {
            return false;
        };
        for r in &self.regions {
            if let FrameRegion::Pad {
                off: p_off,
                sz: p_sz,
            } = *r
            {
                if p_off <= off && end <= p_off + p_sz {
                    return true;
                }
            }
        }
        false
    }

    pub fn find_alloca_ptr(&self, off: usize) -> Option<(usize, i64)> {
        for r in &self.regions {
            if let FrameRegion::Alloca { id, off: a_off, sz } = *r {
                if a_off <= off && off < a_off + sz {
                    return Some((id, (off - a_off) as i64));
                }
            }
        }
        for r in &self.regions {
            if let FrameRegion::Alloca { id, off: a_off, sz } = *r {
                if a_off <= off && off <= a_off + sz {
                    return Some((id, (off - a_off) as i64));
                }
            }
        }
        None
    }

    pub fn same_alloca_entry_sp(&self, base_off: i64, target_off: i64) -> bool {
        let rel_base = self.frame_size as i64 + base_off;
        let rel_target = self.frame_size as i64 + target_off;
        if rel_base >= 0 && rel_target >= 0 {
            match (
                self.find_alloca_ptr(rel_base as usize),
                self.find_alloca_ptr(rel_target as usize),
            ) {
                (Some((id_base, _)), Some((id_target, _))) => id_base == id_target,
                _ => false,
            }
        } else {
            false
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnBlockInHint {
    pub sp_off: i64,
    pub sym_locs: Vec<(Loc, SymVal)>,
    pub ssa_locs: Vec<(Loc, IrTy)>,
    pub has_flags: bool,
    pub d_saved: u8,
}

#[derive(Debug, Clone)]
pub struct FnHints {
    pub layout: FrameLayout,
    pub block_ins: Vec<FnBlockInHint>,
    pub ret_regs: Vec<(Reg, IrTy)>,
    pub ret_vregs: Vec<u8>,
}
