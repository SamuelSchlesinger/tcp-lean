// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Basic-block partitioning (`MachCFG`) and backward register/flags liveness (`LeafHints`).

use crate::decode::{AddrMode, Instr, Reg, decode_leaf_word};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub struct MachBlock {
    pub start_off: usize,
    pub insts: Vec<Instr>,
    pub term: Instr,
}

#[derive(Debug, Clone)]
pub struct MachCfg {
    pub blocks: Vec<MachBlock>,
    pub entry: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrTy {
    I32,
    I64,
    V128,
}

#[derive(Debug, Clone)]
pub struct BlockInHint {
    pub regs: Vec<(Reg, IrTy)>,
    pub has_flags: bool,
}

#[derive(Debug, Clone)]
pub struct LeafHints {
    pub block_ins: Vec<BlockInHint>,
    pub ret_regs: Vec<(Reg, IrTy)>,
}

fn branch_target(pc_off: usize, imm: u64) -> usize {
    (pc_off as u64).wrapping_add(imm) as usize
}

/// Partition raw AArch64 atom bytes into a `MachCfg` of basic blocks.
pub fn build_mach_cfg(bytes: &[u8]) -> Result<MachCfg> {
    if bytes.is_empty() || bytes.len() % 4 != 0 {
        bail!("atom byte length {} is not a positive multiple of 4", bytes.len());
    }
    let n = bytes.len() / 4;
    let mut decoded = Vec::with_capacity(n);
    for i in 0..n {
        let off = i * 4;
        let w = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        decoded.push((off, decode_leaf_word(w, off)?));
    }

    let mut leaders: BTreeSet<usize> = BTreeSet::new();
    leaders.insert(0);
    for &(off, inst) in &decoded {
        match inst {
            Instr::B(imm) => {
                let tgt = branch_target(off, imm);
                if tgt >= bytes.len() || tgt % 4 != 0 {
                    bail!("branch at +{:#x} targets out-of-atom offset {:#x}", off, tgt);
                }
                leaders.insert(tgt);
                if off + 4 < bytes.len() {
                    leaders.insert(off + 4);
                }
            }
            Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                let tgt = branch_target(off, imm);
                if tgt >= bytes.len() || tgt % 4 != 0 {
                    bail!("cond branch at +{:#x} targets out-of-atom offset {:#x}", off, tgt);
                }
                leaders.insert(tgt);
                if off + 4 >= bytes.len() {
                    bail!("cond branch at +{:#x} falls off end of atom", off);
                }
                leaders.insert(off + 4);
            }
            Instr::Ret(_) => {
                if off + 4 < bytes.len() {
                    leaders.insert(off + 4);
                }
            }
            _ => {}
        }
    }

    let leader_vec: Vec<usize> = leaders.into_iter().collect();
    let mut blocks = Vec::with_capacity(leader_vec.len());
    for (bi, &start_off) in leader_vec.iter().enumerate() {
        let end_off = leader_vec.get(bi + 1).copied().unwrap_or(bytes.len());
        let start_idx = start_off / 4;
        let end_idx = end_off / 4;
        if end_idx <= start_idx {
            bail!("empty basic block at +{:#x}", start_off);
        }
        let mut insts = Vec::new();
        for &(off, inst) in &decoded[start_idx..end_idx - 1] {
            if inst.is_terminator() {
                bail!("terminator in middle of block at +{:#x}", off);
            }
            insts.push(inst);
        }
        let (term_off, term) = decoded[end_idx - 1];
        if !term.is_terminator() {
            bail!(
                "block {} (+{:#x}..+{:#x}) falls through without explicit branch at +{:#x}",
                bi,
                start_off,
                end_off,
                term_off
            );
        }
        blocks.push(MachBlock {
            start_off,
            insts,
            term,
        });
    }

    Ok(MachCfg { blocks, entry: 0 })
}

fn add_gpr(set: &mut BTreeSet<u8>, r: Reg) {
    if let Reg::Gpr(idx) = r {
        if idx < 31 {
            set.insert(idx);
        }
    }
}

fn inst_use_def(inst: Instr) -> (BTreeSet<u8>, BTreeSet<u8>, bool, bool) {
    let mut uses = BTreeSet::new();
    let mut defs = BTreeSet::new();
    let mut use_flags = false;
    let mut def_flags = false;

    match inst {
        Instr::Nop => {}
        Instr::Adr { rd, .. } => {
            add_gpr(&mut defs, rd);
        }
        Instr::MoveWide { rd, .. } => {
            add_gpr(&mut defs, rd);
        }
        Instr::AddSubImm { op, rd, rn, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut defs, rd);
            def_flags = op.sets_flags();
        }
        Instr::AddSubShift { op, rd, rn, rm, .. } | Instr::AddSubExt { op, rd, rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            add_gpr(&mut defs, rd);
            def_flags = op.sets_flags();
        }
        Instr::AddSubCarry { op, rd, rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            use_flags = true;
            add_gpr(&mut defs, rd);
            def_flags = op.sets_flags();
        }
        Instr::LogicalImm { op, rd, rn, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut defs, rd);
            def_flags = matches!(op, crate::decode::LogicalOp::ANDS);
        }
        Instr::LogicalShift { op, rd, rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            add_gpr(&mut defs, rd);
            def_flags = matches!(
                op,
                crate::decode::LogicalOp::ANDS | crate::decode::LogicalOp::BICS
            );
        }
        Instr::CondSelect { rd, rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            use_flags = true;
            add_gpr(&mut defs, rd);
        }
        Instr::CondCompareReg { rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            use_flags = true;
            def_flags = true;
        }
        Instr::CondCompareImm { rn, .. } => {
            add_gpr(&mut uses, rn);
            use_flags = true;
            def_flags = true;
        }
        Instr::Ldr { rt, addr, .. } => {
            match addr {
                AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                    add_gpr(&mut uses, rn);
                }
                AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                    add_gpr(&mut uses, rn);
                    add_gpr(&mut defs, rn);
                }
                AddrMode::RegOffset(rn, rm, _, _) => {
                    add_gpr(&mut uses, rn);
                    add_gpr(&mut uses, rm);
                }
            }
            add_gpr(&mut defs, rt);
        }
        Instr::Str { rt, addr, .. } => {
            add_gpr(&mut uses, rt);
            match addr {
                AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                    add_gpr(&mut uses, rn);
                }
                AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                    add_gpr(&mut uses, rn);
                    add_gpr(&mut defs, rn);
                }
                AddrMode::RegOffset(rn, rm, _, _) => {
                    add_gpr(&mut uses, rn);
                    add_gpr(&mut uses, rm);
                }
            }
        }
        Instr::DataProc1 { rd, rn, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut defs, rd);
        }
        Instr::Bitfield { op, rd, rn, .. } => {
            if matches!(op, crate::decode::BitfieldOp::BFM) {
                add_gpr(&mut uses, rd);
            }
            add_gpr(&mut uses, rn);
            add_gpr(&mut defs, rd);
        }
        Instr::DataProc2 { rd, rn, rm, .. } | Instr::Extr { rd, rn, rm, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            add_gpr(&mut defs, rd);
        }
        Instr::DataProc3 { rd, rn, rm, ra, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rm);
            add_gpr(&mut uses, ra);
            add_gpr(&mut defs, rd);
        }
        Instr::Ret(_)
        | Instr::B(_)
        | Instr::Bl(_)
        | Instr::Hint { .. }
        | Instr::Barrier { .. }
        | Instr::Stp { .. }
        | Instr::Ldp { .. }
        | Instr::LdrSimd { .. }
        | Instr::StrSimd { .. }
        | Instr::LdpSimd { .. }
        | Instr::StpSimd { .. }
        | Instr::St1SinglePost { .. }
        | Instr::SimdLdSt1Single { .. }
        | Instr::SimdLdStSingle { .. }
        | Instr::SimdLdSt1Multi { .. }
        | Instr::SimdLdStMulti { .. }
        | Instr::SimdLd1r { .. }
        | Instr::SimdLd4r { .. }
        | Instr::Prfm { .. }
        | Instr::PrfmLit { .. }
        | Instr::FmovGprVec { .. }
        | Instr::SimdImmShift { .. }
        | Instr::SimdInsDup { .. }
        | Instr::SimdThreeSame { .. }
        | Instr::SimdTwoRegMisc { .. }
        | Instr::SimdAcrossLanes { .. }
        | Instr::SimdPermute { .. }
        | Instr::SimdExt { .. }
        | Instr::SimdTbl { .. }
        | Instr::SimdAddpScalar { .. }
        | Instr::SimdDupScalar { .. }
        | Instr::SimdShlScalar { .. }
        | Instr::SimdPmull { .. }
        | Instr::SimdThreeDiff { .. } => {}
        Instr::LdarStlr { is_load, rn, rt, .. } => {
            add_gpr(&mut uses, rn);
            if is_load {
                add_gpr(&mut defs, rt);
            } else {
                add_gpr(&mut uses, rt);
            }
        }
        Instr::Ldapr { rn, rt, .. } | Instr::Ldxr { rn, rt, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut defs, rt);
        }
        Instr::Stxr { rs, rn, rt, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rt);
            add_gpr(&mut defs, rs);
        }
        Instr::AtomicRmw { rs, rn, rt, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rs);
            add_gpr(&mut defs, rt);
        }
        Instr::Cas { rs, rn, rt, .. } => {
            add_gpr(&mut uses, rn);
            add_gpr(&mut uses, rs);
            add_gpr(&mut uses, rt);
            add_gpr(&mut defs, rs);
        }
        Instr::BCond(_, _) => {
            use_flags = true;
        }
        Instr::Cbz { rt, .. } | Instr::Tbz { rt, .. } => {
            add_gpr(&mut uses, rt);
        }
        Instr::Br(rn) | Instr::Blr(rn) => {
            add_gpr(&mut uses, rn);
        }
    }
    (uses, defs, use_flags, def_flags)
}

/// Compute backward register/flags liveness to produce minimal `LeafHints` (all `.i64` block-ins).
pub fn compute_leaf_hints(
    cfg: &MachCfg,
    extra_entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<LeafHints> {
    let n = cfg.blocks.len();
    let mut off_to_bid: BTreeMap<usize, usize> = BTreeMap::new();
    for (bid, b) in cfg.blocks.iter().enumerate() {
        off_to_bid.insert(b.start_off, bid);
    }

    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut is_ret = vec![false; n];
    for (bid, b) in cfg.blocks.iter().enumerate() {
        let term_off = b.start_off + 4 * b.insts.len();
        match b.term {
            Instr::Ret(_) => is_ret[bid] = true,
            Instr::B(imm) => {
                let tgt = branch_target(term_off, imm);
                let tbid = *off_to_bid
                    .get(&tgt)
                    .ok_or_else(|| anyhow::anyhow!("missing block for target +{:#x}", tgt))?;
                succs[bid].push(tbid);
            }
            Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                let tgt = branch_target(term_off, imm);
                let fall = term_off + 4;
                let tbid = *off_to_bid
                    .get(&tgt)
                    .ok_or_else(|| anyhow::anyhow!("missing block for target +{:#x}", tgt))?;
                let fbid = *off_to_bid
                    .get(&fall)
                    .ok_or_else(|| anyhow::anyhow!("missing block for fallthrough +{:#x}", fall))?;
                succs[bid].push(tbid);
                succs[bid].push(fbid);
            }
            _ => bail!("non-terminator in block {}", bid),
        }
    }

    // Per-block summary: (use_before_def, def, use_flags_before_def, def_flags)
    let mut blk_use: Vec<BTreeSet<u8>> = vec![BTreeSet::new(); n];
    let mut blk_def: Vec<BTreeSet<u8>> = vec![BTreeSet::new(); n];
    let mut blk_use_fl = vec![false; n];
    let mut blk_def_fl = vec![false; n];

    for (bid, b) in cfg.blocks.iter().enumerate() {
        let mut all_insts = b.insts.clone();
        all_insts.push(b.term);
        for inst in all_insts {
            let (u, d, uf, df) = inst_use_def(inst);
            for r in u {
                if !blk_def[bid].contains(&r) {
                    blk_use[bid].insert(r);
                }
            }
            if uf && !blk_def_fl[bid] {
                blk_use_fl[bid] = true;
            }
            for r in d {
                blk_def[bid].insert(r);
            }
            if df {
                blk_def_fl[bid] = true;
            }
        }
    }

    let mut live_in: Vec<BTreeSet<u8>> = vec![BTreeSet::new(); n];
    let mut live_in_fl = vec![false; n];

    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            let mut out: BTreeSet<u8> = BTreeSet::new();
            let mut out_fl = false;
            if is_ret[bid] {
                for &r in ret_regs {
                    out.insert(r);
                }
            }
            for &s in &succs[bid] {
                out.extend(&live_in[s]);
                out_fl |= live_in_fl[s];
            }
            let mut new_in = blk_use[bid].clone();
            for r in out {
                if !blk_def[bid].contains(&r) {
                    new_in.insert(r);
                }
            }
            let new_in_fl = blk_use_fl[bid] || (out_fl && !blk_def_fl[bid]);
            if new_in != live_in[bid] || new_in_fl != live_in_fl[bid] {
                live_in[bid] = new_in;
                live_in_fl[bid] = new_in_fl;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if live_in_fl[cfg.entry] {
        bail!("entry block requires live-in CPU flags (unsupported for ABI entry)");
    }

    let mut block_ins = Vec::with_capacity(n);
    for bid in 0..n {
        let regs: Vec<(Reg, IrTy)> = if bid == cfg.entry && !extra_entry_args.is_empty() {
            // Preserve user-specified entry argument order, plus any additional live-in regs.
            let mut ordered: Vec<u8> = Vec::new();
            for &r in extra_entry_args {
                if !ordered.contains(&r) {
                    ordered.push(r);
                }
            }
            for &r in &live_in[bid] {
                if !ordered.contains(&r) {
                    ordered.push(r);
                }
            }
            ordered.into_iter().map(|r| (Reg::Gpr(r), IrTy::I64)).collect()
        } else {
            live_in[bid]
                .iter()
                .map(|&r| (Reg::Gpr(r), IrTy::I64))
                .collect()
        };
        block_ins.push(BlockInHint {
            regs,
            has_flags: live_in_fl[bid],
        });
    }

    Ok(LeafHints {
        block_ins,
        ret_regs: ret_regs.iter().map(|&r| (Reg::Gpr(r), IrTy::I64)).collect(),
    })
}
