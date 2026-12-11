// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Readable shallow Lean 4 monadic `MProg` emitter (`--emit-monadic`) for `LowIR` functions
//! with escaped stack `allocas`, direct/indirect calls, tail calls, and/or arbitrary CFG loops,
//! paired with O(N) kernel-checked translation-validation theorems against
//! `VDec.Extract.evalMonadicFuel`.

use crate::dwarf_hints::DwarfHints;
use crate::emit::{fmt_atomic_op, fmt_int, fmt_mem_width};
use crate::lift::{BasicBlock, IrFn, Op, ParamTy, PureOp, Term};
use crate::pure_emit::{
    coerce_as64, coerce_as128, coerce_to, compute_sccs_rev_topo, cond_var_db, emit_cond,
    emit_decode_load, emit_encode_store, emit_pure_op, emit_switch_tv_tactics, fmt_fuel_add,
    fmt_val_ctor, fmt_val_list, lean_ty, lookup_env, switch_unique_targets,
};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Output of `--emit-monadic`: the `VDec.Extract` bridge module to import, the generated Lean
/// definitions and translation-validation theorems, and optional per-block shard definitions.
pub struct MonadicEmitOutput {
    pub import_module: &'static str,
    pub code: String,
    /// Per-block CPS step definitions and TV proofs distributed across `Shard0..Shard{K-1}`
    /// when `emit_monadic_section_with_sharding(..., true)` is used.
    pub shard_blks: BTreeMap<usize, String>,
    #[cfg(test)]
    pub plan: MonadicPlan,
}

/// Validated structural summary of an `IrFn` accepted by `--emit-monadic`.
#[derive(Debug, Clone)]
pub struct MonadicPlan {
    /// Reverse topological block order (sinks first, callers last) when acyclic, or `0..n` when cyclic.
    pub rev_topo: Vec<usize>,
    /// True if the CFG contains a cycle.
    pub is_cyclic: bool,
    /// True if any block executes `PureOp::SymAddr`.
    #[cfg(test)]
    pub uses_sym: bool,
    /// True if `!ir.allocas.is_empty()` or any block executes `PureOp::AllocaAddr`.
    #[cfg(test)]
    pub uses_alloca: bool,
    /// True if any block executes `Op::Call` or `Op::CallIndirect`.
    pub has_call: bool,
    /// True if any block terminates with `Term::TailCall` or `Term::TailCallIndirect`.
    pub has_tail_call: bool,
    /// True if any block executes `Op::Undef64`.
    pub has_undef64: bool,
    /// True if block definitions must be fuel-indexed (`is_cyclic || has_call_before_branch`).
    pub needs_fuel: bool,
    /// True if `<fn>Monadic*` takes `(symAddr : SymId → BitVec 64)`.
    pub pass_sym: bool,
    /// True if `<fn>Monadic*` takes `(allocaBase : AllocaId → BitVec 64)`.
    pub pass_alloca: bool,
}

impl MonadicPlan {
    /// True if the function has no calls and no tail calls.
    pub fn is_call_free(&self) -> bool {
        !self.has_call && !self.has_tail_call
    }

    /// True if the function is eligible for pure `evalMProgPure` (no calls, tail calls, or `Undef64`).
    pub fn is_pure_mprog_eligible(&self) -> bool {
        self.is_call_free() && !self.has_undef64
    }
}

/// Validate an `IrFn` for monadic extraction (`--emit-monadic`).
///
/// Unlike `validate_pure_ir`, allows escaped stack `allocas` (`PureOp::AllocaAddr`), direct and
/// indirect calls (`Op::Call`, `Op::CallIndirect`), direct and indirect tail calls
/// (`Term::TailCall`, `Term::TailCallIndirect`), nondeterministic `Op::Undef64`, full AAPCS64
/// `argCount ≤ 8` signatures, and unreachable traps (`Term::Unreachable`).
/// Rejects malformed return shapes and out-of-bounds De Bruijn indices / types.
pub fn validate_monadic_ir(ir: &IrFn) -> Result<MonadicPlan> {
    if ir.ret_tys.len() > 2 || ir.ret_tys.iter().any(|&t| t != ParamTy::I64) {
        bail!(
            "--emit-monadic requires void, single i64, or pair (i64, i64) return value (got {:?})",
            ir.ret_tys
        );
    }
    let n = ir.blocks.len();
    if n == 0 || ir.entry >= n {
        bail!(
            "--emit-monadic: invalid entry block {} for {} blocks",
            ir.entry,
            n
        );
    }
    if ir.blocks[ir.entry].params != ir.params {
        bail!(
            "--emit-monadic: entry block params {:?} mismatch function params {:?}",
            ir.blocks[ir.entry].params,
            ir.params
        );
    }

    let mut uses_sym = false;
    let mut uses_alloca = !ir.allocas.is_empty();
    let mut has_call = false;
    let mut has_tail_call = false;
    let mut has_undef64 = false;
    let mut has_call_before_branch = false;
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (bi, blk) in ir.blocks.iter().enumerate() {
        let mut env_tys: Vec<ParamTy> = blk.params.clone();
        let mut blk_has_call = false;

        let check_db = |env_tys: &[ParamTy], db: usize, bi: usize| -> Result<ParamTy> {
            let idx = env_tys.len().checked_sub(1 + db).ok_or_else(|| {
                anyhow::anyhow!(
                    "--emit-monadic: block {} De Bruijn index {} out of bounds (env len {})",
                    bi,
                    db,
                    env_tys.len()
                )
            })?;
            Ok(env_tys[idx])
        };

        for op in &blk.ops {
            match op {
                Op::Undef64 => {
                    has_undef64 = true;
                    env_tys.push(ParamTy::I64);
                }
                Op::Pure(p, args) => {
                    for &db in args {
                        check_db(&env_tys, db, bi)?;
                    }
                    match p {
                        PureOp::SymAddr(_, _) => {
                            if !args.is_empty() {
                                bail!("--emit-monadic: block {} SymAddr expects 0 args", bi);
                            }
                            uses_sym = true;
                            env_tys.push(ParamTy::I64);
                        }
                        PureOp::AllocaAddr(_, _) => {
                            if !args.is_empty() {
                                bail!("--emit-monadic: block {} AllocaAddr expects 0 args", bi);
                            }
                            uses_alloca = true;
                            env_tys.push(ParamTy::I64);
                        }
                        _ => {
                            let dummy_env: Vec<(String, ParamTy)> = env_tys
                                .iter()
                                .enumerate()
                                .map(|(i, &t)| (format!("v{}", i), t))
                                .collect();
                            let (res_ty, _) = emit_pure_op(p, args, &dummy_env)?;
                            env_tys.push(res_ty);
                        }
                    }
                }
                Op::Load { out64, addr, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    env_tys.push(if *out64 { ParamTy::I64 } else { ParamTy::I32 });
                }
                Op::LoadPair64 { addr } => {
                    check_db(&env_tys, *addr, bi)?;
                    env_tys.push(ParamTy::I64);
                    env_tys.push(ParamTy::I64);
                }
                Op::LoadD { addr } | Op::LoadQ { addr } => {
                    check_db(&env_tys, *addr, bi)?;
                    env_tys.push(ParamTy::V128);
                }
                Op::LoadPairQ { addr } => {
                    check_db(&env_tys, *addr, bi)?;
                    env_tys.push(ParamTy::V128);
                    env_tys.push(ParamTy::V128);
                }
                Op::LoadVecN { n, addr, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    for _ in 0..*n {
                        env_tys.push(ParamTy::V128);
                    }
                }
                Op::Store { addr, val, .. } | Op::StoreD { addr, val } | Op::StoreQ { addr, val } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *val, bi)?;
                }
                Op::StorePair64 { addr, val1, val2 } | Op::StorePairQ { addr, val1, val2 } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *val1, bi)?;
                    check_db(&env_tys, *val2, bi)?;
                }
                Op::StoreVecN { addr, vals, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    for &v in vals {
                        check_db(&env_tys, v, bi)?;
                    }
                }
                Op::LoadAtomic { out64, addr, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    env_tys.push(if *out64 { ParamTy::I64 } else { ParamTy::I32 });
                }
                Op::StoreAtomic { addr, val, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *val, bi)?;
                }
                Op::AtomicRmw {
                    out64, addr, val, ..
                } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *val, bi)?;
                    env_tys.push(if *out64 { ParamTy::I64 } else { ParamTy::I32 });
                }
                Op::Cas {
                    out64,
                    addr,
                    cmp,
                    new_val,
                    ..
                } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *cmp, bi)?;
                    check_db(&env_tys, *new_val, bi)?;
                    env_tys.push(if *out64 { ParamTy::I64 } else { ParamTy::I32 });
                }
                Op::Stxr { addr, val, .. } => {
                    check_db(&env_tys, *addr, bi)?;
                    check_db(&env_tys, *val, bi)?;
                    env_tys.push(ParamTy::I32);
                }
                Op::Call {
                    args, ret_count, ..
                } => {
                    for &db in args {
                        check_db(&env_tys, db, bi)?;
                    }
                    has_call = true;
                    blk_has_call = true;
                    for _ in 0..*ret_count {
                        env_tys.push(ParamTy::I64);
                    }
                }
                Op::CallIndirect {
                    target,
                    args,
                    ret_count,
                    ..
                } => {
                    check_db(&env_tys, *target, bi)?;
                    for &db in args {
                        check_db(&env_tys, db, bi)?;
                    }
                    has_call = true;
                    blk_has_call = true;
                    for _ in 0..*ret_count {
                        env_tys.push(ParamTy::I64);
                    }
                }
            }
        }

        let check_jump = |target: usize, args: &[usize]| -> Result<()> {
            if target >= n {
                bail!(
                    "--emit-monadic: block {} jumps to invalid block {}",
                    bi,
                    target
                );
            }
            let tgt_params = &ir.blocks[target].params;
            if args.len() != tgt_params.len() {
                bail!(
                    "--emit-monadic: block {} jump to {} arg count {} != param count {}",
                    bi,
                    target,
                    args.len(),
                    tgt_params.len()
                );
            }
            for (&db, &expected_ty) in args.iter().zip(tgt_params.iter()) {
                let got_ty = check_db(&env_tys, db, bi)?;
                if got_ty != expected_ty {
                    bail!(
                        "--emit-monadic: block {} jump arg type mismatch to block {} (got {:?}, expected {:?})",
                        bi,
                        target,
                        got_ty,
                        expected_ty
                    );
                }
            }
            Ok(())
        };

        match &blk.term {
            Term::Ret(vals) => {
                if vals.len() != ir.ret_tys.len() {
                    bail!(
                        "--emit-monadic: block {} ret count {} != fn ret count {}",
                        bi,
                        vals.len(),
                        ir.ret_tys.len()
                    );
                }
                for (&db, &expected_ty) in vals.iter().zip(ir.ret_tys.iter()) {
                    let got_ty = check_db(&env_tys, db, bi)?;
                    if got_ty != expected_ty {
                        bail!(
                            "--emit-monadic: block {} ret value type {:?} != {:?}",
                            bi,
                            got_ty,
                            expected_ty
                        );
                    }
                }
            }
            Term::Jump { target, args } => {
                check_jump(*target, args)?;
                if blk_has_call {
                    has_call_before_branch = true;
                }
                out_deg[bi] = 1;
                preds[*target].push(bi);
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                check_db(&env_tys, cond_var_db(cond), bi)?;
                check_jump(*t_bid, t_args)?;
                check_jump(*f_bid, f_args)?;
                if blk_has_call {
                    has_call_before_branch = true;
                }
                if t_bid == f_bid {
                    out_deg[bi] = 1;
                    preds[*t_bid].push(bi);
                } else {
                    out_deg[bi] = 2;
                    preds[*t_bid].push(bi);
                    preds[*f_bid].push(bi);
                }
            }
            Term::TailCall { args, .. } => {
                for &db in args {
                    check_db(&env_tys, db, bi)?;
                }
                has_tail_call = true;
            }
            Term::CallNoRet { args, .. } => {
                for &db in args {
                    check_db(&env_tys, db, bi)?;
                }
                has_call = true;
            }
            Term::TailCallIndirect { target, args, .. } => {
                check_db(&env_tys, *target, bi)?;
                for &db in args {
                    check_db(&env_tys, db, bi)?;
                }
                has_tail_call = true;
            }
            Term::Switch { scrut, cases } => {
                check_db(&env_tys, *scrut, bi)?;
                let mut seen_tgts = BTreeSet::new();
                for &(_, tgt, ref args) in cases {
                    check_jump(tgt, args)?;
                    if seen_tgts.insert(tgt) {
                        out_deg[bi] += 1;
                        preds[tgt].push(bi);
                    }
                }
                if blk_has_call {
                    has_call_before_branch = true;
                }
            }
            Term::Unreachable => {}
        }
    }

    // Reverse topological sort (sinks first, entry last) via Kahn's algorithm.
    let mut rev_topo = Vec::with_capacity(n);
    let mut q: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    while let Some(u) = q.pop_front() {
        rev_topo.push(u);
        for &p in &preds[u] {
            out_deg[p] -= 1;
            if out_deg[p] == 0 {
                q.push_back(p);
            }
        }
    }
    let is_cyclic = rev_topo.len() != n;
    if is_cyclic {
        rev_topo = (0..n).collect();
    }

    let needs_fuel = is_cyclic || has_call_before_branch;
    let pass_sym = uses_sym || has_call_before_branch;
    let pass_alloca = uses_alloca || has_call_before_branch;

    Ok(MonadicPlan {
        rev_topo,
        is_cyclic,
        #[cfg(test)]
        uses_sym,
        #[cfg(test)]
        uses_alloca,
        has_call,
        has_tail_call,
        has_undef64,
        needs_fuel,
        pass_sym,
        pass_alloca,
    })
}

/// Sanitize DWARF parameter names for top-level monadic definitions so they never collide with
/// internal binders (`allocaBase`, `symAddr`, `fuel`, `v<n>`, `bs<n>`, `rv<n>`).
fn resolve_monadic_param_names(hints: &DwarfHints, count: usize) -> Vec<String> {
    let raw = hints.resolve_param_names(count);
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(count);
    for name in raw {
        let mut cand = if is_monadic_internal_name(&name) {
            format!("p_{}", name)
        } else {
            name
        };
        while !used.insert(cand.clone()) {
            cand.push('_');
        }
        out.push(cand);
    }
    out
}

fn is_monadic_internal_name(name: &str) -> bool {
    if matches!(name, "allocaBase" | "symAddr" | "fuel" | "ro" | "rw" | "env") {
        return true;
    }
    for prefix in ["v", "bs", "rv", "p"] {
        if let Some(rest) = name.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()) {
                return true;
            }
        }
    }
    false
}

/// Translate a `PureOp` including `PureOp::AllocaAddr`.
fn emit_monadic_pure_op(
    op: &PureOp,
    args: &[usize],
    env: &[(String, ParamTy)],
) -> Result<(ParamTy, String)> {
    match *op {
        PureOp::AllocaAddr(slot, off) => {
            if !args.is_empty() {
                bail!("--emit-monadic: AllocaAddr expects 0 args, got {}", args.len());
            }
            Ok((
                ParamTy::I64,
                format!("allocaBase {} + BitVec.ofInt 64 {}", slot, fmt_int(off)),
            ))
        }
        _ => emit_pure_op(op, args, env),
    }
}

/// Compute SSA liveness inside a single block.
///
/// Any SSA value defined strictly before the last `Op::Call` / `Op::CallIndirect` in the block
/// is marked live so the call's wildcard-return fallback environment (`preEnv`) can reference
/// every value in `env` cleanly with zero unused-variable warnings.
fn compute_monadic_block_liveness(blk: &BasicBlock) -> Vec<bool> {
    let p = blk.params.len();
    let mut op_env_len = Vec::with_capacity(blk.ops.len());
    let mut env_len = p;
    let mut last_call_env_len: Option<usize> = None;

    for op in &blk.ops {
        op_env_len.push(env_len);
        match op {
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => env_len += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => env_len += 2,
            Op::LoadVecN { n, .. } => env_len += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                last_call_env_len = Some(env_len);
                env_len += *ret_count;
            }
        }
    }

    let total = env_len;
    let mut live = vec![false; total];
    let mark = |live: &mut [bool], cur_len: usize, db: usize| {
        if let Some(id) = cur_len.checked_sub(1 + db) {
            live[id] = true;
        }
    };

    // Everything before the last call is referenced in its fallback `preEnv`.
    if let Some(pre_len) = last_call_env_len {
        for slot in live.iter_mut().take(pre_len) {
            *slot = true;
        }
    }

    match &blk.term {
        Term::Ret(vals) => {
            for &db in vals {
                mark(&mut live, total, db);
            }
        }
        Term::Jump { args, .. } => {
            for &db in args {
                mark(&mut live, total, db);
            }
        }
        Term::CondBr {
            cond,
            t_args,
            f_args,
            ..
        } => {
            mark(&mut live, total, cond_var_db(cond));
            for &db in t_args {
                mark(&mut live, total, db);
            }
            for &db in f_args {
                mark(&mut live, total, db);
            }
        }
        Term::TailCall { args, .. } | Term::CallNoRet { args, .. } => {
            for &db in args {
                mark(&mut live, total, db);
            }
        }
        Term::TailCallIndirect { target, args, .. } => {
            mark(&mut live, total, *target);
            for &db in args {
                mark(&mut live, total, db);
            }
        }
        Term::Switch { scrut, cases } => {
            mark(&mut live, total, *scrut);
            for (_, _, args) in cases {
                for &db in args {
                    mark(&mut live, total, db);
                }
            }
        }
        Term::Unreachable => {}
    }

    for (op_idx, op) in blk.ops.iter().enumerate().rev() {
        let cur = op_env_len[op_idx];
        match op {
            Op::Pure(_, args) => {
                if live[cur] {
                    for &db in args {
                        mark(&mut live, cur, db);
                    }
                }
            }
            Op::Load { addr, .. }
            | Op::LoadPair64 { addr }
            | Op::LoadD { addr }
            | Op::LoadQ { addr }
            | Op::LoadPairQ { addr }
            | Op::LoadVecN { addr, .. }
            | Op::LoadAtomic { addr, .. } => {
                mark(&mut live, cur, *addr);
            }
            Op::Store { addr, val, .. }
            | Op::StoreD { addr, val }
            | Op::StoreQ { addr, val }
            | Op::StoreAtomic { addr, val, .. }
            | Op::AtomicRmw { addr, val, .. }
            | Op::Stxr { addr, val, .. } => {
                mark(&mut live, cur, *addr);
                mark(&mut live, cur, *val);
            }
            Op::Cas {
                addr, cmp, new_val, ..
            } => {
                mark(&mut live, cur, *addr);
                mark(&mut live, cur, *cmp);
                mark(&mut live, cur, *new_val);
            }
            Op::StorePair64 { addr, val1, val2 } | Op::StorePairQ { addr, val1, val2 } => {
                mark(&mut live, cur, *addr);
                mark(&mut live, cur, *val1);
                mark(&mut live, cur, *val2);
            }
            Op::StoreVecN { addr, vals, .. } => {
                mark(&mut live, cur, *addr);
                for &v in vals {
                    mark(&mut live, cur, v);
                }
            }
            Op::Call { args, .. } => {
                for &db in args {
                    mark(&mut live, cur, db);
                }
            }
            Op::CallIndirect { target, args, .. } => {
                mark(&mut live, cur, *target);
                for &db in args {
                    mark(&mut live, cur, db);
                }
            }
            Op::Undef64 => {}
        }
    }
    live
}

fn block_has_call(blk: &BasicBlock) -> bool {
    blk.ops
        .iter()
        .any(|op| matches!(op, Op::Call { .. } | Op::CallIndirect { .. }))
}

fn block_uses_sym_directly(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::SymAddr(_, _), _) => {
                if live[id] {
                    return true;
                }
                id += 1;
            }
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => id += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => id += 2,
            Op::LoadVecN { n, .. } => id += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => id += *ret_count,
        }
    }
    false
}

fn block_uses_alloca_directly(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::AllocaAddr(_, _), _) => {
                if live[id] {
                    return true;
                }
                id += 1;
            }
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => id += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => id += 2,
            Op::LoadVecN { n, .. } => id += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => id += *ret_count,
        }
    }
    false
}

/// Format a Lean list expression for `envGetList env idxs` matching `evalMonadicOps` definitionally.
fn fmt_val_args(idxs: &[usize], env: &[(String, ParamTy)]) -> Result<String> {
    let mut elems = Vec::with_capacity(idxs.len());
    for &db in idxs {
        let (name, ty) = lookup_env(env, db)?;
        elems.push(fmt_val_ctor(ty, name));
    }
    Ok(format!("[{}]", elems.join(", ")))
}

/// Format the current reversed `env` (head = newest SSA value) as a Lean `List Val` literal.
fn fmt_lean_env_list(env: &[(String, ParamTy)]) -> String {
    let elems: Vec<String> = env
        .iter()
        .rev()
        .map(|(name, ty)| fmt_val_ctor(*ty, name))
        .collect();
    format!("[{}]", elems.join(", "))
}

/// Format the fallback terminator continuation `fun env => ...` matching `evalMonadicFuel_succ_blk`
/// definitionally for a block after a call with an unexpected return-value shape.
fn fmt_fallback_term_cont(ir_expr: &str, blk: &BasicBlock, sym_expr: &str, ab_expr: &str) -> String {
    match &blk.term {
        Term::Ret(vals) => {
            let idxs: Vec<String> = vals.iter().map(|i| i.to_string()).collect();
            format!("fun env => .ret (envGetList env [{}])", idxs.join(", "))
        }
        Term::Jump { target, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => evalMonadicFuel {} {} {} fuel {} (envGetList env [{}])",
                ir_expr,
                sym_expr,
                ab_expr,
                target,
                idxs.join(", ")
            )
        }
        Term::CondBr {
            cond,
            t_bid,
            t_args,
            f_bid,
            f_args,
        } => {
            let t_idxs: Vec<String> = t_args.iter().map(|i| i.to_string()).collect();
            let f_idxs: Vec<String> = f_args.iter().map(|i| i.to_string()).collect();
            let cond_ir = fmt_ir_cond_expr(cond);
            format!(
                "fun env => if evalCond env ({}) then evalMonadicFuel {} {} {} fuel {} (envGetList env [{}]) else evalMonadicFuel {} {} {} fuel {} (envGetList env [{}])",
                cond_ir,
                ir_expr,
                sym_expr,
                ab_expr,
                t_bid,
                t_idxs.join(", "),
                ir_expr,
                sym_expr,
                ab_expr,
                f_bid,
                f_idxs.join(", ")
            )
        }
        Term::TailCall { sym_id, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .tailCall {} (envGetList env [{}])",
                sym_id,
                idxs.join(", ")
            )
        }
        Term::CallNoRet { sym, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .callNoRet {} (envGetList env [{}])",
                sym,
                idxs.join(", ")
            )
        }
        Term::TailCallIndirect { target, args, .. } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .tailCallIndirect (envGet env {}).as64 (envGetList env [{}])",
                target,
                idxs.join(", ")
            )
        }
        Term::Switch { scrut, cases } => {
            let entries: Vec<String> = cases
                .iter()
                .map(|(k, tgt, args)| {
                    let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
                    format!("(0x{:x}#64, {}, [{}])", k, tgt, idxs.join(", "))
                })
                .collect();
            format!(
                "fun env => match VDec.Extract.lookupSwitch (envGet env {}).as64 [{}] with | some (tgt, jargs) => evalMonadicFuel {} {} {} fuel tgt (envGetList env jargs) | none => .fail",
                scrut,
                entries.join(", "),
                ir_expr,
                sym_expr,
                ab_expr
            )
        }
        Term::Unreachable => "fun _ => .fail".to_string(),
    }
}

fn fmt_ir_cond_expr(c: &crate::lift::Cond) -> String {
    use crate::emit::fmt_cond;
    use crate::lift::Cond;
    match *c {
        Cond::Flags(cc, idx) => format!(".flags {} {}", fmt_cond(cc), idx),
        Cond::EqZero32(idx) => format!(".eqZero32 {}", idx),
        Cond::NeZero32(idx) => format!(".neZero32 {}", idx),
        Cond::EqZero64(idx) => format!(".eqZero64 {}", idx),
        Cond::NeZero64(idx) => format!(".neZero64 {}", idx),
        Cond::BitZero64(idx, bit) => format!(".bitZero64 {} {}", idx, bit),
        Cond::BitOne64(idx, bit) => format!(".bitOne64 {} {}", idx, bit),
    }
}

/// Emit the body of a block starting at `blk.ops[start_op..]` into `s`, recursively nesting
/// `match rv with | [.i64 ...] => ... | _ => ...` for any `Op::Call` / `Op::CallIndirect`.
#[allow(clippy::too_many_arguments)]
fn emit_monadic_ops_and_term<FTerm>(
    s: &mut String,
    indent: &str,
    fn_name: &str,
    ir_expr: &str,
    bi: usize,
    blk: &BasicBlock,
    start_op: usize,
    live: &[bool],
    env: &mut Vec<(String, ParamTy)>,
    sym_expr: &str,
    ab_expr: &str,
    emit_term: &FTerm,
) -> Result<()>
where
    FTerm: Fn(&mut String, &str, &[(String, ParamTy)]) -> Result<()>,
{
    for op_idx in start_op..blk.ops.len() {
        let op = &blk.ops[op_idx];
        match op {
            Op::Pure(pure_op, args) => {
                let id = env.len();
                let (ty, expr) = emit_monadic_pure_op(pure_op, args, env)?;
                let vname = format!("v{}", id);
                if live[id] {
                    writeln!(s, "{}let {} : {} := {}", indent, vname, lean_ty(ty), expr).unwrap();
                }
                env.push((vname, ty));
            }
            Op::Load {
                width,
                signed,
                out64,
                addr,
            } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let vname = format!("v{}", id);
                let read_expr = format!("MProg.load {} {}", addr_expr, fmt_mem_width(*width));
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    let (ty, decode_expr) = emit_decode_load(*width, *signed, *out64, &bs_name);
                    writeln!(
                        s,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        decode_expr
                    )
                    .unwrap();
                    env.push((vname, ty));
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::LoadPair64 { addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                let read_expr = format!("MProg.load16 {}", addr_expr);
                if live[id] || live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    if live[id] {
                        writeln!(
                            s,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.take 8) 0",
                            indent, lo_name, bs_name
                        )
                        .unwrap();
                    }
                    if live[id + 1] {
                        writeln!(
                            s,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.drop 8) 0",
                            indent, hi_name, bs_name
                        )
                        .unwrap();
                    }
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                }
                env.push((lo_name, ParamTy::I64));
                env.push((hi_name, ParamTy::I64));
            }
            Op::LoadD { addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let vname = format!("v{}", id);
                let read_expr = format!("MProg.load {} .X64", addr_expr);
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    writeln!(
                        s,
                        "{}let {} : BitVec 128 := (Arm64.word64OfBytesLE {} 0).zeroExtend 128",
                        indent, vname, bs_name
                    )
                    .unwrap();
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                }
                env.push((vname, ParamTy::V128));
            }
            Op::LoadQ { addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let vname = format!("v{}", id);
                let read_expr = format!("MProg.load16 {}", addr_expr);
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    writeln!(
                        s,
                        "{}let {} : BitVec 128 := Arm64.word128OfBytesLE {} 0",
                        indent, vname, bs_name
                    )
                    .unwrap();
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                }
                env.push((vname, ParamTy::V128));
            }
            Op::LoadPairQ { addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                let read_expr = format!("MProg.load32 {}", addr_expr);
                if live[id] || live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    if live[id] {
                        writeln!(
                            s,
                            "{}let {} : BitVec 128 := Arm64.word128OfBytesLE ({}.take 16) 0",
                            indent, lo_name, bs_name
                        )
                        .unwrap();
                    }
                    if live[id + 1] {
                        writeln!(
                            s,
                            "{}let {} : BitVec 128 := Arm64.word128OfBytesLE ({}.drop 16) 0",
                            indent, hi_name, bs_name
                        )
                        .unwrap();
                    }
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                }
                env.push((lo_name, ParamTy::V128));
                env.push((hi_name, ParamTy::V128));
            }
            Op::LoadVecN { q, n, addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let step = if *q { 16 } else { 8 };
                let total = n * step;
                let read_expr = format!("MProg.loadN {} {}", addr_expr, total);
                let any_live = (0..*n).any(|k| live[id + k]);
                if any_live {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    for k in 0..*n {
                        if live[id + k] {
                            let vname = format!("v{}", id + k);
                            if *q {
                                writeln!(
                                    s,
                                    "{}let {} : BitVec 128 := Arm64.word128OfBytesLE {} {}",
                                    indent,
                                    vname,
                                    bs_name,
                                    k * 16
                                )
                                .unwrap();
                            } else {
                                writeln!(
                                    s,
                                    "{}let {} : BitVec 128 := (Arm64.word64OfBytesLE {} {}).zeroExtend 128",
                                    indent,
                                    vname,
                                    bs_name,
                                    k * 8
                                )
                                .unwrap();
                            }
                        }
                    }
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                }
                for k in 0..*n {
                    env.push((format!("v{}", id + k), ParamTy::V128));
                }
            }
            Op::Store { width, addr, val } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname, vty) = lookup_env(env, *val)?;
                let patch_expr = emit_encode_store(*width, vname, vty);
                writeln!(s, "{}MProg.store {} {}", indent, addr_expr, patch_expr).unwrap();
            }
            Op::StoreD { addr, val } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname, vty) = lookup_env(env, *val)?;
                let v128 = coerce_as128(vname, vty);
                writeln!(
                    s,
                    "{}MProg.store {} (Arm64.leBytes64 ({}.truncate 64))",
                    indent, addr_expr, v128
                )
                .unwrap();
            }
            Op::StoreQ { addr, val } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname, vty) = lookup_env(env, *val)?;
                let v128 = coerce_as128(vname, vty);
                writeln!(
                    s,
                    "{}MProg.store {} (Arm64.leBytes128 {})",
                    indent, addr_expr, v128
                )
                .unwrap();
            }
            Op::StorePair64 { addr, val1, val2 } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (v1name, v1ty) = lookup_env(env, *val1)?;
                let (v2name, v2ty) = lookup_env(env, *val2)?;
                let v1_64 = coerce_as64(v1name, v1ty);
                let v2_64 = coerce_as64(v2name, v2ty);
                writeln!(
                    s,
                    "{}MProg.store {} (Arm64.leBytes64 {} ++ Arm64.leBytes64 {})",
                    indent, addr_expr, v1_64, v2_64
                )
                .unwrap();
            }
            Op::StorePairQ { addr, val1, val2 } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (v1name, v1ty) = lookup_env(env, *val1)?;
                let (v2name, v2ty) = lookup_env(env, *val2)?;
                let v1_128 = coerce_as128(v1name, v1ty);
                let v2_128 = coerce_as128(v2name, v2ty);
                writeln!(
                    s,
                    "{}MProg.store {} (Arm64.leBytes128 {} ++ Arm64.leBytes128 {})",
                    indent, addr_expr, v1_128, v2_128
                )
                .unwrap();
            }
            Op::StoreVecN { q, addr, vals } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let mut val_items = Vec::with_capacity(vals.len());
                for &vdb in vals {
                    let (vname, vty) = lookup_env(env, vdb)?;
                    val_items.push(fmt_val_ctor(vty, vname));
                }
                writeln!(
                    s,
                    "{}MProg.store {} (encodeVecN {} [{}])",
                    indent,
                    addr_expr,
                    q,
                    val_items.join(", ")
                )
                .unwrap();
            }
            Op::LoadAtomic { width, out64, addr } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let vname = format!("v{}", id);
                let read_expr = format!("MProg.loadAtomic {} {}", addr_expr, fmt_mem_width(*width));
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, read_expr).unwrap();
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        s,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        decode_expr
                    )
                    .unwrap();
                    env.push((vname, ty));
                } else {
                    writeln!(s, "{}let _ ← {}", indent, read_expr).unwrap();
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::StoreAtomic { width, addr, val } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname, vty) = lookup_env(env, *val)?;
                let patch_expr = emit_encode_store(*width, vname, vty);
                writeln!(
                    s,
                    "{}MProg.storeAtomic {} {} {}",
                    indent,
                    addr_expr,
                    fmt_mem_width(*width),
                    patch_expr
                )
                .unwrap();
            }
            Op::AtomicRmw {
                op,
                width,
                out64,
                addr,
                val,
            } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname_in, vty_in) = lookup_env(env, *val)?;
                let val_expr = coerce_as64(vname_in, vty_in);
                let vname = format!("v{}", id);
                let rmw_expr = format!(
                    "MProg.atomicRmw {} {} {} {}",
                    fmt_atomic_op(*op),
                    fmt_mem_width(*width),
                    addr_expr,
                    val_expr
                );
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, rmw_expr).unwrap();
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        s,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        decode_expr
                    )
                    .unwrap();
                    env.push((vname, ty));
                } else {
                    writeln!(s, "{}let _ ← {}", indent, rmw_expr).unwrap();
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::Cas {
                width,
                out64,
                addr,
                cmp,
                new_val,
            } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (cname, cty) = lookup_env(env, *cmp)?;
                let cmp_expr = coerce_as64(cname, cty);
                let (nname, nty) = lookup_env(env, *new_val)?;
                let new_expr = coerce_as64(nname, nty);
                let vname = format!("v{}", id);
                let cas_expr = format!(
                    "MProg.cas {} {} {} {}",
                    fmt_mem_width(*width),
                    addr_expr,
                    cmp_expr,
                    new_expr
                );
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(s, "{}let {} ← {}", indent, bs_name, cas_expr).unwrap();
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        s,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        decode_expr
                    )
                    .unwrap();
                    env.push((vname, ty));
                } else {
                    writeln!(s, "{}let _ ← {}", indent, cas_expr).unwrap();
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::Stxr { width, addr, val } => {
                let id = env.len();
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname_in, vty_in) = lookup_env(env, *val)?;
                let patch_expr = emit_encode_store(*width, vname_in, vty_in);
                let vname = format!("v{}", id);
                let stxr_expr = format!(
                    "MProg.stxr {} {} {}",
                    fmt_mem_width(*width),
                    addr_expr,
                    patch_expr
                );
                if live[id] {
                    writeln!(s, "{}let {} ← {}", indent, vname, stxr_expr).unwrap();
                } else {
                    writeln!(s, "{}let _ ← {}", indent, stxr_expr).unwrap();
                }
                env.push((vname, ParamTy::I32));
            }
            Op::Call {
                sym,
                args,
                ret_count,
                ..
            } => {
                let rv_name = format!("rv{}", op_idx);
                let arg_vals = fmt_val_args(args, env)?;
                writeln!(
                    s,
                    "{}let {} ← MProg.doCall {} {} {}",
                    indent, rv_name, sym, arg_vals, ret_count
                )
                .unwrap();
                return emit_call_continuation(
                    s,
                    indent,
                    fn_name,
                    ir_expr,
                    bi,
                    blk,
                    op_idx,
                    *ret_count,
                    &rv_name,
                    live,
                    env,
                    sym_expr,
                    ab_expr,
                    emit_term,
                );
            }
            Op::CallIndirect {
                target,
                args,
                ret_count,
                is_sret,
                ..
            } => {
                let rv_name = format!("rv{}", op_idx);
                let (tname, tty) = lookup_env(env, *target)?;
                let tgt_expr = coerce_as64(tname, tty);
                let arg_vals = fmt_val_args(args, env)?;
                let call_fn = if *is_sret {
                    "MProg.doCallIndirectSret"
                } else {
                    "MProg.doCallIndirect"
                };
                writeln!(
                    s,
                    "{}let {} ← {} {} {} {}",
                    indent, rv_name, call_fn, tgt_expr, arg_vals, ret_count
                )
                .unwrap();
                return emit_call_continuation(
                    s,
                    indent,
                    fn_name,
                    ir_expr,
                    bi,
                    blk,
                    op_idx,
                    *ret_count,
                    &rv_name,
                    live,
                    env,
                    sym_expr,
                    ab_expr,
                    emit_term,
                );
            }
            Op::Undef64 => {
                let id = env.len();
                let vname = format!("v{}", id);
                if live[id] {
                    writeln!(s, "{}let {} ← MProg.undef64M", indent, vname).unwrap();
                } else {
                    writeln!(s, "{}let _ ← MProg.undef64M", indent).unwrap();
                }
                env.push((vname, ParamTy::I64));
            }
        }
    }

    emit_term(s, indent, env)
}

#[allow(clippy::too_many_arguments)]
fn emit_call_continuation<FTerm>(
    s: &mut String,
    indent: &str,
    fn_name: &str,
    ir_expr: &str,
    bi: usize,
    blk: &BasicBlock,
    op_idx: usize,
    ret_count: usize,
    rv_name: &str,
    live: &[bool],
    env: &mut Vec<(String, ParamTy)>,
    sym_expr: &str,
    ab_expr: &str,
    emit_term: &FTerm,
) -> Result<()>
where
    FTerm: Fn(&mut String, &str, &[(String, ParamTy)]) -> Result<()>,
{
    let pre_env_lean = fmt_lean_env_list(env);
    let base_id = env.len();
    let mut pat_elems = Vec::with_capacity(ret_count);
    for r in 0..ret_count {
        let id = base_id + r;
        let vname = format!("v{}", id);
        if live[id] {
            pat_elems.push(format!(".i64 {}", vname));
        } else {
            pat_elems.push(".i64 _".to_string());
        }
        env.push((vname, ParamTy::I64));
    }

    writeln!(s, "{}match {} with", indent, rv_name).unwrap();
    writeln!(s, "{}| [{}] => do", indent, pat_elems.join(", ")).unwrap();
    let inner_indent = format!("{}    ", indent);
    emit_monadic_ops_and_term(
        s,
        &inner_indent,
        fn_name,
        ir_expr,
        bi,
        blk,
        op_idx + 1,
        live,
        env,
        sym_expr,
        ab_expr,
        emit_term,
    )?;

    let rem_k = op_idx + 1;
    let term_cont = fmt_fallback_term_cont(ir_expr, blk, sym_expr, ab_expr);
    if rem_k == blk.ops.len() {
        writeln!(
            s,
            "{}| _ => ({}) ({}.reverse ++ {})",
            indent, term_cont, rv_name, pre_env_lean
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "{}| _ => (evalMonadicOps {} {} ({}_ir_{}.ops.drop {}) ({}.reverse ++ {})).bind ({})",
            indent, sym_expr, ab_expr, fn_name, bi, rem_k, rv_name, pre_env_lean, term_cont
        )
        .unwrap();
    }
    Ok(())
}

/// Emit O(N) tactic lines proving `evalMonadicOps symAddr allocaBase blk.ops env = <shallow body>`.
///
/// Replaces each live pure/load result in `env` with a local `let`-binding immediately so that
/// DAGs of pure operations never expand exponentially.
#[allow(clippy::too_many_arguments)]
fn emit_monadic_tv_tactics(
    lines: &mut Vec<String>,
    fn_name: &str,
    bi: usize,
    blk: &BasicBlock,
    live: &[bool],
    init_env: &[(String, ParamTy)],
    pass_sym: bool,
    pass_alloca: bool,
    jump_exact: impl FnOnce(usize) -> String,
    cond_exacts: impl FnOnce(usize, usize) -> (String, String),
    mut switch_exact: impl FnMut(usize) -> String,
) -> Result<()> {
    let mut env: Vec<(String, ParamTy)> = init_env.to_vec();

    for (op_idx, op) in blk.ops.iter().enumerate() {
        match op {
            Op::Pure(pure_op, args) => {
                let id = env.len();
                let (ty, expr) = emit_monadic_pure_op(pure_op, args, &env)?;
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_pure_step]".to_string());
                if live[id] {
                    lines.push(format!("let {} : {} := {}", vname, lean_ty(ty), expr));
                    // `evalPureOp` uses `List.getD` (semireducible) for variadic SIMD ops, which
                    // forces `isDefEq` into full `whnf` and unfolds `let`-bound argument DAGs
                    // unless we factor the step through a `have` over opaque argument binders.
                    let needs_abstract_step = matches!(
                        pure_op,
                        PureOp::SimdInsDup { .. }
                            | PureOp::SimdTbl { .. }
                            | PureOp::SimdDeinterleave { .. }
                            | PureOp::SimdInterleave { .. }
                            | PureOp::SimdLd4rLane { .. }
                            | PureOp::SimdPackSingle { .. }
                            | PureOp::SimdSetLaneFromChunk { .. }
                    );
                    if needs_abstract_step && !args.is_empty() {
                        let m = args.len();
                        let mut arg_infos: Vec<(String, ParamTy)> = Vec::with_capacity(m);
                        let mut abs_env: Vec<(String, ParamTy)> = Vec::with_capacity(m);
                        for (k, &db) in args.iter().enumerate() {
                            let (aname, aty) = lookup_env(&env, db)?;
                            arg_infos.push((aname.to_string(), aty));
                            abs_env.push((format!("_a{}", k), aty));
                        }
                        let abs_args: Vec<usize> = (0..m).map(|k| m - 1 - k).collect();
                        let (_, abs_expr) = emit_monadic_pure_op(pure_op, &abs_args, &abs_env)?;
                        let binders = arg_infos
                            .iter()
                            .enumerate()
                            .map(|(k, (_, aty))| format!("(_a{} : {})", k, lean_ty(*aty)))
                            .collect::<Vec<_>>()
                            .join(" ");
                        let val_pats = arg_infos
                            .iter()
                            .enumerate()
                            .map(|(k, (_, aty))| {
                                format!("Val{}", fmt_val_ctor(*aty, &format!("_a{}", k)))
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        let wilds = vec!["_"; m + 2].join(" ");
                        let app_args = arg_infos
                            .iter()
                            .map(|(n, _)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(" ");
                        let hname = format!("_hstep{}", id);
                        lines.push(format!(
                            "have {} : ∀ (_sym : SymId → BitVec 64) (_ab : AllocaId → BitVec 64) {}, evalPureOp _sym _ab {} [{}] = Val{} := fun {} => rfl",
                            hname,
                            binders,
                            crate::emit::fmt_pure_op(pure_op),
                            val_pats,
                            fmt_val_ctor(ty, &format!("({})", abs_expr)),
                            wilds
                        ));
                        lines.push(format!(
                            "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) ({} _ _ {})) ?_",
                            hname, app_args
                        ));
                    } else {
                        lines.push(format!(
                            "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val{})) ?_",
                            fmt_val_ctor(ty, &vname)
                        ));
                    }
                } else {
                    // Abstract dead pushed `Val` immediately so consecutive dead pure ops do not
                    // duplicate `env` and cause exponential term-size blowup.
                    lines.push(
                        "refine (fun (h : ∀ _x : Val, (evalMonadicOps _ _ _ (_x :: _)).bind _ = _) => h _) (fun _ => ?_)"
                            .to_string(),
                    );
                }
                env.push((vname, ty));
            }
            Op::Load {
                width,
                signed,
                out64,
                addr: _,
            } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_load_step, MProg.readMem_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMem _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    let (ty, decode_expr) = emit_decode_load(*width, *signed, *out64, &bs_name);
                    lines.push(format!(
                        "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val{})) ?_",
                        fmt_val_ctor(ty, &format!("({})", decode_expr))
                    ));
                    lines.push(format!("generalize ({}) = {}", decode_expr, vname));
                    env.push((vname, ty));
                } else {
                    lines.push("refine congrArg (MProg.readMem _ _) (funext fun _ => ?_)".to_string());
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::LoadPair64 { .. } => {
                let id = env.len();
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                lines.push("rw [evalMonadicOps_loadPair64_step, MProg.readMem16_bind]".to_string());
                if live[id] || live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMem16 _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    if live[id] {
                        lines.push(format!(
                            "generalize Arm64.word64OfBytesLE ({}.take 8) 0 = {}",
                            bs_name, lo_name
                        ));
                    }
                    if live[id + 1] {
                        lines.push(format!(
                            "generalize Arm64.word64OfBytesLE ({}.drop 8) 0 = {}",
                            bs_name, hi_name
                        ));
                    }
                } else {
                    lines.push("refine congrArg (MProg.readMem16 _) (funext fun _ => ?_)".to_string());
                }
                env.push((lo_name, ParamTy::I64));
                env.push((hi_name, ParamTy::I64));
            }
            Op::LoadD { .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_loadD_step, MProg.readMem_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMem _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    lines.push(format!(
                        "generalize ((Arm64.word64OfBytesLE {} 0).zeroExtend 128) = {}",
                        bs_name, vname
                    ));
                } else {
                    lines.push("refine congrArg (MProg.readMem _ _) (funext fun _ => ?_)".to_string());
                }
                env.push((vname, ParamTy::V128));
            }
            Op::LoadQ { .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_loadQ_step, MProg.readMem16_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMem16 _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    lines.push(format!(
                        "generalize Arm64.word128OfBytesLE {} 0 = {}",
                        bs_name, vname
                    ));
                } else {
                    lines.push("refine congrArg (MProg.readMem16 _) (funext fun _ => ?_)".to_string());
                }
                env.push((vname, ParamTy::V128));
            }
            Op::LoadPairQ { .. } => {
                let id = env.len();
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                lines.push("rw [evalMonadicOps_loadPairQ_step, MProg.readMem32_bind]".to_string());
                if live[id] || live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMem32 _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    if live[id] {
                        lines.push(format!(
                            "generalize Arm64.word128OfBytesLE ({}.take 16) 0 = {}",
                            bs_name, lo_name
                        ));
                    }
                    if live[id + 1] {
                        lines.push(format!(
                            "generalize Arm64.word128OfBytesLE ({}.drop 16) 0 = {}",
                            bs_name, hi_name
                        ));
                    }
                } else {
                    lines.push("refine congrArg (MProg.readMem32 _) (funext fun _ => ?_)".to_string());
                }
                env.push((lo_name, ParamTy::V128));
                env.push((hi_name, ParamTy::V128));
            }
            Op::LoadVecN { q, n, .. } => {
                let id = env.len();
                lines.push("rw [evalMonadicOps_loadVecN_step, MProg.readMemN_bind]".to_string());
                let any_live = (0..*n).any(|k| live[id + k]);
                if any_live {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readMemN _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    let lane_expr = |k: usize| -> String {
                        if *q {
                            format!("Arm64.word128OfBytesLE {} {}", bs_name, k * 16)
                        } else {
                            format!("(Arm64.word64OfBytesLE {} {}).zeroExtend 128", bs_name, k * 8)
                        }
                    };
                    let rev_vals: Vec<String> = (0..*n)
                        .rev()
                        .map(|k| format!("Val.v128 ({})", lane_expr(k)))
                        .collect();
                    lines.push(format!(
                        "refine Eq.trans (congrArg (fun xs : List Val => (evalMonadicOps _ _ _ (xs ++ _)).bind _) (rfl : _ = [{}])) ?_",
                        rev_vals.join(", ")
                    ));
                    for k in 0..*n {
                        if live[id + k] {
                            let vname = format!("v{}", id + k);
                            lines.push(format!("generalize ({}) = {}", lane_expr(k), vname));
                        }
                    }
                } else {
                    lines.push(
                        "refine congrArg (MProg.readMemN _ _) (funext fun _ => ?_)".to_string(),
                    );
                }
                for k in 0..*n {
                    env.push((format!("v{}", id + k), ParamTy::V128));
                }
            }
            Op::Store { .. } => {
                lines.push("rw [evalMonadicOps_store_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreD { .. } => {
                lines.push("rw [evalMonadicOps_storeD_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreQ { .. } => {
                lines.push("rw [evalMonadicOps_storeQ_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StorePair64 { .. } => {
                lines.push("rw [evalMonadicOps_storePair64_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StorePairQ { .. } => {
                lines.push("rw [evalMonadicOps_storePairQ_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreVecN { .. } => {
                lines.push("rw [evalMonadicOps_storeVecN_step, MProg.writeMem_bind]".to_string());
                lines.push("refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::LoadAtomic { width, out64, .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_loadAtomic_step, MProg.readAtomic_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.readAtomic _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    lines.push(format!(
                        "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val{})) ?_",
                        fmt_val_ctor(ty, &format!("({})", decode_expr))
                    ));
                    lines.push(format!("generalize ({}) = {}", decode_expr, vname));
                    env.push((vname, ty));
                } else {
                    lines.push("refine congrArg (MProg.readAtomic _ _) (funext fun _ => ?_)".to_string());
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::StoreAtomic { .. } => {
                lines.push("rw [evalMonadicOps_storeAtomic_step, MProg.writeAtomic_bind]".to_string());
                lines.push("refine congrArg (MProg.writeAtomic _ _ _) ?_".to_string());
            }
            Op::AtomicRmw { width, out64, .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_atomicRmw_step, MProg.atomicRmwOp_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.atomicRmwOp _ _ _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    lines.push(format!(
                        "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val{})) ?_",
                        fmt_val_ctor(ty, &format!("({})", decode_expr))
                    ));
                    lines.push(format!("generalize ({}) = {}", decode_expr, vname));
                    env.push((vname, ty));
                } else {
                    lines.push("refine congrArg (MProg.atomicRmwOp _ _ _ _) (funext fun _ => ?_)".to_string());
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::Cas { width, out64, .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_cas_step, MProg.casOp_bind]".to_string());
                if live[id] {
                    let bs_name = format!("bs{}", id);
                    lines.push(format!(
                        "refine congrArg (MProg.casOp _ _ _ _) (funext fun {} => ?_)",
                        bs_name
                    ));
                    let (ty, decode_expr) = emit_decode_load(*width, false, *out64, &bs_name);
                    lines.push(format!(
                        "refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val{})) ?_",
                        fmt_val_ctor(ty, &format!("({})", decode_expr))
                    ));
                    lines.push(format!("generalize ({}) = {}", decode_expr, vname));
                    env.push((vname, ty));
                } else {
                    lines.push("refine congrArg (MProg.casOp _ _ _ _) (funext fun _ => ?_)".to_string());
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    env.push((vname, ty));
                }
            }
            Op::Stxr { .. } => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_stxr_step, MProg.stxrOp_bind]".to_string());
                if live[id] {
                    lines.push(format!(
                        "refine congrArg (MProg.stxrOp _ _ _) (funext fun {} => ?_)",
                        vname
                    ));
                } else {
                    lines.push("refine congrArg (MProg.stxrOp _ _ _) (funext fun _ => ?_)".to_string());
                }
                env.push((vname, ParamTy::I32));
            }
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                let rv_name = format!("rv{}", op_idx);
                match op {
                    Op::CallIndirect { is_sret: true, .. } => {
                        lines.push("rw [evalMonadicOps_callIndirectSret_step, MProg.callIndirectSret_bind]".to_string());
                        lines.push(format!(
                            "refine congrArg (MProg.callIndirectSret _ _ _) (funext fun {} => ?_)",
                            rv_name
                        ));
                    }
                    Op::CallIndirect { is_sret: false, .. } => {
                        lines.push("rw [evalMonadicOps_callIndirect_step, MProg.callIndirect_bind]".to_string());
                        lines.push(format!(
                            "refine congrArg (MProg.callIndirect _ _ _) (funext fun {} => ?_)",
                            rv_name
                        ));
                    }
                    _ => {
                        lines.push("rw [evalMonadicOps_call_step, MProg.call_bind]".to_string());
                        lines.push(format!(
                            "refine congrArg (MProg.call _ _ _) (funext fun {} => ?_)",
                            rv_name
                        ));
                    }
                }

                let rem_ops = &blk.ops[op_idx + 1..];
                let need_indep = !rem_ops.is_empty() && (!pass_sym || !pass_alloca);
                let fallback_close = if rem_ops.is_empty() {
                    "rw [evalMonadicOps_nil, MProg.ret_bind]; try rfl".to_string()
                } else {
                    if need_indep {
                        let hfb_name = format!("hfb{}", op_idx);
                        emit_fallback_indep_have(
                            lines,
                            &hfb_name,
                            fn_name,
                            bi,
                            op_idx + 1,
                            rem_ops,
                            pass_sym,
                            pass_alloca,
                        );
                        lines.push(format!("rw [← {}]", hfb_name));
                    }
                    "rfl".to_string()
                };

                let base_id = env.len();
                emit_rv_rcases(lines, &rv_name, *ret_count, base_id, &fallback_close);
                for r in 0..*ret_count {
                    env.push((format!("v{}", base_id + r), ParamTy::I64));
                }
            }
            Op::Undef64 => {
                let id = env.len();
                let vname = format!("v{}", id);
                lines.push("rw [evalMonadicOps_undef64_step, MProg.undef64_bind]".to_string());
                if live[id] {
                    lines.push(format!(
                        "refine congrArg MProg.undef64 (funext fun {} => ?_)",
                        vname
                    ));
                } else {
                    lines.push("refine congrArg MProg.undef64 (funext fun _ => ?_)".to_string());
                }
                env.push((vname, ParamTy::I64));
            }
        }
    }

    lines.push("rw [evalMonadicOps_nil, MProg.ret_bind]".to_string());
    match &blk.term {
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. } => {
            lines.push("try rfl".to_string());
        }
        Term::Unreachable => {}
        Term::Jump { target, .. } => {
            lines.push(format!("exact {}", jump_exact(*target)));
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            let (t_call, f_call) = cond_exacts(*t_bid, *f_bid);
            lines.push("refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)".to_string());
            lines.push(format!("· exact {}", t_call));
            lines.push(format!("· exact {}", f_call));
        }
        Term::Switch { cases, .. } => {
            lines.push("try dsimp only".to_string());
            emit_switch_tv_tactics(lines, cases, |tgt| switch_exact(tgt));
        }
    }
    Ok(())
}

/// Emit an O(|rem_ops|) `have <hfb>` showing `evalMonadicOps symAddr allocaBase rem_ops env`
/// agrees with the substituted `(fun _ => 0#64)` when `!pass_sym` or `!pass_alloca`.
#[allow(clippy::too_many_arguments)]
fn emit_fallback_indep_have(
    lines: &mut Vec<String>,
    hfb_name: &str,
    fn_name: &str,
    bi: usize,
    drop_k: usize,
    rem_ops: &[Op],
    pass_sym: bool,
    pass_alloca: bool,
) {
    let sym_rhs = if pass_sym { "symAddr" } else { "(fun _ => 0#64)" };
    let ab_rhs = if pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };
    let ops_expr = format!("({}_ir_{}.ops.drop {})", fn_name, bi, drop_k);
    lines.push(format!(
        "have {} : ∀ e : List Val, evalMonadicOps symAddr allocaBase {} e = evalMonadicOps {} {} {} e := by",
        hfb_name, ops_expr, sym_rhs, ab_rhs, ops_expr
    ));
    lines.push("  intro e".to_string());
    lines.push(format!("  delta {}_ir_{}", fn_name, bi));
    lines.push("  dsimp only [List.drop]".to_string());
    for op in rem_ops {
        match op {
            Op::Pure(_, _) => {
                lines.push("  rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step]".to_string());
            }
            Op::Load { .. } => {
                lines.push("  rw [evalMonadicOps_load_step, evalMonadicOps_load_step]".to_string());
                lines.push("  refine congrArg (MProg.readMem _ _) (funext fun _ => ?_)".to_string());
            }
            Op::LoadPair64 { .. } => {
                lines.push("  rw [evalMonadicOps_loadPair64_step, evalMonadicOps_loadPair64_step]".to_string());
                lines.push("  refine congrArg (MProg.readMem16 _) (funext fun _ => ?_)".to_string());
            }
            Op::LoadD { .. } => {
                lines.push("  rw [evalMonadicOps_loadD_step, evalMonadicOps_loadD_step]".to_string());
                lines.push("  refine congrArg (MProg.readMem _ _) (funext fun _ => ?_)".to_string());
            }
            Op::LoadQ { .. } => {
                lines.push("  rw [evalMonadicOps_loadQ_step, evalMonadicOps_loadQ_step]".to_string());
                lines.push("  refine congrArg (MProg.readMem16 _) (funext fun _ => ?_)".to_string());
            }
            Op::LoadPairQ { .. } => {
                lines.push("  rw [evalMonadicOps_loadPairQ_step, evalMonadicOps_loadPairQ_step]".to_string());
                lines.push("  refine congrArg (MProg.readMem32 _) (funext fun _ => ?_)".to_string());
            }
            Op::LoadVecN { .. } => {
                lines.push("  rw [evalMonadicOps_loadVecN_step, evalMonadicOps_loadVecN_step]".to_string());
                lines.push("  refine congrArg (MProg.readMemN _ _) (funext fun _ => ?_)".to_string());
            }
            Op::Store { .. } => {
                lines.push("  rw [evalMonadicOps_store_step, evalMonadicOps_store_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreD { .. } => {
                lines.push("  rw [evalMonadicOps_storeD_step, evalMonadicOps_storeD_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreQ { .. } => {
                lines.push("  rw [evalMonadicOps_storeQ_step, evalMonadicOps_storeQ_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StorePair64 { .. } => {
                lines.push("  rw [evalMonadicOps_storePair64_step, evalMonadicOps_storePair64_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StorePairQ { .. } => {
                lines.push("  rw [evalMonadicOps_storePairQ_step, evalMonadicOps_storePairQ_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::StoreVecN { .. } => {
                lines.push("  rw [evalMonadicOps_storeVecN_step, evalMonadicOps_storeVecN_step]".to_string());
                lines.push("  refine congrArg (MProg.writeMem _ _) ?_".to_string());
            }
            Op::LoadAtomic { .. } => {
                lines.push("  rw [evalMonadicOps_loadAtomic_step, evalMonadicOps_loadAtomic_step]".to_string());
                lines.push("  refine congrArg (MProg.readAtomic _ _) (funext fun _ => ?_)".to_string());
            }
            Op::StoreAtomic { .. } => {
                lines.push("  rw [evalMonadicOps_storeAtomic_step, evalMonadicOps_storeAtomic_step]".to_string());
                lines.push("  refine congrArg (MProg.writeAtomic _ _ _) ?_".to_string());
            }
            Op::AtomicRmw { .. } => {
                lines.push("  rw [evalMonadicOps_atomicRmw_step, evalMonadicOps_atomicRmw_step]".to_string());
                lines.push("  refine congrArg (MProg.atomicRmwOp _ _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::Cas { .. } => {
                lines.push("  rw [evalMonadicOps_cas_step, evalMonadicOps_cas_step]".to_string());
                lines.push("  refine congrArg (MProg.casOp _ _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::Stxr { .. } => {
                lines.push("  rw [evalMonadicOps_stxr_step, evalMonadicOps_stxr_step]".to_string());
                lines.push("  refine congrArg (MProg.stxrOp _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::Call { .. } => {
                lines.push("  rw [evalMonadicOps_call_step, evalMonadicOps_call_step]".to_string());
                lines.push("  refine congrArg (MProg.call _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::CallIndirect { is_sret: true, .. } => {
                lines.push("  rw [evalMonadicOps_callIndirectSret_step, evalMonadicOps_callIndirectSret_step]".to_string());
                lines.push("  refine congrArg (MProg.callIndirectSret _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::CallIndirect { is_sret: false, .. } => {
                lines.push("  rw [evalMonadicOps_callIndirect_step, evalMonadicOps_callIndirect_step]".to_string());
                lines.push("  refine congrArg (MProg.callIndirect _ _ _) (funext fun _ => ?_)".to_string());
            }
            Op::Undef64 => {
                lines.push("  rw [evalMonadicOps_undef64_step, evalMonadicOps_undef64_step]".to_string());
                lines.push("  refine congrArg MProg.undef64 (funext fun _ => ?_)".to_string());
            }
        }
    }
    lines.push("  rfl".to_string());
    lines.push(format!("delta {}_ir_{} at {}", fn_name, bi, hfb_name));
}

/// Emit `rcases` splitting `rv` into the expected `[.i64 v<base>, ...]` shape and closing ONLY
/// the non-matching return shapes via `fallback_close`, leaving the clean `[.i64 ...]` goal open
/// without ever running `rfl` on the remaining block body.
fn emit_rv_rcases(
    lines: &mut Vec<String>,
    rv_name: &str,
    ret_count: usize,
    base_id: usize,
    fallback_close: &str,
) {
    let mut cur = rv_name.to_string();
    for r in 0..ret_count {
        let elem = format!("{}_e{}", rv_name, r);
        let tail = format!("{}_t{}", rv_name, r);
        let vname = format!("v{}", base_id + r);
        lines.push(format!("rcases {} with _ | ⟨{}, {}⟩", cur, elem, tail));
        lines.push(format!("· {}", fallback_close));
        lines.push(format!("rcases {} with _ | {} | _ | _", elem, vname));
        lines.push(format!("· {}", fallback_close));
        lines.push("rotate_left 1".to_string());
        lines.push(format!("· {}", fallback_close));
        lines.push(format!("· {}", fallback_close));
        cur = tail;
    }
    lines.push(format!("rcases {} with _ | _", cur));
    lines.push("rotate_left 1".to_string());
    lines.push(format!("· {}", fallback_close));
}

fn fmt_monadic_acyclic_call(
    fn_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    pass_sym: bool,
    pass_alloca: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 3);
    parts.push(format!("{}MonadicBlk{}", fn_name, target));
    if pass_sym {
        parts.push("symAddr".to_string());
    }
    if pass_alloca {
        parts.push("allocaBase".to_string());
    }
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    Ok(parts.join(" "))
}

fn fmt_monadic_fuel_call(
    fn_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    pass_sym: bool,
    pass_alloca: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 4);
    parts.push(format!("{}MonadicFuelBlk{}", fn_name, target));
    if pass_sym {
        parts.push("symAddr".to_string());
    }
    if pass_alloca {
        parts.push("allocaBase".to_string());
    }
    parts.push("fuel".to_string());
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    Ok(parts.join(" "))
}

fn fmt_monadic_cps_call(
    k_name: &str,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 1);
    parts.push(k_name.to_string());
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    Ok(parts.join(" "))
}

fn fmt_monadic_cont_ty(params: &[ParamTy]) -> String {
    let mut parts: Vec<&str> = params.iter().map(|&t| lean_ty(t)).collect();
    parts.push("MProg (List Val)");
    parts.join(" → ")
}

fn fmt_monadic_cont_ih_ty(ir_expr: &str, target: usize, params: &[ParamTy], k_name: &str) -> String {
    let mut binders = Vec::with_capacity(params.len());
    let mut k_args = Vec::with_capacity(params.len());
    for (pi, &ty) in params.iter().enumerate() {
        let pname = format!("q{}", pi);
        binders.push(format!("({} : {})", pname, lean_ty(ty)));
        k_args.push(pname);
    }
    let val_list = fmt_val_list(params, "q");
    let k_app = if k_args.is_empty() {
        k_name.to_string()
    } else {
        format!("{} {}", k_name, k_args.join(" "))
    };
    let lhs = format!(
        "evalMonadicFuel {} symAddr allocaBase fuel {} {}",
        ir_expr, target, val_list
    );
    if binders.is_empty() {
        format!("{} = {}", lhs, k_app)
    } else {
        format!("∀ {}, {} = {}", binders.join(" "), lhs, k_app)
    }
}

/// Emit a standalone, non-mutual CPS per-block definition `<fn>MonadicBlk<i>Step` and its O(N)
/// translation-validation theorem `<fn>MonadicBlk<i>Step_eq`.
///
/// When `sharded == true`, the definition and theorem are self-contained inside `Shard<k>` (taking
/// `(irFn : IRFn)` / `(hblk : irFn.blocks[bi]? = some <fn>_ir_<i>)` instead of referencing `<fn>IR`
/// directly) so all blocks compile in parallel across Lake workers.
pub fn emit_monadic_shard_block(
    fn_name: &str,
    ir: &IrFn,
    bi: usize,
    plan: &MonadicPlan,
    sharded: bool,
) -> Result<String> {
    let mut out = String::new();
    let blk = &ir.blocks[bi];
    let live = compute_monadic_block_liveness(blk);
    let p = blk.params.len();
    let blk_has_call = block_has_call(blk);
    let blk_has_branch = matches!(
        blk.term,
        Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
    );
    let step_needs_ir = sharded && blk_has_call && blk_has_branch;
    let step_needs_sym =
        block_uses_sym_directly(blk, &live) || (blk_has_call && plan.pass_sym);
    let step_needs_alloca =
        block_uses_alloca_directly(blk, &live) || (blk_has_call && plan.pass_alloca);
    let step_needs_fuel = blk_has_call && blk_has_branch;

    let ir_expr = if sharded {
        "irFn".to_string()
    } else {
        format!("{}IR", fn_name)
    };

    let mut step_binders = Vec::new();
    if step_needs_ir {
        step_binders.push("(irFn : IRFn)".to_string());
    }
    if step_needs_sym {
        step_binders.push("(symAddr : SymId → BitVec 64)".to_string());
    }
    if step_needs_alloca {
        step_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
    }
    if step_needs_fuel {
        step_binders.push("(fuel : Nat)".to_string());
    }
    match &blk.term {
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. }
        | Term::Unreachable => {}
        Term::Jump { target, .. } => {
            step_binders.push(format!(
                "(k : {})",
                fmt_monadic_cont_ty(&ir.blocks[*target].params)
            ));
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            step_binders.push(format!(
                "(kt : {})",
                fmt_monadic_cont_ty(&ir.blocks[*t_bid].params)
            ));
            step_binders.push(format!(
                "(kf : {})",
                fmt_monadic_cont_ty(&ir.blocks[*f_bid].params)
            ));
        }
        Term::Switch { cases, .. } => {
            for tgt in switch_unique_targets(cases) {
                step_binders.push(format!(
                    "(k_b{} : {})",
                    tgt,
                    fmt_monadic_cont_ty(&ir.blocks[tgt].params)
                ));
            }
        }
    }
    let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(live.len());
    for (pi, &ty) in blk.params.iter().enumerate() {
        let pname = if live[pi] {
            format!("p{}", pi)
        } else {
            format!("_p{}", pi)
        };
        step_binders.push(format!("({} : {})", pname, lean_ty(ty)));
        env.push((pname, ty));
    }

    if step_binders.is_empty() {
        writeln!(
            out,
            "@[expose] def {}MonadicBlk{}Step : MProg (List Val) := do",
            fn_name, bi
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "@[expose] def {}MonadicBlk{}Step {} : MProg (List Val) := do",
            fn_name,
            bi,
            step_binders.join(" ")
        )
        .unwrap();
    }

    let step_sym_expr = if step_needs_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let step_ab_expr = if step_needs_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    emit_monadic_ops_and_term(
        &mut out,
        "  ",
        fn_name,
        &ir_expr,
        bi,
        blk,
        0,
        &live,
        &mut env,
        step_sym_expr,
        step_ab_expr,
        &|s, indent, env| match &blk.term {
            Term::Ret(vals) => {
                let arg_vals = fmt_val_args(vals, env)?;
                writeln!(s, "{}pure {}", indent, arg_vals).unwrap();
                Ok(())
            }
            Term::Jump { target, args } => {
                let call = fmt_monadic_cps_call("k", args, &ir.blocks[*target].params, env)?;
                writeln!(s, "{}{}", indent, call).unwrap();
                Ok(())
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_expr = emit_cond(cond, env)?;
                let t_call = fmt_monadic_cps_call("kt", t_args, &ir.blocks[*t_bid].params, env)?;
                let f_call = fmt_monadic_cps_call("kf", f_args, &ir.blocks[*f_bid].params, env)?;
                writeln!(s, "{}if {} then", indent, cond_expr).unwrap();
                writeln!(s, "{}  {}", indent, t_call).unwrap();
                writeln!(s, "{}else", indent).unwrap();
                writeln!(s, "{}  {}", indent, f_call).unwrap();
                Ok(())
            }
            Term::Switch { scrut, cases } => {
                let (sname, sty) = lookup_env(env, *scrut)?;
                let scrut_expr = coerce_as64(sname, sty);
                writeln!(s, "{}match {} with", indent, scrut_expr).unwrap();
                for (k, tgt, args) in cases {
                    let kname = format!("k_b{}", tgt);
                    let call =
                        fmt_monadic_cps_call(&kname, args, &ir.blocks[*tgt].params, env)?;
                    writeln!(s, "{}| 0x{:x}#64 => {}", indent, k, call).unwrap();
                }
                writeln!(s, "{}| _ => MProg.fail", indent).unwrap();
                Ok(())
            }
            Term::TailCall { sym_id, args } => {
                let arg_vals = fmt_val_args(args, env)?;
                writeln!(s, "{}MProg.tailCall {} {}", indent, sym_id, arg_vals).unwrap();
                Ok(())
            }
            Term::CallNoRet { sym, args } => {
                let arg_vals = fmt_val_args(args, env)?;
                writeln!(s, "{}MProg.callNoRet {} {}", indent, sym, arg_vals).unwrap();
                Ok(())
            }
            Term::TailCallIndirect { target, args, .. } => {
                let (tname, tty) = lookup_env(env, *target)?;
                let tgt_expr = coerce_as64(tname, tty);
                let arg_vals = fmt_val_args(args, env)?;
                writeln!(
                    s,
                    "{}MProg.tailCallIndirect {} {}",
                    indent, tgt_expr, arg_vals
                )
                .unwrap();
                Ok(())
            }
            Term::Unreachable => {
                writeln!(s, "{}MProg.fail", indent).unwrap();
                Ok(())
            }
        },
    )?;
    writeln!(out).unwrap();

    // Standalone `<fn>MonadicBlk<i>Step_eq`.
    let mut eq_binders = Vec::new();
    if sharded {
        eq_binders.push("(irFn : IRFn)".to_string());
        eq_binders.push(format!(
            "(hblk : irFn.blocks[{}]? = some {}_ir_{})",
            bi, fn_name, bi
        ));
    }
    eq_binders.push("(symAddr : SymId → BitVec 64)".to_string());
    eq_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
    eq_binders.push("(fuel : Nat)".to_string());

    let mut step_call_args = Vec::new();
    if step_needs_ir {
        step_call_args.push("irFn".to_string());
    }
    if step_needs_sym {
        step_call_args.push("symAddr".to_string());
    }
    if step_needs_alloca {
        step_call_args.push("allocaBase".to_string());
    }
    if step_needs_fuel {
        step_call_args.push("fuel".to_string());
    }
    match &blk.term {
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. }
        | Term::Unreachable => {}
        Term::Jump { target, .. } => {
            eq_binders.push(format!(
                "(k : {})",
                fmt_monadic_cont_ty(&ir.blocks[*target].params)
            ));
            eq_binders.push(format!(
                "(hk : {})",
                fmt_monadic_cont_ih_ty(&ir_expr, *target, &ir.blocks[*target].params, "k")
            ));
            step_call_args.push("k".to_string());
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            eq_binders.push(format!(
                "(kt : {})",
                fmt_monadic_cont_ty(&ir.blocks[*t_bid].params)
            ));
            eq_binders.push(format!(
                "(hkt : {})",
                fmt_monadic_cont_ih_ty(&ir_expr, *t_bid, &ir.blocks[*t_bid].params, "kt")
            ));
            eq_binders.push(format!(
                "(kf : {})",
                fmt_monadic_cont_ty(&ir.blocks[*f_bid].params)
            ));
            eq_binders.push(format!(
                "(hkf : {})",
                fmt_monadic_cont_ih_ty(&ir_expr, *f_bid, &ir.blocks[*f_bid].params, "kf")
            ));
            step_call_args.push("kt".to_string());
            step_call_args.push("kf".to_string());
        }
        Term::Switch { cases, .. } => {
            for tgt in switch_unique_targets(cases) {
                let kname = format!("k_b{}", tgt);
                let hkname = format!("hk_b{}", tgt);
                eq_binders.push(format!(
                    "({} : {})",
                    kname,
                    fmt_monadic_cont_ty(&ir.blocks[tgt].params)
                ));
                eq_binders.push(format!(
                    "({} : {})",
                    hkname,
                    fmt_monadic_cont_ih_ty(&ir_expr, tgt, &ir.blocks[tgt].params, &kname)
                ));
                step_call_args.push(kname);
            }
        }
    }
    let mut init_env = Vec::with_capacity(p);
    for (pi, &ty) in blk.params.iter().enumerate() {
        let pname = format!("p{}", pi);
        eq_binders.push(format!("({} : {})", pname, lean_ty(ty)));
        step_call_args.push(pname.clone());
        init_env.push((pname, ty));
    }
    let args_list = fmt_val_list(&blk.params, "p");
    let vis = if sharded { "" } else { "private " };
    writeln!(
        out,
        "{}theorem {}MonadicBlk{}Step_eq {} :",
        vis,
        fn_name,
        bi,
        eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        out,
        "    evalMonadicFuel {} symAddr allocaBase (fuel + 1) {} {} =",
        ir_expr, bi, args_list
    )
    .unwrap();
    if step_call_args.is_empty() {
        writeln!(out, "      {}MonadicBlk{}Step := by", fn_name, bi).unwrap();
    } else {
        writeln!(
            out,
            "      {}MonadicBlk{}Step {} := by",
            fn_name,
            bi,
            step_call_args.join(" ")
        )
        .unwrap();
    }

    let first_rw = if sharded {
        "rw [evalMonadicFuel_succ_blk hblk]".to_string()
    } else {
        format!(
            "rw [evalMonadicFuel_succ_blk (blk := {}_ir_{}) rfl]",
            fn_name, bi
        )
    };
    let mut lines = vec![
        first_rw,
        format!(
            "delta {}_ir_{} {}MonadicBlk{}Step",
            fn_name, bi, fn_name, bi
        ),
    ];
    if block_has_mprog_effect(blk) {
        lines.push(MPROG_EFFECT_PRENORM_DSIMP.to_string());
    }
    let fmt_k_exact = |name: &str, tgt: usize| -> String {
        let n = ir.blocks[tgt].params.len();
        if n == 0 {
            name.to_string()
        } else {
            format!("{} {}", name, vec!["_"; n].join(" "))
        }
    };
    emit_monadic_tv_tactics(
        &mut lines,
        fn_name,
        bi,
        blk,
        &live,
        &init_env,
        step_needs_sym,
        step_needs_alloca,
        |t| fmt_k_exact("hk", t),
        |t, f| (fmt_k_exact("hkt", t), fmt_k_exact("hkf", f)),
        |t| fmt_k_exact(&format!("hk_b{}", t), t),
    )?;
    for line in &lines {
        writeln!(out, "  {}", line).unwrap();
    }
    writeln!(out).unwrap();
    Ok(out)
}

/// Pre-normalizes `MProg` smart-constructor binds (`MProg.load`, `MProg.load16`, `MProg.store`,
/// `MProg.doCall`, ...) to raw constructors with `zeta := false` so subsequent `refine congrArg`
/// steps never unfold `MProg.bind` across deep `let`-chains.
const MPROG_EFFECT_PRENORM_DSIMP: &str = "try dsimp (config := { zeta := false }) only [MProg.load, MProg.load16, MProg.load32, MProg.loadN, MProg.store, MProg.loadAtomic, MProg.storeAtomic, MProg.atomicRmw, MProg.cas, MProg.stxr, MProg.doCall, MProg.doCallIndirect, MProg.doCallIndirectSret, MProg.undef64M, Bind.bind, SeqRight.seqRight, MProg.bind]";

/// Whether `blk` emits at least one effectful `MProg` step requiring `zeta := false`
/// smart-constructor pre-normalization before `evalMonadicOps_*_step`.
fn block_has_mprog_effect(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| !matches!(op, Op::Pure { .. }))
}

fn emit_acyclic_monadic_section(
    fn_name: &str,
    ir: &IrFn,
    plan: &MonadicPlan,
    hints: &DwarfHints,
) -> Result<String> {
    let mut s = String::new();
    writeln!(s, "/-! ## Extracted Readable Monadic View (`--emit-monadic`) -/\n").unwrap();

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_monadic_block_liveness(blk);
        let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );
        let blk_has_call = block_has_call(blk);
        let blk_uses_sym = block_uses_sym_directly(blk, &live)
            || blk_passes_ctx
            || (blk_has_call && plan.pass_sym);
        let blk_uses_alloca = block_uses_alloca_directly(blk, &live)
            || blk_passes_ctx
            || (blk_has_call && plan.pass_alloca);

        let mut binders = Vec::new();
        if plan.pass_sym {
            binders.push(format!(
                "({} : SymId → BitVec 64)",
                if blk_uses_sym { "symAddr" } else { "_symAddr" }
            ));
        }
        if plan.pass_alloca {
            binders.push(format!(
                "({} : AllocaId → BitVec 64)",
                if blk_uses_alloca {
                    "allocaBase"
                } else {
                    "_allocaBase"
                }
            ));
        }
        let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(live.len());
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = if live[pi] {
                format!("p{}", pi)
            } else {
                format!("_p{}", pi)
            };
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push((pname, ty));
        }

        if binders.is_empty() {
            writeln!(s, "@[expose] def {}MonadicBlk{} : MProg (List Val) := do", fn_name, bi)
                .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}MonadicBlk{} {} : MProg (List Val) := do",
                fn_name,
                bi,
                binders.join(" ")
            )
            .unwrap();
        }

        let sym_expr = if plan.pass_sym {
            "symAddr"
        } else {
            "(fun _ => 0#64)"
        };
        let ab_expr = if plan.pass_alloca {
            "allocaBase"
        } else {
            "(fun _ => 0#64)"
        };

        let ir_expr = format!("{}IR", fn_name);
        emit_monadic_ops_and_term(
            &mut s,
            "  ",
            fn_name,
            &ir_expr,
            bi,
            blk,
            0,
            &live,
            &mut env,
            sym_expr,
            ab_expr,
            &|s, indent, env| match &blk.term {
                Term::Ret(vals) => {
                    let arg_vals = fmt_val_args(vals, env)?;
                    writeln!(s, "{}pure {}", indent, arg_vals).unwrap();
                    Ok(())
                }
                Term::Jump { target, args } => {
                    let call = fmt_monadic_acyclic_call(
                        fn_name,
                        *target,
                        args,
                        &ir.blocks[*target].params,
                        env,
                        plan.pass_sym,
                        plan.pass_alloca,
                    )?;
                    writeln!(s, "{}{}", indent, call).unwrap();
                    Ok(())
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_cond(cond, env)?;
                    let t_call = fmt_monadic_acyclic_call(
                        fn_name,
                        *t_bid,
                        t_args,
                        &ir.blocks[*t_bid].params,
                        env,
                        plan.pass_sym,
                        plan.pass_alloca,
                    )?;
                    let f_call = fmt_monadic_acyclic_call(
                        fn_name,
                        *f_bid,
                        f_args,
                        &ir.blocks[*f_bid].params,
                        env,
                        plan.pass_sym,
                        plan.pass_alloca,
                    )?;
                    writeln!(s, "{}if {} then", indent, cond_expr).unwrap();
                    writeln!(s, "{}  {}", indent, t_call).unwrap();
                    writeln!(s, "{}else", indent).unwrap();
                    writeln!(s, "{}  {}", indent, f_call).unwrap();
                    Ok(())
                }
                Term::Switch { scrut, cases } => {
                    let (sname, sty) = lookup_env(env, *scrut)?;
                    let scrut_expr = coerce_as64(sname, sty);
                    writeln!(s, "{}match {} with", indent, scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        let call = fmt_monadic_acyclic_call(
                            fn_name,
                            *tgt,
                            args,
                            &ir.blocks[*tgt].params,
                            env,
                            plan.pass_sym,
                            plan.pass_alloca,
                        )?;
                        writeln!(s, "{}| 0x{:x}#64 => {}", indent, k, call).unwrap();
                    }
                    writeln!(s, "{}| _ => MProg.fail", indent).unwrap();
                    Ok(())
                }
                Term::TailCall { sym_id, args } => {
                    let arg_vals = fmt_val_args(args, env)?;
                    writeln!(s, "{}MProg.tailCall {} {}", indent, sym_id, arg_vals).unwrap();
                    Ok(())
                }
                Term::CallNoRet { sym, args } => {
                    let arg_vals = fmt_val_args(args, env)?;
                    writeln!(s, "{}MProg.callNoRet {} {}", indent, sym, arg_vals).unwrap();
                    Ok(())
                }
                Term::TailCallIndirect { target, args, .. } => {
                    let (tname, tty) = lookup_env(env, *target)?;
                    let tgt_expr = coerce_as64(tname, tty);
                    let arg_vals = fmt_val_args(args, env)?;
                    writeln!(
                        s,
                        "{}MProg.tailCallIndirect {} {}",
                        indent, tgt_expr, arg_vals
                    )
                    .unwrap();
                    Ok(())
                }
                Term::Unreachable => {
                    writeln!(s, "{}MProg.fail", indent).unwrap();
                    Ok(())
                }
            },
        )?;
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Monadic` with DWARF parameter names.
    let param_names = resolve_monadic_param_names(hints, ir.params.len());
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if plan.pass_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_call_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        top_call_args.push("allocaBase".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname.clone());
    }

    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}Monadic : MProg (List Val) :=", fn_name).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}Monadic {} : MProg (List Val) :=",
            fn_name,
            top_binders.join(" ")
        )
        .unwrap();
    }
    if top_call_args.is_empty() {
        writeln!(s, "  {}MonadicBlk{}\n", fn_name, ir.entry).unwrap();
    } else {
        writeln!(
            s,
            "  {}MonadicBlk{} {}\n",
            fn_name,
            ir.entry,
            top_call_args.join(" ")
        )
        .unwrap();
    }

    // Compute DAG heights for O(N) per-block TV theorems.
    let mut height = vec![0usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
        };
    }
    let entry_height = height[ir.entry];
    writeln!(
        s,
        "@[expose] def {}MonadicMaxFuel : Nat := {}\n",
        fn_name, entry_height
    )
    .unwrap();

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_monadic_block_liveness(blk);
        let h = height[bi];

        let mut thm_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            "(allocaBase : AllocaId → BitVec 64)".to_string(),
            "(fuel : Nat)".to_string(),
        ];
        let mut mon_call_args = Vec::new();
        if plan.pass_sym {
            mon_call_args.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            mon_call_args.push("allocaBase".to_string());
        }
        let mut init_env = Vec::with_capacity(blk.params.len());
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            mon_call_args.push(pname.clone());
            init_env.push((pname, ty));
        }

        let args_list = fmt_val_list(&blk.params, "p");
        let mon_call = if mon_call_args.is_empty() {
            format!("{}MonadicBlk{}", fn_name, bi)
        } else {
            format!("{}MonadicBlk{} {}", fn_name, bi, mon_call_args.join(" "))
        };
        writeln!(
            s,
            "theorem {}MonadicBlk{}_eq {} :",
            fn_name,
            bi,
            thm_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {} {} =",
            fn_name, h, bi, args_list
        )
        .unwrap();
        writeln!(s, "      {} := by", mon_call).unwrap();

        let mut lines = vec![
            format!("rw [evalMonadicFuel_succ_blk (blk := {}_ir_{}) rfl]", fn_name, bi),
            format!("delta {}_ir_{} {}MonadicBlk{}", fn_name, bi, fn_name, bi),
        ];
        if block_has_mprog_effect(blk) {
            lines.push(MPROG_EFFECT_PRENORM_DSIMP.to_string());
        }
        let fmt_succ_eq = |tgt: usize| -> String {
            let slack = (h - 1) - height[tgt];
            let nparams = ir.blocks[tgt].params.len();
            let mut parts = vec![
                format!("{}MonadicBlk{}_eq", fn_name, tgt),
                "symAddr".to_string(),
                "allocaBase".to_string(),
                fmt_fuel_add("fuel", slack),
            ];
            for _ in 0..nparams {
                parts.push("_".to_string());
            }
            parts.join(" ")
        };
        emit_monadic_tv_tactics(
            &mut lines,
            fn_name,
            bi,
            blk,
            &live,
            &init_env,
            plan.pass_sym,
            plan.pass_alloca,
            fmt_succ_eq,
            |t, f| (fmt_succ_eq(t), fmt_succ_eq(f)),
            fmt_succ_eq,
        )?;
        for line in &lines {
            writeln!(s, "  {}", line).unwrap();
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Monadic_eq` with DWARF parameter names.
    let mut top_eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(allocaBase : AllocaId → BitVec 64)".to_string(),
        "(fuel : Nat)".to_string(),
    ];
    let mut top_eq_rhs_args = Vec::new();
    if plan.pass_sym {
        top_eq_rhs_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_eq_rhs_args.push("allocaBase".to_string());
    }
    let mut top_entry_vals = Vec::with_capacity(ir.params.len());
    let mut blk_eq_pass = vec![
        "symAddr".to_string(),
        "allocaBase".to_string(),
        "fuel".to_string(),
    ];
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_eq_rhs_args.push(aname.clone());
        top_entry_vals.push(fmt_val_ctor(ty, aname));
        blk_eq_pass.push(aname.clone());
    }
    let top_mon_call = if top_eq_rhs_args.is_empty() {
        format!("{}Monadic", fn_name)
    } else {
        format!("{}Monadic {}", fn_name, top_eq_rhs_args.join(" "))
    };
    writeln!(
        s,
        "theorem {}Monadic_eq {} :",
        fn_name,
        top_eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {} [{}] =",
        fn_name,
        entry_height,
        ir.entry,
        top_entry_vals.join(", ")
    )
    .unwrap();
    writeln!(s, "      {} :=", top_mon_call).unwrap();
    writeln!(
        s,
        "  {}MonadicBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        blk_eq_pass.join(" ")
    )
    .unwrap();

    Ok(s)
}

/// Emit an acyclic monadic function in sharded mode (`--shards > 1`), distributing per-block CPS
/// `<fn>MonadicBlk<i>Step` + `<fn>MonadicBlk<i>Step_eq` into `shard_blks` while `<Out>.lean`
/// only emits thin 1-line `<fn>MonadicBlk<i>` wrappers and 1-line `<fn>MonadicBlk<i>_eq` proofs.
fn emit_acyclic_monadic_sharded_section(
    fn_name: &str,
    ir: &IrFn,
    plan: &MonadicPlan,
    hints: &DwarfHints,
) -> Result<(String, BTreeMap<usize, String>)> {
    let mut s = String::new();
    let mut shard_blks: BTreeMap<usize, String> = BTreeMap::new();

    for bi in 0..ir.blocks.len() {
        let blk_code = emit_monadic_shard_block(fn_name, ir, bi, plan, true)?;
        shard_blks.insert(bi, blk_code);
    }

    writeln!(s, "/-! ## Extracted Readable Monadic View (`--emit-monadic`) -/\n").unwrap();

    let fmt_mon_blk_partial = |target: usize| -> String {
        let mut parts = vec![format!("{}MonadicBlk{}", fn_name, target)];
        if plan.pass_sym {
            parts.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            parts.push("allocaBase".to_string());
        }
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            format!("({})", parts.join(" "))
        }
    };

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_monadic_block_liveness(blk);
        let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );
        let blk_has_call = block_has_call(blk);
        let step_needs_sym =
            block_uses_sym_directly(blk, &live) || (blk_has_call && plan.pass_sym);
        let step_needs_alloca =
            block_uses_alloca_directly(blk, &live) || (blk_has_call && plan.pass_alloca);
        let blk_uses_sym = step_needs_sym || blk_passes_ctx;
        let blk_uses_alloca = step_needs_alloca || blk_passes_ctx;

        let mut binders = Vec::new();
        if plan.pass_sym {
            binders.push(format!(
                "({} : SymId → BitVec 64)",
                if blk_uses_sym { "symAddr" } else { "_symAddr" }
            ));
        }
        if plan.pass_alloca {
            binders.push(format!(
                "({} : AllocaId → BitVec 64)",
                if blk_uses_alloca {
                    "allocaBase"
                } else {
                    "_allocaBase"
                }
            ));
        }
        let mut call_args = Vec::new();
        if step_needs_sym {
            call_args.push("symAddr".to_string());
        }
        if step_needs_alloca {
            call_args.push("allocaBase".to_string());
        }
        match &blk.term {
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                call_args.push(fmt_mon_blk_partial(*target));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                call_args.push(fmt_mon_blk_partial(*t_bid));
                call_args.push(fmt_mon_blk_partial(*f_bid));
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    call_args.push(fmt_mon_blk_partial(tgt));
                }
            }
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            call_args.push(pname);
        }

        if binders.is_empty() {
            writeln!(s, "@[expose] def {}MonadicBlk{} : MProg (List Val) :=", fn_name, bi)
                .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}MonadicBlk{} {} : MProg (List Val) :=",
                fn_name,
                bi,
                binders.join(" ")
            )
            .unwrap();
        }
        if call_args.is_empty() {
            writeln!(s, "  {}MonadicBlk{}Step\n", fn_name, bi).unwrap();
        } else {
            writeln!(
                s,
                "  {}MonadicBlk{}Step {}\n",
                fn_name,
                bi,
                call_args.join(" ")
            )
            .unwrap();
        }
    }

    // Top-level `<fn>Monadic` with DWARF parameter names.
    let param_names = resolve_monadic_param_names(hints, ir.params.len());
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if plan.pass_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_call_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        top_call_args.push("allocaBase".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname.clone());
    }
    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}Monadic : MProg (List Val) :=", fn_name).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}Monadic {} : MProg (List Val) :=",
            fn_name,
            top_binders.join(" ")
        )
        .unwrap();
    }
    if top_call_args.is_empty() {
        writeln!(s, "  {}MonadicBlk{}\n", fn_name, ir.entry).unwrap();
    } else {
        writeln!(
            s,
            "  {}MonadicBlk{} {}\n",
            fn_name,
            ir.entry,
            top_call_args.join(" ")
        )
        .unwrap();
    }

    // Compute DAG heights for 1-line `<fn>MonadicBlk<i>_eq` proofs.
    let mut height = vec![0usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
        };
    }
    let entry_height = height[ir.entry];
    writeln!(
        s,
        "@[expose] def {}MonadicMaxFuel : Nat := {}\n",
        fn_name, entry_height
    )
    .unwrap();

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let h = height[bi];

        let mut thm_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            "(allocaBase : AllocaId → BitVec 64)".to_string(),
            "(fuel : Nat)".to_string(),
        ];
        let mut mon_call_args = Vec::new();
        if plan.pass_sym {
            mon_call_args.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            mon_call_args.push("allocaBase".to_string());
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            mon_call_args.push(pname);
        }
        let args_list = fmt_val_list(&blk.params, "p");
        let mon_call = if mon_call_args.is_empty() {
            format!("{}MonadicBlk{}", fn_name, bi)
        } else {
            format!("{}MonadicBlk{} {}", fn_name, bi, mon_call_args.join(" "))
        };
        let step_fuel = fmt_fuel_add("fuel", h - 1);
        let mut step_eq_args = vec![
            format!("{}IR", fn_name),
            "rfl".to_string(),
            "symAddr".to_string(),
            "allocaBase".to_string(),
            step_fuel,
        ];
        let fmt_hk = |tgt: usize| -> String {
            let slack = (h - 1) - height[tgt];
            let k_fuel = fmt_fuel_add("fuel", slack);
            format!(
                "({}MonadicBlk{}_eq symAddr allocaBase {})",
                fn_name, tgt, k_fuel
            )
        };
        match &blk.term {
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                step_eq_args.push(fmt_mon_blk_partial(*target));
                step_eq_args.push(fmt_hk(*target));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                step_eq_args.push(fmt_mon_blk_partial(*t_bid));
                step_eq_args.push(fmt_hk(*t_bid));
                step_eq_args.push(fmt_mon_blk_partial(*f_bid));
                step_eq_args.push(fmt_hk(*f_bid));
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    step_eq_args.push(fmt_mon_blk_partial(tgt));
                    step_eq_args.push(fmt_hk(tgt));
                }
            }
        }
        for pi in 0..blk.params.len() {
            step_eq_args.push(format!("p{}", pi));
        }
        writeln!(
            s,
            "theorem {}MonadicBlk{}_eq {} :",
            fn_name,
            bi,
            thm_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {} {} =",
            fn_name, h, bi, args_list
        )
        .unwrap();
        writeln!(s, "      {} :=", mon_call).unwrap();
        writeln!(
            s,
            "  {}MonadicBlk{}Step_eq {}\n",
            fn_name,
            bi,
            step_eq_args.join(" ")
        )
        .unwrap();
    }

    // Top-level `<fn>Monadic_eq` with DWARF parameter names.
    let mut top_eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(allocaBase : AllocaId → BitVec 64)".to_string(),
        "(fuel : Nat)".to_string(),
    ];
    let mut top_eq_rhs_args = Vec::new();
    if plan.pass_sym {
        top_eq_rhs_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_eq_rhs_args.push("allocaBase".to_string());
    }
    let mut top_entry_vals = Vec::with_capacity(ir.params.len());
    let mut blk_eq_pass = vec![
        "symAddr".to_string(),
        "allocaBase".to_string(),
        "fuel".to_string(),
    ];
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_eq_rhs_args.push(aname.clone());
        top_entry_vals.push(fmt_val_ctor(ty, aname));
        blk_eq_pass.push(aname.clone());
    }
    let top_mon_call = if top_eq_rhs_args.is_empty() {
        format!("{}Monadic", fn_name)
    } else {
        format!("{}Monadic {}", fn_name, top_eq_rhs_args.join(" "))
    };
    writeln!(
        s,
        "theorem {}Monadic_eq {} :",
        fn_name,
        top_eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {} [{}] =",
        fn_name,
        entry_height,
        ir.entry,
        top_entry_vals.join(", ")
    )
    .unwrap();
    writeln!(s, "      {} :=", top_mon_call).unwrap();
    writeln!(
        s,
        "  {}MonadicBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        blk_eq_pass.join(" ")
    )
    .unwrap();

    Ok((s, shard_blks))
}

fn emit_fuel_monadic_section(
    fn_name: &str,
    ir: &IrFn,
    plan: &MonadicPlan,
    hints: &DwarfHints,
    sharded: bool,
) -> Result<(String, BTreeMap<usize, String>)> {
    let mut s = String::new();
    let mut shard_blks: BTreeMap<usize, String> = BTreeMap::new();
    let sccs = compute_sccs_rev_topo(ir);

    writeln!(
        s,
        "/-! ## Extracted Readable Fuel-Indexed Monadic View (`--emit-monadic`) -/\n"
    )
    .unwrap();

    let sym_expr = if plan.pass_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let ab_expr = if plan.pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    let mut cyclic_scc_idx = 0usize;
    for (scc, is_cyclic_scc) in &sccs {
        if !*is_cyclic_scc {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let live = compute_monadic_block_liveness(blk);
            let p = blk.params.len();
            let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );
            let blk_has_call = block_has_call(blk);
            let step_needs_sym =
                block_uses_sym_directly(blk, &live) || (blk_has_call && plan.pass_sym);
            let step_needs_alloca =
                block_uses_alloca_directly(blk, &live) || (blk_has_call && plan.pass_alloca);
            let blk_uses_sym = step_needs_sym || blk_passes_ctx;
            let blk_uses_alloca = step_needs_alloca || blk_passes_ctx;

            if sharded {
                let blk_code = emit_monadic_shard_block(fn_name, ir, bi, plan, true)?;
                shard_blks.insert(bi, blk_code);

                let mut ctx_binders = Vec::new();
                if plan.pass_sym {
                    ctx_binders.push(format!(
                        "({} : SymId → BitVec 64)",
                        if blk_uses_sym { "symAddr" } else { "_symAddr" }
                    ));
                }
                if plan.pass_alloca {
                    ctx_binders.push(format!(
                        "({} : AllocaId → BitVec 64)",
                        if blk_uses_alloca {
                            "allocaBase"
                        } else {
                            "_allocaBase"
                        }
                    ));
                }
                let mut ty_parts: Vec<&str> = vec!["Nat"];
                for &ty in &blk.params {
                    ty_parts.push(lean_ty(ty));
                }
                ty_parts.push("MProg (List Val)");
                if ctx_binders.is_empty() {
                    writeln!(
                        s,
                        "@[expose] def {}MonadicFuelBlk{} : {}",
                        fn_name,
                        bi,
                        ty_parts.join(" → ")
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "@[expose] def {}MonadicFuelBlk{} {} : {}",
                        fn_name,
                        bi,
                        ctx_binders.join(" "),
                        ty_parts.join(" → ")
                    )
                    .unwrap();
                }
                let mut zero_pats = vec!["0".to_string()];
                for _ in 0..p {
                    zero_pats.push("_".to_string());
                }
                writeln!(s, "  | {} => .fail", zero_pats.join(", ")).unwrap();

                let mut succ_pats = vec![if blk_passes_ctx {
                    "fuel + 1".to_string()
                } else {
                    "_ + 1".to_string()
                }];
                let mut p_args = Vec::with_capacity(p);
                for pi in 0..p {
                    let pname = format!("p{}", pi);
                    succ_pats.push(pname.clone());
                    p_args.push(pname);
                }
                let fmt_fuel_cont = |tgt: usize| -> String {
                    let mut parts = vec![format!("{}MonadicFuelBlk{}", fn_name, tgt)];
                    if plan.pass_sym {
                        parts.push("symAddr".to_string());
                    }
                    if plan.pass_alloca {
                        parts.push("allocaBase".to_string());
                    }
                    parts.push("fuel".to_string());
                    format!("({})", parts.join(" "))
                };
                let mut step_args = Vec::new();
                if blk_has_call && blk_passes_ctx {
                    step_args.push(format!("{}IR", fn_name));
                }
                if step_needs_sym {
                    step_args.push("symAddr".to_string());
                }
                if step_needs_alloca {
                    step_args.push("allocaBase".to_string());
                }
                if blk_has_call && blk_passes_ctx {
                    step_args.push("fuel".to_string());
                }
                match &blk.term {
                    Term::Ret(_)
                    | Term::TailCall { .. }
                    | Term::CallNoRet { .. }
                    | Term::TailCallIndirect { .. }
                    | Term::Unreachable => {}
                    Term::Jump { target, .. } => step_args.push(fmt_fuel_cont(*target)),
                    Term::CondBr { t_bid, f_bid, .. } => {
                        step_args.push(fmt_fuel_cont(*t_bid));
                        step_args.push(fmt_fuel_cont(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            step_args.push(fmt_fuel_cont(tgt));
                        }
                    }
                }
                step_args.extend(p_args.iter().cloned());
                if step_args.is_empty() {
                    writeln!(
                        s,
                        "  | {} => {}MonadicBlk{}Step\n",
                        succ_pats.join(", "),
                        fn_name,
                        bi
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "  | {} => {}MonadicBlk{}Step {}\n",
                        succ_pats.join(", "),
                        fn_name,
                        bi,
                        step_args.join(" ")
                    )
                    .unwrap();
                }
                writeln!(
                    s,
                    "abbrev {}MonadicFuelBlk{}_zero := @{}MonadicFuelBlk{}.eq_1\nabbrev {}MonadicFuelBlk{}_succ := @{}MonadicFuelBlk{}.eq_2\n",
                    fn_name, bi, fn_name, bi, fn_name, bi, fn_name, bi
                )
                .unwrap();

                // Thin `<fn>MonadicFuelBlk<i>_eq` delegating to `<fn>MonadicBlk<i>Step_eq`.
                let mut thm_binders = vec![
                    "(symAddr : SymId → BitVec 64)".to_string(),
                    "(allocaBase : AllocaId → BitVec 64)".to_string(),
                    "(fuel : Nat)".to_string(),
                ];
                let mut call_args = Vec::new();
                if plan.pass_sym {
                    call_args.push("symAddr".to_string());
                }
                if plan.pass_alloca {
                    call_args.push("allocaBase".to_string());
                }
                call_args.push("fuel".to_string());
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let pname = format!("p{}", pi);
                    thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                    call_args.push(pname);
                }
                let args_list = fmt_val_list(&blk.params, "p");
                writeln!(
                    s,
                    "theorem {}MonadicFuelBlk{}_eq {} :",
                    fn_name,
                    bi,
                    thm_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    evalMonadicFuel {}IR symAddr allocaBase fuel {} {} =",
                    fn_name, bi, args_list
                )
                .unwrap();
                writeln!(
                    s,
                    "      {}MonadicFuelBlk{} {} := by",
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
                writeln!(s, "  cases fuel with").unwrap();
                writeln!(s, "  | zero => rfl").unwrap();
                let mut eq_args = vec![
                    format!("{}IR", fn_name),
                    "rfl".to_string(),
                    "symAddr".to_string(),
                    "allocaBase".to_string(),
                    "fuel".to_string(),
                ];
                let fmt_fuel_hk = |tgt: usize| -> String {
                    format!(
                        "({}MonadicFuelBlk{}_eq symAddr allocaBase fuel)",
                        fn_name, tgt
                    )
                };
                match &blk.term {
                    Term::Ret(_)
                    | Term::TailCall { .. }
                    | Term::CallNoRet { .. }
                    | Term::TailCallIndirect { .. }
                    | Term::Unreachable => {}
                    Term::Jump { target, .. } => {
                        eq_args.push(fmt_fuel_cont(*target));
                        eq_args.push(fmt_fuel_hk(*target));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        eq_args.push(fmt_fuel_cont(*t_bid));
                        eq_args.push(fmt_fuel_hk(*t_bid));
                        eq_args.push(fmt_fuel_cont(*f_bid));
                        eq_args.push(fmt_fuel_hk(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            eq_args.push(fmt_fuel_cont(tgt));
                            eq_args.push(fmt_fuel_hk(tgt));
                        }
                    }
                }
                eq_args.extend(p_args.iter().cloned());
                writeln!(
                    s,
                    "  | succ fuel => exact {}MonadicBlk{}Step_eq {}\n",
                    fn_name,
                    bi,
                    eq_args.join(" ")
                )
                .unwrap();
                continue;
            }

            let mut ctx_binders = Vec::new();
            if plan.pass_sym {
                ctx_binders.push(format!(
                    "({} : SymId → BitVec 64)",
                    if blk_uses_sym { "symAddr" } else { "_symAddr" }
                ));
            }
            if plan.pass_alloca {
                ctx_binders.push(format!(
                    "({} : AllocaId → BitVec 64)",
                    if blk_uses_alloca {
                        "allocaBase"
                    } else {
                        "_allocaBase"
                    }
                ));
            }
            let mut ty_parts: Vec<&str> = vec!["Nat"];
            for &ty in &blk.params {
                ty_parts.push(lean_ty(ty));
            }
            ty_parts.push("MProg (List Val)");

            if ctx_binders.is_empty() {
                writeln!(
                    s,
                    "@[expose] def {}MonadicFuelBlk{} : {}",
                    fn_name,
                    bi,
                    ty_parts.join(" → ")
                )
                .unwrap();
            } else {
                writeln!(
                    s,
                    "@[expose] def {}MonadicFuelBlk{} {} : {}",
                    fn_name,
                    bi,
                    ctx_binders.join(" "),
                    ty_parts.join(" → ")
                )
                .unwrap();
            }

            let mut zero_pats = vec!["0".to_string()];
            for _ in 0..p {
                zero_pats.push("_".to_string());
            }
            writeln!(s, "  | {} => .fail", zero_pats.join(", ")).unwrap();

            let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(live.len());
            let mut succ_pats = vec![if blk_passes_ctx {
                "fuel + 1".to_string()
            } else {
                "_ + 1".to_string()
            }];
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                succ_pats.push(pname.clone());
                env.push((pname, ty));
            }
            writeln!(s, "  | {} => do", succ_pats.join(", ")).unwrap();
            let ir_expr = format!("{}IR", fn_name);
            emit_monadic_ops_and_term(
                &mut s,
                "      ",
                fn_name,
                &ir_expr,
                bi,
                blk,
                0,
                &live,
                &mut env,
                sym_expr,
                ab_expr,
                &|s, indent, env| match &blk.term {
                    Term::Ret(vals) => {
                        let arg_vals = fmt_val_args(vals, env)?;
                        writeln!(s, "{}pure {}", indent, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::Jump { target, args } => {
                        let call = fmt_monadic_fuel_call(
                            fn_name,
                            *target,
                            args,
                            &ir.blocks[*target].params,
                            env,
                            plan.pass_sym,
                            plan.pass_alloca,
                        )?;
                        writeln!(s, "{}{}", indent, call).unwrap();
                        Ok(())
                    }
                    Term::CondBr {
                        cond,
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                    } => {
                        let cond_expr = emit_cond(cond, env)?;
                        let t_call = fmt_monadic_fuel_call(
                            fn_name,
                            *t_bid,
                            t_args,
                            &ir.blocks[*t_bid].params,
                            env,
                            plan.pass_sym,
                            plan.pass_alloca,
                        )?;
                        let f_call = fmt_monadic_fuel_call(
                            fn_name,
                            *f_bid,
                            f_args,
                            &ir.blocks[*f_bid].params,
                            env,
                            plan.pass_sym,
                            plan.pass_alloca,
                        )?;
                        writeln!(s, "{}if {} then", indent, cond_expr).unwrap();
                        writeln!(s, "{}  {}", indent, t_call).unwrap();
                        writeln!(s, "{}else", indent).unwrap();
                        writeln!(s, "{}  {}", indent, f_call).unwrap();
                        Ok(())
                    }
                    Term::Switch { scrut, cases } => {
                        let (sname, sty) = lookup_env(env, *scrut)?;
                        let scrut_expr = coerce_as64(sname, sty);
                        writeln!(s, "{}match {} with", indent, scrut_expr).unwrap();
                        for (k, tgt, args) in cases {
                            let call = fmt_monadic_fuel_call(
                                fn_name,
                                *tgt,
                                args,
                                &ir.blocks[*tgt].params,
                                env,
                                plan.pass_sym,
                                plan.pass_alloca,
                            )?;
                            writeln!(s, "{}| 0x{:x}#64 => {}", indent, k, call).unwrap();
                        }
                        writeln!(s, "{}| _ => MProg.fail", indent).unwrap();
                        Ok(())
                    }
                    Term::TailCall { sym_id, args } => {
                        let arg_vals = fmt_val_args(args, env)?;
                        writeln!(s, "{}MProg.tailCall {} {}", indent, sym_id, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::CallNoRet { sym, args } => {
                        let arg_vals = fmt_val_args(args, env)?;
                        writeln!(s, "{}MProg.callNoRet {} {}", indent, sym, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::TailCallIndirect { target, args, .. } => {
                        let (tname, tty) = lookup_env(env, *target)?;
                        let tgt_expr = coerce_as64(tname, tty);
                        let arg_vals = fmt_val_args(args, env)?;
                        writeln!(
                            s,
                            "{}MProg.tailCallIndirect {} {}",
                            indent, tgt_expr, arg_vals
                        )
                        .unwrap();
                        Ok(())
                    }
                    Term::Unreachable => {
                        writeln!(s, "{}MProg.fail", indent).unwrap();
                        Ok(())
                    }
                },
            )?;
            writeln!(s).unwrap();
            writeln!(
                s,
                "abbrev {}MonadicFuelBlk{}_zero := @{}MonadicFuelBlk{}.eq_1\nabbrev {}MonadicFuelBlk{}_succ := @{}MonadicFuelBlk{}.eq_2\n",
                fn_name, bi, fn_name, bi, fn_name, bi, fn_name, bi
            )
            .unwrap();

            // Standalone `<fn>MonadicFuelBlk<i>_eq`.
            let mut thm_binders = vec![
                "(symAddr : SymId → BitVec 64)".to_string(),
                "(allocaBase : AllocaId → BitVec 64)".to_string(),
                "(fuel : Nat)".to_string(),
            ];
            let mut call_args = Vec::new();
            if plan.pass_sym {
                call_args.push("symAddr".to_string());
            }
            if plan.pass_alloca {
                call_args.push("allocaBase".to_string());
            }
            call_args.push("fuel".to_string());
            let mut init_env = Vec::with_capacity(p);
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                call_args.push(pname.clone());
                init_env.push((pname, ty));
            }
            let args_list = fmt_val_list(&blk.params, "p");
            writeln!(
                s,
                "theorem {}MonadicFuelBlk{}_eq {} :",
                fn_name,
                bi,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    evalMonadicFuel {}IR symAddr allocaBase fuel {} {} =",
                fn_name, bi, args_list
            )
            .unwrap();
            writeln!(
                s,
                "      {}MonadicFuelBlk{} {} := by",
                fn_name,
                bi,
                call_args.join(" ")
            )
            .unwrap();
            writeln!(s, "  cases fuel with").unwrap();
            writeln!(s, "  | zero => rfl").unwrap();
            writeln!(s, "  | succ fuel =>").unwrap();

            let mut lines = vec![
                format!(
                    "rw [evalMonadicFuel_succ_blk (blk := {}_ir_{}) rfl, {}MonadicFuelBlk{}.eq_2]",
                    fn_name, bi, fn_name, bi
                ),
                format!("delta {}_ir_{}", fn_name, bi),
            ];
            if block_has_mprog_effect(blk) {
                lines.push(MPROG_EFFECT_PRENORM_DSIMP.to_string());
            }
            let fmt_succ_eq = |tgt: usize| -> String {
                let nparams = ir.blocks[tgt].params.len();
                let mut parts = vec![
                    format!("{}MonadicFuelBlk{}_eq", fn_name, tgt),
                    "symAddr".to_string(),
                    "allocaBase".to_string(),
                    "fuel".to_string(),
                ];
                for _ in 0..nparams {
                    parts.push("_".to_string());
                }
                parts.join(" ")
            };
            emit_monadic_tv_tactics(
                &mut lines,
                fn_name,
                bi,
                blk,
                &live,
                &init_env,
                plan.pass_sym,
                plan.pass_alloca,
                fmt_succ_eq,
                |t, f| (fmt_succ_eq(t), fmt_succ_eq(f)),
                fmt_succ_eq,
            )?;
            for line in &lines {
                writeln!(s, "    {}", line).unwrap();
            }
            writeln!(s).unwrap();
            continue;
        }

        // Cyclic SCC:
        // 1. Standalone non-mutual CPS `<fn>MonadicBlk<i>Step` and `<fn>MonadicBlk<i>Step_eq`.
        let scc_set: BTreeSet<usize> = scc.iter().copied().collect();
        for &bi in scc {
            let blk_code = emit_monadic_shard_block(fn_name, ir, bi, plan, sharded)?;
            if sharded {
                shard_blks.insert(bi, blk_code);
            } else {
                s.push_str(&blk_code);
            }
        }

        // 2. Flat record `Nat.rec` SCC dispatcher (avoids Lean `mutual`/`brecOn` blowup).
        let scc_fns_name = format!("{}MonadicScc{}Fns", fn_name, cyclic_scc_idx);
        let scc_run_name = format!("{}MonadicScc{}Run", fn_name, cyclic_scc_idx);
        let mut ctx_binders = Vec::new();
        let mut ctx_args = Vec::new();
        if plan.pass_sym {
            ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            ctx_args.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            ctx_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
            ctx_args.push("allocaBase".to_string());
        }

        writeln!(s, "structure {} where", scc_fns_name).unwrap();
        for &bi in scc {
            writeln!(
                s,
                "  blk{} : {}",
                bi,
                fmt_monadic_cont_ty(&ir.blocks[bi].params)
            )
            .unwrap();
        }
        writeln!(s).unwrap();

        let scc_any_uses_sym = plan.pass_sym
            && scc.iter().any(|&bi| {
                let blk = &ir.blocks[bi];
                let live = compute_monadic_block_liveness(blk);
                block_uses_sym_directly(blk, &live)
                    || block_has_call(blk)
                    || match &blk.term {
                        Term::Jump { target, .. } => !scc_set.contains(target),
                        Term::CondBr { t_bid, f_bid, .. } => {
                            !scc_set.contains(t_bid) || !scc_set.contains(f_bid)
                        }
                        Term::Switch { cases, .. } => {
                            cases.iter().any(|&(_, tgt, _)| !scc_set.contains(&tgt))
                        }
                        _ => false,
                    }
            });
        let scc_any_uses_alloca = plan.pass_alloca
            && scc.iter().any(|&bi| {
                let blk = &ir.blocks[bi];
                let live = compute_monadic_block_liveness(blk);
                block_uses_alloca_directly(blk, &live)
                    || block_has_call(blk)
                    || match &blk.term {
                        Term::Jump { target, .. } => !scc_set.contains(target),
                        Term::CondBr { t_bid, f_bid, .. } => {
                            !scc_set.contains(t_bid) || !scc_set.contains(f_bid)
                        }
                        Term::Switch { cases, .. } => {
                            cases.iter().any(|&(_, tgt, _)| !scc_set.contains(&tgt))
                        }
                        _ => false,
                    }
            });
        let scc_any_uses_fuel = scc.iter().any(|&bi| {
            let blk = &ir.blocks[bi];
            block_has_call(blk)
                || match &blk.term {
                    Term::Jump { target, .. } => !scc_set.contains(target),
                    Term::CondBr { t_bid, f_bid, .. } => {
                        !scc_set.contains(t_bid) || !scc_set.contains(f_bid)
                    }
                    Term::Switch { cases, .. } => {
                        cases.iter().any(|&(_, tgt, _)| !scc_set.contains(&tgt))
                    }
                    _ => false,
                }
        });

        let mut run_ctx_binders = Vec::new();
        if plan.pass_sym {
            run_ctx_binders.push(format!(
                "({} : SymId → BitVec 64)",
                if scc_any_uses_sym {
                    "symAddr"
                } else {
                    "_symAddr"
                }
            ));
        }
        if plan.pass_alloca {
            run_ctx_binders.push(format!(
                "({} : AllocaId → BitVec 64)",
                if scc_any_uses_alloca {
                    "allocaBase"
                } else {
                    "_allocaBase"
                }
            ));
        }
        if run_ctx_binders.is_empty() {
            writeln!(s, "@[expose] def {} : Nat → {}", scc_run_name, scc_fns_name).unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {} {} : Nat → {}",
                scc_run_name,
                run_ctx_binders.join(" "),
                scc_fns_name
            )
            .unwrap();
        }
        writeln!(s, "  | 0 => {{").unwrap();
        for &bi in scc {
            let p = ir.blocks[bi].params.len();
            let fun_prefix = if p == 0 {
                String::new()
            } else {
                format!("fun {} => ", vec!["_"; p].join(" "))
            };
            writeln!(s, "      blk{} := {}.fail", bi, fun_prefix).unwrap();
        }
        writeln!(s, "    }}").unwrap();

        let rec_call = if ctx_args.is_empty() {
            format!("{} fuel", scc_run_name)
        } else {
            format!("{} {} fuel", scc_run_name, ctx_args.join(" "))
        };
        let fuel_pat = if scc_any_uses_fuel {
            "fuel + 1"
        } else {
            "fuel + 1"
        };
        let _ = fuel_pat;
        writeln!(s, "  | fuel + 1 =>").unwrap();
        writeln!(s, "    let prev := {}", rec_call).unwrap();
        writeln!(s, "    {{").unwrap();
        let fmt_scc_cont = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("prev.blk{}", tgt)
            } else {
                let mut parts = vec![format!("{}MonadicFuelBlk{}", fn_name, tgt)];
                if plan.pass_sym {
                    parts.push("symAddr".to_string());
                }
                if plan.pass_alloca {
                    parts.push("allocaBase".to_string());
                }
                parts.push("fuel".to_string());
                format!("({})", parts.join(" "))
            }
        };
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let live = compute_monadic_block_liveness(blk);
            let blk_has_call = block_has_call(blk);
            let step_needs_sym =
                block_uses_sym_directly(blk, &live) || (blk_has_call && plan.pass_sym);
            let step_needs_alloca =
                block_uses_alloca_directly(blk, &live) || (blk_has_call && plan.pass_alloca);
            let mut parts = vec![format!("{}MonadicBlk{}Step", fn_name, bi)];
            if sharded && blk_has_call {
                parts.push(format!("{}IR", fn_name));
            }
            if step_needs_sym {
                parts.push("symAddr".to_string());
            }
            if step_needs_alloca {
                parts.push("allocaBase".to_string());
            }
            if blk_has_call {
                parts.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => parts.push(fmt_scc_cont(*target)),
                Term::CondBr { t_bid, f_bid, .. } => {
                    parts.push(fmt_scc_cont(*t_bid));
                    parts.push(fmt_scc_cont(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        parts.push(fmt_scc_cont(tgt));
                    }
                }
                _ => unreachable!(),
            }
            writeln!(s, "      blk{} := {}", bi, parts.join(" ")).unwrap();
        }
        writeln!(s, "    }}\n").unwrap();

        // Expose `@[expose] def <fn>MonadicFuelBlk<i>` wrappers.
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut blk_binders = ctx_binders.clone();
            blk_binders.push("(fuel : Nat)".to_string());
            let mut p_args = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                blk_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                p_args.push(pname);
            }
            let run_app = if ctx_args.is_empty() {
                format!("({} fuel).blk{}", scc_run_name, bi)
            } else {
                format!("({} {} fuel).blk{}", scc_run_name, ctx_args.join(" "), bi)
            };
            writeln!(
                s,
                "@[expose] def {}MonadicFuelBlk{} {} : MProg (List Val) :=",
                fn_name,
                bi,
                blk_binders.join(" ")
            )
            .unwrap();
            if p_args.is_empty() {
                writeln!(s, "  {}\n", run_app).unwrap();
            } else {
                writeln!(s, "  {} {}\n", run_app, p_args.join(" ")).unwrap();
            }
        }

        // Emit `_zero` and `_succ` unfolding lemmas/abbrevs after all SCC block wrappers are declared.
        let ctx_args_prefix = if ctx_args.is_empty() {
            String::new()
        } else {
            format!("{} ", ctx_args.join(" "))
        };
        let fmt_scc_fuel_cont = |tgt: usize| -> String {
            let mut parts = vec![format!("{}MonadicFuelBlk{}", fn_name, tgt)];
            if plan.pass_sym {
                parts.push("symAddr".to_string());
            }
            if plan.pass_alloca {
                parts.push("allocaBase".to_string());
            }
            parts.push("fuel".to_string());
            format!("({})", parts.join(" "))
        };
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let live = compute_monadic_block_liveness(blk);
            let blk_has_call = block_has_call(blk);
            let step_needs_sym =
                block_uses_sym_directly(blk, &live) || (blk_has_call && plan.pass_sym);
            let step_needs_alloca =
                block_uses_alloca_directly(blk, &live) || (blk_has_call && plan.pass_alloca);
            let mut eq1_binders: Vec<String> = ctx_binders.clone();
            let mut eq2_binders: Vec<String> = ctx_binders.clone();
            eq2_binders.push("(fuel : Nat)".to_string());
            let mut lhs_args: Vec<String> = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                let binder = format!("({} : {})", pname, lean_ty(ty));
                eq1_binders.push(binder.clone());
                eq2_binders.push(binder);
                lhs_args.push(pname);
            }
            let lhs_tail = if lhs_args.is_empty() {
                String::new()
            } else {
                format!(" {}", lhs_args.join(" "))
            };
            let eq1_binders_str = if eq1_binders.is_empty() {
                String::new()
            } else {
                format!(" {}", eq1_binders.join(" "))
            };
            let mut step_args: Vec<String> = Vec::new();
            if sharded && blk_has_call {
                step_args.push(format!("{}IR", fn_name));
            }
            if step_needs_sym {
                step_args.push("symAddr".to_string());
            }
            if step_needs_alloca {
                step_args.push("allocaBase".to_string());
            }
            if blk_has_call {
                step_args.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => step_args.push(fmt_scc_fuel_cont(*target)),
                Term::CondBr { t_bid, f_bid, .. } => {
                    step_args.push(fmt_scc_fuel_cont(*t_bid));
                    step_args.push(fmt_scc_fuel_cont(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        step_args.push(fmt_scc_fuel_cont(tgt));
                    }
                }
                _ => unreachable!(),
            }
            let step_args_str = step_args.join(" ");
            writeln!(
                s,
                "theorem {}MonadicFuelBlk{}_zero{} :\n    {}MonadicFuelBlk{} {}0{} = .fail := rfl",
                fn_name, bi, eq1_binders_str, fn_name, bi, ctx_args_prefix, lhs_tail
            )
            .unwrap();
            writeln!(
                s,
                "theorem {}MonadicFuelBlk{}_step {} :\n    {}MonadicFuelBlk{} {}(fuel + 1){} = {}MonadicBlk{}Step {}{} := rfl",
                fn_name,
                bi,
                eq2_binders.join(" "),
                fn_name,
                bi,
                ctx_args_prefix,
                lhs_tail,
                fn_name,
                bi,
                step_args_str,
                lhs_tail
            )
            .unwrap();
            writeln!(
                s,
                "abbrev {}MonadicFuelBlk{}_succ {} :=\n    Eq.trans (rfl : {}MonadicFuelBlk{} {}(fuel + 1){} = {}MonadicBlk{}Step {}{}) ({}MonadicBlk{}Step.eq_1 {}{})",
                fn_name,
                bi,
                eq2_binders.join(" "),
                fn_name,
                bi,
                ctx_args_prefix,
                lhs_tail,
                fn_name,
                bi,
                step_args_str,
                lhs_tail,
                fn_name,
                bi,
                step_args_str,
                lhs_tail
            )
            .unwrap();
        }
        writeln!(s).unwrap();

        // Single `induction fuel` theorem for the entire SCC.
        let scc_eq_name = format!("{}MonadicScc{}_eq", fn_name, cyclic_scc_idx);
        let run_app_base = if ctx_args.is_empty() {
            format!("{} fuel", scc_run_name)
        } else {
            format!("{} {} fuel", scc_run_name, ctx_args.join(" "))
        };
        let mut conj_props = Vec::with_capacity(scc.len());
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut forall_binders = Vec::with_capacity(blk.params.len());
            let mut p_args = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                forall_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                p_args.push(pname);
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let rhs = if p_args.is_empty() {
                format!("({}).blk{}", run_app_base, bi)
            } else {
                format!("({}).blk{} {}", run_app_base, bi, p_args.join(" "))
            };
            let eq_prop = format!(
                "(evalMonadicFuel {}IR symAddr allocaBase fuel {} {} = {})",
                fn_name, bi, args_list, rhs
            );
            if forall_binders.is_empty() {
                conj_props.push(eq_prop);
            } else {
                conj_props.push(format!("(∀ {}, {})", forall_binders.join(" "), eq_prop));
            }
        }

        writeln!(
            s,
            "private theorem {} (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) :",
            scc_eq_name
        )
        .unwrap();
        writeln!(s, "    {} := by", conj_props.join(" ∧\n    ")).unwrap();
        writeln!(s, "  induction fuel with").unwrap();
        writeln!(s, "  | zero =>").unwrap();
        let zero_proof = |bi: usize| -> String {
            let n = ir.blocks[bi].params.len();
            if n == 0 {
                "rfl".to_string()
            } else {
                format!("fun {} => rfl", vec!["_"; n].join(" "))
            }
        };
        if scc.len() == 1 {
            writeln!(s, "    exact {}", zero_proof(scc[0])).unwrap();
        } else {
            let mut term = zero_proof(*scc.last().unwrap());
            for &bi in scc[..scc.len() - 1].iter().rev() {
                term = format!("⟨{}, {}⟩", zero_proof(bi), term);
            }
            writeln!(s, "    exact {}", term).unwrap();
        }

        writeln!(s, "  | succ fuel ih =>").unwrap();
        if scc.len() == 1 {
            writeln!(s, "    have ih_{} := ih", scc[0]).unwrap();
        } else {
            let names: Vec<String> = scc.iter().map(|bi| format!("ih_{}", bi)).collect();
            writeln!(s, "    rcases ih with ⟨{}⟩", names.join(", ")).unwrap();
        }
        let fmt_ih_arg = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("ih_{}", tgt)
            } else {
                let n = ir.blocks[tgt].params.len();
                let mut q_names = Vec::with_capacity(n);
                for qi in 0..n {
                    q_names.push(format!("q{}", qi));
                }
                if q_names.is_empty() {
                    format!(
                        "({}MonadicFuelBlk{}_eq symAddr allocaBase fuel)",
                        fn_name, tgt
                    )
                } else {
                    format!(
                        "(fun {} => {}MonadicFuelBlk{}_eq symAddr allocaBase fuel {})",
                        q_names.join(" "),
                        fn_name,
                        tgt,
                        q_names.join(" ")
                    )
                }
            }
        };
        let fmt_step_eq_app = |bi: usize| -> String {
            let blk = &ir.blocks[bi];
            let n = blk.params.len();
            let mut p_names = Vec::with_capacity(n);
            for pi in 0..n {
                p_names.push(format!("p{}", pi));
            }
            let mut parts = vec![format!("{}MonadicBlk{}Step_eq", fn_name, bi)];
            if sharded {
                parts.push(format!("{}IR", fn_name));
                parts.push("rfl".to_string());
            }
            parts.push("symAddr".to_string());
            parts.push("allocaBase".to_string());
            parts.push("fuel".to_string());
            match &blk.term {
                Term::Jump { target, .. } => {
                    parts.push("_".to_string());
                    parts.push(fmt_ih_arg(*target));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    parts.push("_".to_string());
                    parts.push(fmt_ih_arg(*t_bid));
                    parts.push("_".to_string());
                    parts.push(fmt_ih_arg(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        parts.push("_".to_string());
                        parts.push(fmt_ih_arg(tgt));
                    }
                }
                _ => unreachable!(),
            }
            parts.extend(p_names.iter().cloned());
            if p_names.is_empty() {
                parts.join(" ")
            } else {
                format!("fun {} => {}", p_names.join(" "), parts.join(" "))
            }
        };
        if scc.len() == 1 {
            writeln!(s, "    exact {}", fmt_step_eq_app(scc[0])).unwrap();
        } else {
            let mut term = fmt_step_eq_app(*scc.last().unwrap());
            for &bi in scc[..scc.len() - 1].iter().rev() {
                term = format!("⟨{}, {}⟩", fmt_step_eq_app(bi), term);
            }
            writeln!(s, "    exact {}", term).unwrap();
        }
        writeln!(s).unwrap();

        // Project individual `theorem <fn>MonadicFuelBlk<i>_eq`.
        for (idx_in_scc, &bi) in scc.iter().enumerate() {
            let blk = &ir.blocks[bi];
            let mut thm_binders = vec![
                "(symAddr : SymId → BitVec 64)".to_string(),
                "(allocaBase : AllocaId → BitVec 64)".to_string(),
                "(fuel : Nat)".to_string(),
            ];
            let mut call_args = ctx_args.clone();
            call_args.push("fuel".to_string());
            let mut p_args = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                call_args.push(pname.clone());
                p_args.push(pname);
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let mut proj = format!("({} symAddr allocaBase fuel)", scc_eq_name);
            if scc.len() > 1 {
                for _ in 0..idx_in_scc {
                    proj = format!("{}.2", proj);
                }
                if idx_in_scc + 1 < scc.len() {
                    proj = format!("{}.1", proj);
                }
            }
            writeln!(
                s,
                "theorem {}MonadicFuelBlk{}_eq {} :",
                fn_name,
                bi,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    evalMonadicFuel {}IR symAddr allocaBase fuel {} {} =",
                fn_name, bi, args_list
            )
            .unwrap();
            writeln!(
                s,
                "      {}MonadicFuelBlk{} {} :=",
                fn_name,
                bi,
                call_args.join(" ")
            )
            .unwrap();
            if p_args.is_empty() {
                writeln!(s, "  {}\n", proj).unwrap();
            } else {
                writeln!(s, "  {} {}\n", proj, p_args.join(" ")).unwrap();
            }
        }

        cyclic_scc_idx += 1;
    }

    // Top-level `<fn>MonadicFuel` and `<fn>MonadicFuel_eq` with DWARF parameter names.
    let param_names = resolve_monadic_param_names(hints, ir.params.len());
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if plan.pass_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_call_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        top_call_args.push("allocaBase".to_string());
    }
    top_binders.push("(fuel : Nat)".to_string());
    top_call_args.push("fuel".to_string());
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname.clone());
    }

    writeln!(
        s,
        "@[expose] def {}MonadicFuel {} : MProg (List Val) :=",
        fn_name,
        top_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "  {}MonadicFuelBlk{} {}\n",
        fn_name,
        ir.entry,
        top_call_args.join(" ")
    )
    .unwrap();

    let mut top_eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(allocaBase : AllocaId → BitVec 64)".to_string(),
        "(fuel : Nat)".to_string(),
    ];
    let mut top_entry_vals = Vec::with_capacity(ir.params.len());
    let mut blk_eq_pass = vec![
        "symAddr".to_string(),
        "allocaBase".to_string(),
        "fuel".to_string(),
    ];
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        top_eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_entry_vals.push(fmt_val_ctor(ty, aname));
        blk_eq_pass.push(aname.clone());
    }
    writeln!(
        s,
        "theorem {}MonadicFuel_eq {} :",
        fn_name,
        top_eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    evalMonadicFuel {}IR symAddr allocaBase fuel {} [{}] =",
        fn_name,
        ir.entry,
        top_entry_vals.join(", ")
    )
    .unwrap();
    writeln!(
        s,
        "      {}MonadicFuel {} :=",
        fn_name,
        top_call_args.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "  {}MonadicFuelBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        blk_eq_pass.join(" ")
    )
    .unwrap();

    // If the CFG is acyclic (only fuel-indexed due to a call-before-branch), also expose the
    // non-fuel `<fn>Monadic` + `<fn>MonadicMaxFuel` + `<fn>Monadic_eq` entry points.
    if !plan.is_cyclic {
        let mut height = vec![0usize; ir.blocks.len()];
        for &bi in &plan.rev_topo {
            height[bi] = match &ir.blocks[bi].term {
                Term::Ret(_)
                | Term::TailCall { .. }
                | Term::CallNoRet { .. }
                | Term::TailCallIndirect { .. }
                | Term::Unreachable => 1,
                Term::Jump { target, .. } => 1 + height[*target],
                Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
                Term::Switch { cases, .. } => {
                    1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
                }
            };
        }
        let entry_height = height[ir.entry];
        writeln!(
            s,
            "@[expose] def {}MonadicMaxFuel : Nat := {}\n",
            fn_name, entry_height
        )
        .unwrap();

        let mut nf_binders = Vec::new();
        let mut nf_fuel_args = Vec::new();
        let mut nf_self_args = Vec::new();
        if plan.pass_sym {
            nf_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            nf_fuel_args.push("symAddr".to_string());
            nf_self_args.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            nf_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
            nf_fuel_args.push("allocaBase".to_string());
            nf_self_args.push("allocaBase".to_string());
        }
        nf_fuel_args.push(format!("{}MonadicMaxFuel", fn_name));
        for (ai, &ty) in ir.params.iter().enumerate() {
            let aname = &param_names[ai];
            nf_binders.push(format!("({} : {})", aname, lean_ty(ty)));
            nf_fuel_args.push(aname.clone());
            nf_self_args.push(aname.clone());
        }
        if nf_binders.is_empty() {
            writeln!(s, "@[expose] def {}Monadic : MProg (List Val) :=", fn_name).unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}Monadic {} : MProg (List Val) :=",
                fn_name,
                nf_binders.join(" ")
            )
            .unwrap();
        }
        writeln!(
            s,
            "  {}MonadicFuel {}\n",
            fn_name,
            nf_fuel_args.join(" ")
        )
        .unwrap();

        let mut nf_eq_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            "(allocaBase : AllocaId → BitVec 64)".to_string(),
        ];
        let mut nf_eq_pass = vec![
            "symAddr".to_string(),
            "allocaBase".to_string(),
            format!("{}MonadicMaxFuel", fn_name),
        ];
        for (ai, &ty) in ir.params.iter().enumerate() {
            let aname = &param_names[ai];
            nf_eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
            nf_eq_pass.push(aname.clone());
        }
        let nf_rhs = if nf_self_args.is_empty() {
            format!("{}Monadic", fn_name)
        } else {
            format!("{}Monadic {}", fn_name, nf_self_args.join(" "))
        };
        writeln!(
            s,
            "theorem {}Monadic_eq {} :",
            fn_name,
            nf_eq_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalMonadicFuel {}IR symAddr allocaBase {}MonadicMaxFuel {} [{}] =",
            fn_name,
            fn_name,
            ir.entry,
            top_entry_vals.join(", ")
        )
        .unwrap();
        writeln!(s, "      {} :=", nf_rhs).unwrap();
        writeln!(
            s,
            "  {}MonadicFuel_eq {}\n",
            fn_name,
            nf_eq_pass.join(" ")
        )
        .unwrap();
    }

    Ok((s, shard_blks))
}

/// Validate `ir` and emit the complete `--emit-monadic` Lean 4 section (unsharded).
pub fn emit_monadic_section(
    fn_name: &str,
    ir: &IrFn,
    hints: &DwarfHints,
) -> Result<MonadicEmitOutput> {
    emit_monadic_section_with_sharding(fn_name, ir, hints, false)
}

/// Validate `ir` and emit `--emit-monadic` Lean 4 declarations, optionally distributing per-block
/// CPS `<fn>MonadicBlk<i>Step` + `<fn>MonadicBlk<i>Step_eq` into `shard_blks` for `--shards > 1`.
pub fn emit_monadic_section_with_sharding(
    fn_name: &str,
    ir: &IrFn,
    hints: &DwarfHints,
    sharded: bool,
) -> Result<MonadicEmitOutput> {
    let plan = validate_monadic_ir(ir)?;
    let (code, shard_blks) = if plan.needs_fuel {
        emit_fuel_monadic_section(fn_name, ir, &plan, hints, sharded)?
    } else if sharded {
        emit_acyclic_monadic_sharded_section(fn_name, ir, &plan, hints)?
    } else {
        (emit_acyclic_monadic_section(fn_name, ir, &plan, hints)?, BTreeMap::new())
    };
    Ok(MonadicEmitOutput {
        import_module: "ProofLib.VDec.Extract.MonadicBridge",
        code,
        shard_blks,
        #[cfg(test)]
        plan,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::MemWidth;
    use crate::lift::Cond;

    #[test]
    fn validates_and_emits_acyclic_escaped_alloca_only() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 2,
                    },
                    Op::Pure(PureOp::AllocaAddr(0, 8), vec![]),
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 2,
                    },
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 1,
                    },
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 1,
                    },
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec!["first".to_string(), "second".to_string()];

        let out = emit_monadic_section("allocaSum", &ir, &hints).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.MonadicBridge");
        assert!(out.plan.uses_alloca);
        assert!(!out.plan.uses_sym);
        assert!(out.plan.is_call_free());
        assert!(!out.plan.needs_fuel);
        assert!(out.code.contains("def allocaSumMonadicBlk0 (allocaBase : AllocaId → BitVec 64)"));
        assert!(out.code.contains("def allocaSumMonadic (allocaBase : AllocaId → BitVec 64) (first : BitVec 64) (second : BitVec 64)"));
        assert!(out.code.contains("allocaBase 0 + BitVec.ofInt 64 0"));
        assert!(out.code.contains("MProg.store"));
        assert!(out.code.contains("MProg.load"));
        assert!(out.code.contains("theorem allocaSumMonadic_eq"));
    }

    #[test]
    fn validates_and_emits_escaped_alloca_with_direct_call() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 1,
                    },
                    Op::Call {
                        sym: 0,
                        args: vec![0, 1],
                        ret_count: 1,
                vret_count: 0,
                    },
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 1,
                    },
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };

        let out = emit_monadic_section("callWithBuf", &ir, &DwarfHints::default()).unwrap();
        assert!(out.plan.uses_alloca);
        assert!(out.plan.has_call);
        assert!(!out.plan.needs_fuel);
        assert!(out.code.contains("MProg.doCall 0 [.i64 v1, .i64 p0] 1"));
        assert!(out.code.contains("match rv2 with"));
        assert!(out.code.contains("| [.i64 v2] => do"));
        assert!(out.code.contains("evalMonadicOps_call_step, MProg.call_bind"));
        assert!(out.code.contains("theorem callWithBufMonadic_eq"));
    }

    #[test]
    fn validates_and_emits_cyclic_loop_with_call_and_tail_call() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![8],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Call {
                            sym: 0,
                            args: vec![0, 1],
                            ret_count: 1,
                vret_count: 0,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::TailCall {
                        sym_id: 1,
                        args: vec![0],
                    },
                },
            ],
        };

        let out = emit_monadic_section("loopCaller", &ir, &DwarfHints::default()).unwrap();
        assert!(out.plan.is_cyclic);
        assert!(out.plan.has_call);
        assert!(out.plan.has_tail_call);
        assert!(out.plan.needs_fuel);
        assert!(out.code.contains("def loopCallerMonadicFuelBlk0"));
        assert!(out.code.contains("def loopCallerMonadicFuel"));
        assert!(out.code.contains("MProg.tailCall 1 [.i64 p0]"));
        assert!(out.code.contains("theorem loopCallerMonadicFuel_eq"));
    }

    #[test]
    fn accepts_and_emits_undef64() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Undef64,
                    Op::Undef64,
                    Op::Pure(PureOp::Add64, vec![2, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let out = emit_monadic_section("withUndef", &ir, &DwarfHints::default()).unwrap();
        assert!(out.plan.has_undef64);
        assert!(out.plan.is_call_free());
        assert!(!out.plan.is_pure_mprog_eligible());
        assert!(out.code.contains("let _ ← MProg.undef64M"));
        assert!(out.code.contains("let v2 ← MProg.undef64M"));
        assert!(out.code.contains("rw [evalMonadicOps_undef64_step, MProg.undef64_bind]"));
        assert!(out.code.contains("refine congrArg MProg.undef64 (funext fun _ => ?_)"));
        assert!(out.code.contains("refine congrArg MProg.undef64 (funext fun v2 => ?_)"));
        assert!(out.code.contains("theorem withUndefMonadic_eq"));
    }

    #[test]
    fn validates_and_emits_arg_count_7_and_8() {
        for argc in [7usize, 8usize] {
            let params = vec![ParamTy::I64; argc];
            let mut ops = Vec::new();
            // Sum all args: v_argc = p0 + p1, then accumulate p2..p{argc-1}.
            ops.push(Op::Pure(PureOp::Add64, vec![argc - 1, argc - 2]));
            for k in 2..argc {
                let prev_acc = 0; // newest value in env
                let next_arg = (ops.len()) + (argc - 1 - k);
                ops.push(Op::Pure(PureOp::Add64, vec![prev_acc, next_arg]));
            }
            let ir = IrFn {
                entry: 0,
                params: params.clone(),
                ret_tys: vec![ParamTy::I64],
                allocas: vec![],
                blocks: vec![BasicBlock {
                    id: 0,
                    params,
                    ops,
                    term: Term::Ret(vec![0]),
                }],
            };
            let mut hints = DwarfHints::default();
            hints.param_names = (0..argc).map(|i| format!("arg_{}", i)).collect();
            let fn_name = format!("sum{}", argc);
            let out = emit_monadic_section(&fn_name, &ir, &hints).unwrap();
            assert!(out.code.contains(&format!("def {}Monadic ", fn_name)));
            assert!(out.code.contains(&format!("(arg_{} : BitVec 64)", argc - 1)));
            assert!(out.code.contains(&format!("theorem {}Monadic_eq", fn_name)));
        }
    }

    #[test]
    fn emits_sharded_monadic_acyclic_and_cyclic() {
        // Acyclic 2-block function with escaped alloca
        let acyclic = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![8],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 0,
                            val: 1,
                        },
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    }],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let out_ac =
            emit_monadic_section_with_sharding("shardAc", &acyclic, &DwarfHints::default(), true)
                .unwrap();
        assert_eq!(out_ac.shard_blks.len(), 2);
        assert!(out_ac.shard_blks[&0].contains("def shardAcMonadicBlk0Step"));
        assert!(out_ac.shard_blks[&0].contains("theorem shardAcMonadicBlk0Step_eq (irFn : IRFn)"));
        assert!(out_ac.shard_blks[&1].contains("def shardAcMonadicBlk1Step"));
        assert!(out_ac.code.contains("shardAcMonadicBlk0Step allocaBase (shardAcMonadicBlk1 allocaBase) p0"));
        assert!(out_ac.code.contains("shardAcMonadicBlk0Step_eq shardAcIR rfl"));
        assert!(!out_ac.code.contains("evalMonadicOps_load_step"));

        // Cyclic 2-block function with call + exit block
        let cyclic = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![8],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Call {
                            sym: 0,
                            args: vec![0, 1],
                            ret_count: 1,
                vret_count: 0,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let out_cy =
            emit_monadic_section_with_sharding("shardCy", &cyclic, &DwarfHints::default(), true)
                .unwrap();
        assert_eq!(out_cy.shard_blks.len(), 2);
        assert!(out_cy.shard_blks[&0].contains("def shardCyMonadicBlk0Step (irFn : IRFn)"));
        assert!(out_cy.shard_blks[&0].contains("theorem shardCyMonadicBlk0Step_eq (irFn : IRFn)"));
        assert!(out_cy.shard_blks[&1].contains("def shardCyMonadicBlk1Step"));
        assert!(out_cy.code.contains("shardCyMonadicBlk0Step shardCyIR"));
        assert!(out_cy.code.contains("shardCyMonadicBlk0Step_eq shardCyIR rfl"));
        assert!(!out_cy.code.contains("evalMonadicOps_call_step"));
    }

    #[test]
    fn monadic_scc_zero_param_exit_parens_unreachable_no_stray_rfl_and_zero_succ_abbrevs() {
        // Block 0 (cyclic SCC): void call at end of block ops (empty rem_ops), branches to self
        // or to 0-param non-SCC block 1 (`Term::Unreachable`).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![0],
                        ret_count: 0,
                vret_count: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![],
                    ops: vec![],
                    term: Term::Unreachable,
                },
            ],
        };

        for sharded in [false, true] {
            let out =
                emit_monadic_section_with_sharding("myFn", &ir, &DwarfHints::default(), sharded)
                    .unwrap();
            let all_code: String = std::iter::once(out.code.as_str())
                .chain(out.shard_blks.values().map(String::as_str))
                .collect::<Vec<_>>()
                .join("\n");

            // 1. 0-param non-SCC block called from SCC must be parenthesized as a single hcont arg.
            assert!(
                out.code.contains("(myFnMonadicFuelBlk1_eq symAddr allocaBase fuel)"),
                "expected parenthesized 0-param non-SCC hcont (sharded={}):\n{}",
                sharded,
                out.code
            );

            // 2. Empty-rem void call fallback uses `try rfl` (no stray `; rfl`), and
            //    `Term::Unreachable` omits trailing `rfl` after `rw [evalMonadicOps_nil, MProg.ret_bind]`.
            assert!(
                !all_code.contains("rw [evalMonadicOps_nil, MProg.ret_bind]; rfl"),
                "unexpected stray `; rfl` on empty-rem call fallback (sharded={}):\n{}",
                sharded,
                all_code
            );
            assert!(
                all_code.contains("rw [evalMonadicOps_nil, MProg.ret_bind]; try rfl"),
                "expected `try rfl` on empty-rem call fallback (sharded={}):\n{}",
                sharded,
                all_code
            );
            assert!(
                !all_code.contains("rw [evalMonadicOps_nil, MProg.ret_bind]\n    rfl")
                    && !all_code.contains("rw [evalMonadicOps_nil, MProg.ret_bind]\n  rfl"),
                "unexpected trailing `rfl` on Term::Unreachable (sharded={}):\n{}",
                sharded,
                all_code
            );

            // 3. `_zero` and `_succ` unfolding abbrevs/theorems emitted for both acyclic and SCC blocks.
            assert!(
                out.code.contains("theorem myFnMonadicFuelBlk0_zero"),
                "missing SCC _zero theorem (sharded={}):\n{}",
                sharded,
                out.code
            );
            assert!(
                out.code.contains("theorem myFnMonadicFuelBlk0_step"),
                "missing SCC _step theorem (sharded={}):\n{}",
                sharded,
                out.code
            );
            assert!(
                out.code.contains("abbrev myFnMonadicFuelBlk0_succ"),
                "missing SCC _succ abbrev (sharded={}):\n{}",
                sharded,
                out.code
            );
            assert!(
                out.code.contains("abbrev myFnMonadicFuelBlk1_zero := @myFnMonadicFuelBlk1.eq_1"),
                "missing acyclic _zero abbrev (sharded={}):\n{}",
                sharded,
                out.code
            );
            assert!(
                out.code.contains("abbrev myFnMonadicFuelBlk1_succ := @myFnMonadicFuelBlk1.eq_2"),
                "missing acyclic _succ abbrev (sharded={}):\n{}",
                sharded,
                out.code
            );
        }
    }

    #[test]
    fn store_vec_n_only_block_emits_store_prenorm_guard() {
        let store_op = Op::StoreVecN {
            addr: 2,
            vals: vec![1, 0],
            q: true,
        };
        let acyclic_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::V128, ParamTy::V128],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::V128, ParamTy::V128],
                ops: vec![store_op.clone()],
                term: Term::Ret(vec![]),
            }],
        };
        let cyclic_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::V128, ParamTy::V128],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::V128, ParamTy::V128],
                ops: vec![store_op],
                term: Term::CondBr {
                    cond: Cond::NeZero64(2),
                    t_bid: 0,
                    t_args: vec![2, 1, 0],
                    f_bid: 0,
                    f_args: vec![2, 1, 0],
                },
            }],
        };
        let guard = MPROG_EFFECT_PRENORM_DSIMP;
        for (label, ir) in [("acyclic", &acyclic_ir), ("cyclic", &cyclic_ir)] {
            for sharded in [false, true] {
                let out = emit_monadic_section_with_sharding(
                    "storeVecOnly",
                    ir,
                    &DwarfHints::default(),
                    sharded,
                )
                .unwrap();
                let all_code: String = std::iter::once(out.code.as_str())
                    .chain(out.shard_blks.values().map(String::as_str))
                    .collect::<Vec<_>>()
                    .join("\n");
                assert!(
                    all_code.contains(guard),
                    "expected MProg.store pre-norm guard for Op::StoreVecN-only block ({}, sharded={}):\n{}",
                    label,
                    sharded,
                    all_code
                );
            }
        }
    }

    #[test]
    fn load_q_store_q_block_prenorms_mprog_and_generalizes_word128() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::LoadQ { addr: 1 }, // v2 = load16 [p0]
                    Op::StoreQ { addr: 1, val: 0 }, // store16 [p1] v2
                ],
                term: Term::Ret(vec![]),
            }],
        };
        let out = emit_monadic_section_with_sharding("copyQ128", &ir, &DwarfHints::default(), false)
            .unwrap();
        assert!(
            out.code.contains("MProg.load16") && out.code.contains(MPROG_EFFECT_PRENORM_DSIMP),
            "expected MProg effect pre-normalization with MProg.load16:\n{}",
            out.code
        );
        assert!(
            out.code.contains("generalize Arm64.word128OfBytesLE bs2 0 = v2"),
            "expected `generalize Arm64.word128OfBytesLE` instead of transparent let:\n{}",
            out.code
        );
    }

    #[test]
    fn switch_tv_proof_emits_dsimp_only_before_split() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Switch {
                        scrut: 0,
                        cases: vec![(0, 1, vec![0]), (1, 2, vec![0])],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let out = emit_monadic_section_with_sharding("switchFn", &ir, &DwarfHints::default(), false)
            .unwrap();
        let dsimp_pos = out
            .code
            .find("try dsimp only\n  rw [eq_comm]\n  split")
            .or_else(|| out.code.find("try dsimp only\n    rw [eq_comm]\n    split"))
            .unwrap_or_else(|| {
                panic!(
                    "expected `try dsimp only` immediately before `rw [eq_comm]\\n  split` in Term.switch TV proof:\n{}",
                    out.code
                )
            });
        assert!(dsimp_pos > 0);
    }
}
