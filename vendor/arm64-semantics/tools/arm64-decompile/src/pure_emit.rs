// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Readable shallow Lean 4 pure/read-only and state-passing read-write function emitter
//! (`--emit-pure`) for both acyclic `LowIR` functions (paired with a kernel-checked
//! `extractPure` / `extractState` certificate and O(N) per-block TV theorems) and cyclic
//! `LowIR` functions (fuel-indexed `mutual` block definitions paired with a single
//! `induction fuel` O(N) TV theorem).

use crate::decode::MemWidth;
use crate::emit::{fmt_cond, fmt_int, fmt_mem_width};
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Output of `--emit-pure`: the `VDec.Extract` module to import, top-level Lean code, and
/// optional per-block standalone CPS step defs/proofs that can live in parallel shard modules.
pub struct PureEmitOutput {
    pub import_module: &'static str,
    pub code: String,
    pub shard_blks: BTreeMap<usize, String>,
}

/// Supported return shapes for `--emit-pure`: void (`[]`), single `i64`, or 2-reg `(i64, i64)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RetShape {
    Void,
    SingleI64,
    PairI64,
}

/// Result of validating an `IrFn` for acyclic or cyclic pure/read-only or state-passing extraction.
struct PurePlan {
    /// Block indices in reverse topological order (sinks first, callers last) when acyclic,
    /// or `0..n` in deterministic index order when cyclic.
    rev_topo: Vec<usize>,
    /// True if the CFG contains a cycle (emits fuel-indexed per-SCC defs + per-block TV).
    is_cyclic: bool,
    /// True if any block executes `Op::Load`, `Op::LoadPair64`, or `Op::LoadD`.
    uses_mem: bool,
    /// True if any block executes `PureOp::SymAddr`.
    uses_sym: bool,
    /// True if any block executes `Op::Store` or `Op::StorePair64`.
    has_store: bool,
    /// True if any block terminates with `Term::Unreachable`.
    has_unreachable: bool,
    /// Return signature shape (`[]`, `[I64]`, or `[I64, I64]`).
    ret_shape: RetShape,
}

fn validate_pure_ir(ir: &IrFn) -> Result<PurePlan> {
    if !ir.allocas.is_empty() {
        bail!(
            "--emit-pure requires empty allocas (got {:?})",
            ir.allocas
        );
    }
    let ret_shape = match ir.ret_tys.as_slice() {
        [] => RetShape::Void,
        [ParamTy::I64] => RetShape::SingleI64,
        [ParamTy::I64, ParamTy::I64] => RetShape::PairI64,
        _ => bail!(
            "--emit-pure requires void, single i64, or pair (i64, i64) return value (got {:?})",
            ir.ret_tys
        ),
    };
    let n = ir.blocks.len();
    if n == 0 || ir.entry >= n {
        bail!(
            "--emit-pure: invalid entry block {} for {} blocks",
            ir.entry,
            n
        );
    }
    if ir.blocks[ir.entry].params != ir.params {
        bail!(
            "--emit-pure: entry block params {:?} mismatch function params {:?}",
            ir.blocks[ir.entry].params,
            ir.params
        );
    }

    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_unreachable = false;
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (bi, blk) in ir.blocks.iter().enumerate() {
        let mut env_len = blk.params.len();
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::AllocaAddr(_, _), _) => {
                    bail!(
                        "--emit-pure: block {} contains unsupported op AllocaAddr",
                        bi
                    );
                }
                Op::Pure(p, args) => {
                    for &db in args {
                        if db >= env_len {
                            bail!(
                                "--emit-pure: block {} De Bruijn index {} out of bounds (env len {})",
                                bi,
                                db,
                                env_len
                            );
                        }
                    }
                    if matches!(p, PureOp::SymAddr(_, _)) {
                        uses_sym = true;
                    }
                    env_len += 1;
                }
                Op::Load { addr, .. } => {
                    if *addr >= env_len {
                        bail!(
                            "--emit-pure: block {} load addr index {} out of bounds (env len {})",
                            bi,
                            addr,
                            env_len
                        );
                    }
                    uses_mem = true;
                    env_len += 1;
                }
                Op::LoadPair64 { addr } => {
                    if *addr >= env_len {
                        bail!(
                            "--emit-pure: block {} loadPair64 addr index {} out of bounds (env len {})",
                            bi,
                            addr,
                            env_len
                        );
                    }
                    uses_mem = true;
                    env_len += 2;
                }
                Op::LoadD { addr } => {
                    if *addr >= env_len {
                        bail!(
                            "--emit-pure: block {} loadD addr index {} out of bounds (env len {})",
                            bi,
                            addr,
                            env_len
                        );
                    }
                    uses_mem = true;
                    env_len += 1;
                }
                Op::Store { addr, val, .. } => {
                    if *addr >= env_len {
                        bail!(
                            "--emit-pure: block {} store addr index {} out of bounds (env len {})",
                            bi,
                            addr,
                            env_len
                        );
                    }
                    if *val >= env_len {
                        bail!(
                            "--emit-pure: block {} store val index {} out of bounds (env len {})",
                            bi,
                            val,
                            env_len
                        );
                    }
                    has_store = true;
                }
                Op::StorePair64 { addr, val1, val2 } => {
                    if *addr >= env_len {
                        bail!(
                            "--emit-pure: block {} storePair64 addr index {} out of bounds (env len {})",
                            bi,
                            addr,
                            env_len
                        );
                    }
                    if *val1 >= env_len {
                        bail!(
                            "--emit-pure: block {} storePair64 val1 index {} out of bounds (env len {})",
                            bi,
                            val1,
                            env_len
                        );
                    }
                    if *val2 >= env_len {
                        bail!(
                            "--emit-pure: block {} storePair64 val2 index {} out of bounds (env len {})",
                            bi,
                            val2,
                            env_len
                        );
                    }
                    has_store = true;
                }
                other => {
                    bail!(
                        "--emit-pure: block {} contains unsupported op {:?}",
                        bi,
                        other
                    );
                }
            }
        }

        match &blk.term {
            Term::Ret(vals) => match ret_shape {
                RetShape::Void => {
                    if !vals.is_empty() {
                        bail!(
                            "--emit-pure: block {} void ret expects 0 values (got {})",
                            bi,
                            vals.len()
                        );
                    }
                }
                RetShape::SingleI64 => {
                    if vals.len() != 1 {
                        bail!(
                            "--emit-pure: block {} ret expects 1 value (got {})",
                            bi,
                            vals.len()
                        );
                    }
                    if vals[0] >= env_len {
                        bail!(
                            "--emit-pure: block {} ret index {} out of bounds (env len {})",
                            bi,
                            vals[0],
                            env_len
                        );
                    }
                }
                RetShape::PairI64 => {
                    if vals.len() != 2 {
                        bail!(
                            "--emit-pure: block {} pair ret expects 2 values (got {})",
                            bi,
                            vals.len()
                        );
                    }
                    for (ri, &db) in vals.iter().enumerate() {
                        if db >= env_len {
                            bail!(
                                "--emit-pure: block {} ret[{}] index {} out of bounds (env len {})",
                                bi,
                                ri,
                                db,
                                env_len
                            );
                        }
                    }
                }
            },
            Term::Jump { target, args } => {
                if *target >= n {
                    bail!(
                        "--emit-pure: block {} jump target {} out of bounds",
                        bi,
                        target
                    );
                }
                if args.len() != ir.blocks[*target].params.len() {
                    bail!(
                        "--emit-pure: block {} jump arg count {} mismatches block {} param count {}",
                        bi,
                        args.len(),
                        target,
                        ir.blocks[*target].params.len()
                    );
                }
                for &db in args {
                    if db >= env_len {
                        bail!(
                            "--emit-pure: block {} jump arg index {} out of bounds (env len {})",
                            bi,
                            db,
                            env_len
                        );
                    }
                }
                out_deg[bi] += 1;
                preds[*target].push(bi);
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_db = cond_var_db(cond);
                if cond_db >= env_len {
                    bail!(
                        "--emit-pure: block {} cond index {} out of bounds (env len {})",
                        bi,
                        cond_db,
                        env_len
                    );
                }
                for &(tgt, args) in &[(*t_bid, t_args), (*f_bid, f_args)] {
                    if tgt >= n {
                        bail!(
                            "--emit-pure: block {} branch target {} out of bounds",
                            bi,
                            tgt
                        );
                    }
                    if args.len() != ir.blocks[tgt].params.len() {
                        bail!(
                            "--emit-pure: block {} branch arg count {} mismatches block {} param count {}",
                            bi,
                            args.len(),
                            tgt,
                            ir.blocks[tgt].params.len()
                        );
                    }
                    for &db in args {
                        if db >= env_len {
                            bail!(
                                "--emit-pure: block {} branch arg index {} out of bounds (env len {})",
                                bi,
                                db,
                                env_len
                            );
                        }
                    }
                    out_deg[bi] += 1;
                    preds[tgt].push(bi);
                }
            }
            Term::Switch { scrut, cases } => {
                if *scrut >= env_len {
                    bail!(
                        "--emit-pure: block {} switch scrut index {} out of bounds (env len {})",
                        bi,
                        scrut,
                        env_len
                    );
                }
                let mut seen_tgts = BTreeSet::new();
                for &(_, tgt, ref args) in cases {
                    if tgt >= n {
                        bail!(
                            "--emit-pure: block {} switch target {} out of bounds",
                            bi,
                            tgt
                        );
                    }
                    if args.len() != ir.blocks[tgt].params.len() {
                        bail!(
                            "--emit-pure: block {} switch arg count {} mismatches block {} param count {}",
                            bi,
                            args.len(),
                            tgt,
                            ir.blocks[tgt].params.len()
                        );
                    }
                    for &db in args {
                        if db >= env_len {
                            bail!(
                                "--emit-pure: block {} switch arg index {} out of bounds (env len {})",
                                bi,
                                db,
                                env_len
                            );
                        }
                    }
                    if seen_tgts.insert(tgt) {
                        out_deg[bi] += 1;
                        preds[tgt].push(bi);
                    }
                }
                has_unreachable = true;
            }
            Term::Unreachable => {
                has_unreachable = true;
            }
            other => {
                bail!(
                    "--emit-pure: block {} contains unsupported terminator {:?}",
                    bi,
                    other
                );
            }
        }
    }

    // Kahn's topological sort from sinks backwards (produces reverse topological order).
    let mut queue: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    let mut rev_topo = Vec::with_capacity(n);
    while let Some(v) = queue.pop_front() {
        rev_topo.push(v);
        for &u in &preds[v] {
            out_deg[u] -= 1;
            if out_deg[u] == 0 {
                queue.push_back(u);
            }
        }
    }
    let is_cyclic = rev_topo.len() != n;
    if is_cyclic {
        rev_topo = (0..n).collect();
    }
    Ok(PurePlan {
        rev_topo,
        is_cyclic,
        uses_mem,
        uses_sym,
        has_store,
        has_unreachable,
        ret_shape,
    })
}

pub(crate) fn switch_unique_targets(cases: &[(u64, usize, Vec<usize>)]) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for &(_, tgt, _) in cases {
        if seen.insert(tgt) {
            out.push(tgt);
        }
    }
    out
}

/// Emit TV tactics closing a `Term::Switch` goal after `ir_*_blk_term`, matching
/// `VDec.Extract.lookupSwitch` on the LHS against a Lean `match <scrut> with | k => ... | _ => none/MProg.fail`
/// expression on the RHS.
pub(crate) fn emit_switch_tv_tactics(
    lines: &mut Vec<String>,
    cases: &[(u64, usize, Vec<usize>)],
    mut arm_exact: impl FnMut(usize) -> String,
) {
    if cases.is_empty() {
        lines.push("simp only [VDec.Extract.lookupSwitch]".to_string());
        lines.push("try rfl".to_string());
        return;
    }
    if lines.last().map(|s| s.as_str()) != Some("try dsimp only") {
        lines.push("try dsimp (config := { zetaDelta := true }) only [Val.as64]".to_string());
    }
    lines.push("rw [eq_comm]".to_string());
    lines.push("split".to_string());
    for &(k, tgt, ref _jargs) in cases {
        lines.push(format!(
            "· try (rename_i hsw_eq; rw [show (_ : BitVec 64) = 0x{:x}#64 from hsw_eq])",
            k
        ));
        lines.push(format!(
            "  simp only [VDec.Extract.lookupSwitch]; try exact ({}).symm",
            arm_exact(tgt)
        ));
    }
    let hnames: Vec<String> = (0..cases.len()).map(|i| format!("hsw_{}", i)).collect();
    lines.push(format!("· rename_i {}", hnames.join(" ")));
    lines.push(format!("  simp only [imp_false] at {}", hnames.join(" ")));
    lines.push(format!(
        "  simp only [VDec.Extract.lookupSwitch, beq_iff_eq, ↓reduceIte, {}]",
        hnames.join(", ")
    ));
    lines.push("  try rfl".to_string());
}

pub(crate) fn cond_var_db(cond: &Cond) -> usize {
    match *cond {
        Cond::Flags(_, idx)
        | Cond::EqZero32(idx)
        | Cond::NeZero32(idx)
        | Cond::EqZero64(idx)
        | Cond::NeZero64(idx)
        | Cond::BitZero64(idx, _)
        | Cond::BitOne64(idx, _) => idx,
    }
}

pub(crate) fn lean_ty(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "BitVec 32",
        ParamTy::I64 => "BitVec 64",
        ParamTy::V128 => "BitVec 128",
        ParamTy::Flags => "PState",
    }
}

/// Coerce an SSA binding `(name, ty)` to an atomic Lean `BitVec 64` expression,
/// matching `VDec.IR.Val.as64` definitionally.
pub(crate) fn coerce_as64(name: &str, ty: ParamTy) -> String {
    match ty {
        ParamTy::I64 => name.to_string(),
        ParamTy::I32 => format!("({}.zeroExtend 64)", name),
        ParamTy::V128 | ParamTy::Flags => "0#64".to_string(),
    }
}

/// Coerce an SSA binding `(name, ty)` to an atomic Lean `BitVec 32` expression,
/// matching `VDec.IR.Val.as32` definitionally.
fn coerce_as32(name: &str, ty: ParamTy) -> String {
    match ty {
        ParamTy::I32 => name.to_string(),
        ParamTy::I64 => format!("({}.truncate 32)", name),
        ParamTy::V128 | ParamTy::Flags => "0#32".to_string(),
    }
}

/// Coerce an SSA binding `(name, ty)` to an atomic Lean `BitVec 128` expression,
/// matching `VDec.IR.Val.as128` definitionally.
pub(crate) fn coerce_as128(name: &str, ty: ParamTy) -> String {
    match ty {
        ParamTy::V128 => name.to_string(),
        ParamTy::I32 | ParamTy::I64 | ParamTy::Flags => "0#128".to_string(),
    }
}

/// Coerce an SSA binding `(name, ty)` to an atomic Lean `PState` expression,
/// matching `VDec.IR.Val.asFlags` definitionally.
fn coerce_as_flags(name: &str, ty: ParamTy) -> String {
    match ty {
        ParamTy::Flags => name.to_string(),
        ParamTy::I32 | ParamTy::I64 | ParamTy::V128 => {
            "{ n := false, z := false, c := false, v := false }".to_string()
        }
    }
}

pub(crate) fn coerce_to(name: &str, from: ParamTy, to: ParamTy) -> String {
    match to {
        ParamTy::I64 => coerce_as64(name, from),
        ParamTy::I32 => coerce_as32(name, from),
        ParamTy::V128 => coerce_as128(name, from),
        ParamTy::Flags => coerce_as_flags(name, from),
    }
}

pub(crate) fn lookup_env(env: &[(String, ParamTy)], db: usize) -> Result<(&str, ParamTy)> {
    let idx = env
        .len()
        .checked_sub(1 + db)
        .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} out of bounds (env len {})", db, env.len()))?;
    Ok((env[idx].0.as_str(), env[idx].1))
}

fn expect_args<'a>(op: &PureOp, args: &'a [usize], expected: usize) -> Result<&'a [usize]> {
    if args.len() != expected {
        bail!(
            "--emit-pure: op {:?} expected {} arg(s), got {}",
            op,
            expected,
            args.len()
        );
    }
    Ok(args)
}

/// Translate a `PureOp` into its `(result_ty, lean_expr)` matching
/// `ProofLib/VDec/IR/Syntax.lean`'s `evalPureOp` definitionally.
pub(crate) fn emit_pure_op(op: &PureOp, args: &[usize], env: &[(String, ParamTy)]) -> Result<(ParamTy, String)> {
    let get64 = |db: usize| -> Result<String> {
        let (n, t) = lookup_env(env, db)?;
        Ok(coerce_as64(n, t))
    };
    let get32 = |db: usize| -> Result<String> {
        let (n, t) = lookup_env(env, db)?;
        Ok(coerce_as32(n, t))
    };
    let get128 = |db: usize| -> Result<String> {
        let (n, t) = lookup_env(env, db)?;
        Ok(coerce_as128(n, t))
    };
    let get_flags = |db: usize| -> Result<String> {
        let (n, t) = lookup_env(env, db)?;
        Ok(coerce_as_flags(n, t))
    };

    match *op {
        // Constants & addresses
        PureOp::Const32(v) => {
            expect_args(op, args, 0)?;
            Ok((ParamTy::I32, format!("0x{:x}#32", v)))
        }
        PureOp::Const64(v) => {
            expect_args(op, args, 0)?;
            Ok((ParamTy::I64, format!("0x{:x}#64", v)))
        }
        PureOp::Const128(v) => {
            expect_args(op, args, 0)?;
            Ok((ParamTy::V128, format!("0x{:x}#128", v)))
        }
        PureOp::SymAddr(sym, off) => {
            expect_args(op, args, 0)?;
            Ok((
                ParamTy::I64,
                format!("symAddr {} + BitVec.ofInt 64 {}", sym, fmt_int(off)),
            ))
        }
        PureOp::AllocaAddr(_, _) => {
            bail!("--emit-pure: unexpected AllocaAddr")
        }

        // 64-bit integer ALU
        PureOp::Add64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} + {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Sub64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} - {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Adc64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!("adcVal {} {} ({}).c", get64(a[0])?, get64(a[1])?, get_flags(a[2])?),
            ))
        }
        PureOp::Adc32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!("adcVal {} {} ({}).c", get32(a[0])?, get32(a[1])?, get_flags(a[2])?),
            ))
        }
        PureOp::Sbc64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!("sbcVal {} {} ({}).c", get64(a[0])?, get64(a[1])?, get_flags(a[2])?),
            ))
        }
        PureOp::Sbc32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!("sbcVal {} {} ({}).c", get32(a[0])?, get32(a[1])?, get_flags(a[2])?),
            ))
        }
        PureOp::Mul64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} * {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Udiv64 => {
            let a = expect_args(op, args, 2)?;
            let x = get64(a[0])?;
            let y = get64(a[1])?;
            Ok((
                ParamTy::I64,
                format!("if {} == 0#64 then 0#64 else {} / {}", y, x, y),
            ))
        }
        PureOp::Sdiv64 => {
            let a = expect_args(op, args, 2)?;
            let x = get64(a[0])?;
            let y = get64(a[1])?;
            Ok((
                ParamTy::I64,
                format!("if {} == 0#64 then 0#64 else BitVec.sdiv {} {}", y, x, y),
            ))
        }
        PureOp::And64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} &&& {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Or64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} ||| {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Xor64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} ^^^ {}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Bic64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} &&& ~~~{}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Orn64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} ||| ~~~{}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Eon64 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I64, format!("{} ^^^ ~~~{}", get64(a[0])?, get64(a[1])?)))
        }
        PureOp::Not64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("~~~{}", get64(a[0])?)))
        }
        PureOp::Not32 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("~~~{}", get32(a[0])?)))
        }
        PureOp::Shl64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!("{} <<< ({}.toNat % 64)", get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::Lsr64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!("{} >>> ({}.toNat % 64)", get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::Asr64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "BitVec.sshiftRight {} ({}.toNat % 64)",
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Ror64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "BitVec.rotateRight {} ({}.toNat % 64)",
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Shl64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("{} <<< {}", get64(a[0])?, n % 64)))
        }
        PureOp::Lsr64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("{} >>> {}", get64(a[0])?, n % 64)))
        }
        PureOp::Asr64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("BitVec.sshiftRight {} {}", get64(a[0])?, n % 64),
            ))
        }
        PureOp::Rbit64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("Arm64.reverseBits {}", get64(a[0])?)))
        }
        PureOp::Clz64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("BitVec.ofNat 64 (Arm64.countLeadingZeros {})", get64(a[0])?),
            ))
        }
        PureOp::Cls64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("BitVec.ofNat 64 (Arm64.countLeadingSigns {})", get64(a[0])?),
            ))
        }
        PureOp::Rev64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("Arm64.rev64 {}", get64(a[0])?)))
        }
        PureOp::Rev16_64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("Arm64.rev16_64 {}", get64(a[0])?)))
        }
        PureOp::Rev32_64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("Arm64.rev32_64 {}", get64(a[0])?)))
        }

        // 32-bit integer ALU
        PureOp::Add32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} + {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Sub32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} - {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Mul32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} * {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Udiv32 => {
            let a = expect_args(op, args, 2)?;
            let x = get32(a[0])?;
            let y = get32(a[1])?;
            Ok((
                ParamTy::I32,
                format!("if {} == 0#32 then 0#32 else {} / {}", y, x, y),
            ))
        }
        PureOp::Sdiv32 => {
            let a = expect_args(op, args, 2)?;
            let x = get32(a[0])?;
            let y = get32(a[1])?;
            Ok((
                ParamTy::I32,
                format!("if {} == 0#32 then 0#32 else BitVec.sdiv {} {}", y, x, y),
            ))
        }
        PureOp::And32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} &&& {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Or32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} ||| {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Xor32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} ^^^ {}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Bic32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} &&& ~~~{}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Orn32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} ||| ~~~{}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Eon32 => {
            let a = expect_args(op, args, 2)?;
            Ok((ParamTy::I32, format!("{} ^^^ ~~~{}", get32(a[0])?, get32(a[1])?)))
        }
        PureOp::Shl32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!("{} <<< ({}.toNat % 32)", get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::Lsr32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!("{} >>> ({}.toNat % 32)", get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::Asr32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!(
                    "BitVec.sshiftRight {} ({}.toNat % 32)",
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Ror32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!(
                    "BitVec.rotateRight {} ({}.toNat % 32)",
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Shl32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("{} <<< {}", get32(a[0])?, n % 32)))
        }
        PureOp::Lsr32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("{} >>> {}", get32(a[0])?, n % 32)))
        }
        PureOp::Asr32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("BitVec.sshiftRight {} {}", get32(a[0])?, n % 32),
            ))
        }
        PureOp::Rbit32 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("Arm64.reverseBits {}", get32(a[0])?)))
        }
        PureOp::Clz32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("BitVec.ofNat 32 (Arm64.countLeadingZeros {})", get32(a[0])?),
            ))
        }
        PureOp::Cls32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("BitVec.ofNat 32 (Arm64.countLeadingSigns {})", get32(a[0])?),
            ))
        }
        PureOp::Rev32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("(Arm64.rev32_64 ({}.zeroExtend 64)).truncate 32", get32(a[0])?),
            ))
        }
        PureOp::Rev16_32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("(Arm64.rev16_64 ({}.zeroExtend 64)).truncate 32", get32(a[0])?),
            ))
        }

        // 3-source multiply-accumulate & high multiply
        PureOp::Madd64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!("{} + {} * {}", get64(a[2])?, get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::Msub64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!("{} - {} * {}", get64(a[2])?, get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::Madd32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!("{} + {} * {}", get32(a[2])?, get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::Msub32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!("{} - {} * {}", get32(a[2])?, get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::Umaddl => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "{} + {}.zeroExtend 64 * {}.zeroExtend 64",
                    get64(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Umsubl => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "{} - {}.zeroExtend 64 * {}.zeroExtend 64",
                    get64(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Smaddl => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "{} + {}.signExtend 64 * {}.signExtend 64",
                    get64(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Smsubl => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "{} - {}.signExtend 64 * {}.signExtend 64",
                    get64(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Umulh => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "(({}.zeroExtend 128 * {}.zeroExtend 128) >>> 64).truncate 64",
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Smulh => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "(({}.signExtend 128 * {}.signExtend 128) >>> 64).truncate 64",
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }

        // General bitfield & extract
        PureOp::Ubfm64(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!(
                    "Arm64.evalBitfield .W64 .UBFM 0#64 {} {} {}",
                    get64(a[0])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Ubfm32(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!(
                    "(Arm64.evalBitfield .W32 .UBFM 0#64 ({}.zeroExtend 64) {} {}).truncate 32",
                    get32(a[0])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Sbfm64(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!(
                    "Arm64.evalBitfield .W64 .SBFM 0#64 {} {} {}",
                    get64(a[0])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Sbfm32(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!(
                    "(Arm64.evalBitfield .W32 .SBFM 0#64 ({}.zeroExtend 64) {} {}).truncate 32",
                    get32(a[0])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Bfm64(immr, imms) => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "Arm64.evalBitfield .W64 .BFM {} {} {} {}",
                    get64(a[0])?,
                    get64(a[1])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Bfm32(immr, imms) => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!(
                    "(Arm64.evalBitfield .W32 .BFM ({}.zeroExtend 64) ({}.zeroExtend 64) {} {}).truncate 32",
                    get32(a[0])?,
                    get32(a[1])?,
                    immr,
                    imms
                ),
            ))
        }
        PureOp::Extr64(lsb) => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I64,
                format!(
                    "(({} ++ {}) >>> {}).truncate 64",
                    get64(a[0])?,
                    get64(a[1])?,
                    lsb % 64
                ),
            ))
        }
        PureOp::Extr32(lsb) => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::I32,
                format!(
                    "(({} ++ {}) >>> {}).truncate 32",
                    get32(a[0])?,
                    get32(a[1])?,
                    lsb % 32
                ),
            ))
        }

        // Width conversions
        PureOp::Zext32to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("{}.zeroExtend 64", get32(a[0])?)))
        }
        PureOp::Sext32to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("{}.signExtend 64", get32(a[0])?)))
        }
        PureOp::Trunc64to32 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("{}.truncate 32", get64(a[0])?)))
        }
        PureOp::Zext8to32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("({}.truncate 8).zeroExtend 32", get32(a[0])?),
            ))
        }
        PureOp::Zext16to32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("({}.truncate 16).zeroExtend 32", get32(a[0])?),
            ))
        }
        PureOp::Sext8to32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("({}.truncate 8).signExtend 32", get32(a[0])?),
            ))
        }
        PureOp::Sext16to32 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I32,
                format!("({}.truncate 16).signExtend 32", get32(a[0])?),
            ))
        }
        PureOp::Zext8to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("({}.truncate 8).zeroExtend 64", get64(a[0])?),
            ))
        }
        PureOp::Zext16to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("({}.truncate 16).zeroExtend 64", get64(a[0])?),
            ))
        }
        PureOp::Sext8to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("({}.truncate 8).signExtend 64", get64(a[0])?),
            ))
        }
        PureOp::Sext16to64 => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("({}.truncate 16).signExtend 64", get64(a[0])?),
            ))
        }

        // Flag producers
        PureOp::SubFlags64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("subPState {} {}", get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::SubFlags32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("subPState {} {}", get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::AddFlags64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("addPState {} {}", get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::AddFlags32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("addPState {} {}", get32(a[0])?, get32(a[1])?),
            ))
        }
        PureOp::AdcFlags64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "adcPState {} {} ({}).c",
                    get64(a[0])?,
                    get64(a[1])?,
                    get_flags(a[2])?
                ),
            ))
        }
        PureOp::AdcFlags32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "adcPState {} {} ({}).c",
                    get32(a[0])?,
                    get32(a[1])?,
                    get_flags(a[2])?
                ),
            ))
        }
        PureOp::SbcFlags64 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "sbcPState {} {} ({}).c",
                    get64(a[0])?,
                    get64(a[1])?,
                    get_flags(a[2])?
                ),
            ))
        }
        PureOp::SbcFlags32 => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "sbcPState {} {} ({}).c",
                    get32(a[0])?,
                    get32(a[1])?,
                    get_flags(a[2])?
                ),
            ))
        }
        PureOp::AndFlags64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("logicalPState ({} &&& {})", get64(a[0])?, get64(a[1])?),
            ))
        }
        PureOp::AndFlags32 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::Flags,
                format!("logicalPState ({} &&& {})", get32(a[0])?, get32(a[1])?),
            ))
        }

        // Flag consumers
        PureOp::Csel64(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else {}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Csel32(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else {}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Csinc64(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else {} + 1#64",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Csinc32(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else {} + 1#32",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Csinv64(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else ~~~{}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Csinv32(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else ~~~{}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Csneg64(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I64,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else 0#64 - {}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::Csneg32(c) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::I32,
                format!(
                    "if Arm64.ConditionHolds {} {} then {} else 0#32 - {}",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?
                ),
            ))
        }
        PureOp::Ccmp64(c, nzcv) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "if Arm64.ConditionHolds {} {} then subPState {} {} else PState.ofBits4 {}#4",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?,
                    nzcv
                ),
            ))
        }
        PureOp::Ccmp32(c, nzcv) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "if Arm64.ConditionHolds {} {} then subPState {} {} else PState.ofBits4 {}#4",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?,
                    nzcv
                ),
            ))
        }
        PureOp::Ccmn64(c, nzcv) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "if Arm64.ConditionHolds {} {} then addPState {} {} else PState.ofBits4 {}#4",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get64(a[0])?,
                    get64(a[1])?,
                    nzcv
                ),
            ))
        }
        PureOp::Ccmn32(c, nzcv) => {
            let a = expect_args(op, args, 3)?;
            Ok((
                ParamTy::Flags,
                format!(
                    "if Arm64.ConditionHolds {} {} then addPState {} {} else PState.ofBits4 {}#4",
                    fmt_cond(c),
                    get_flags(a[2])?,
                    get32(a[0])?,
                    get32(a[1])?,
                    nzcv
                ),
            ))
        }

        // SIMD
        PureOp::Dup8b => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::V128, format!("evalDup8b {}", get32(a[0])?)))
        }
        PureOp::Cmeq8b => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!("evalCmeq8b {} {}", get128(a[0])?, get128(a[1])?),
            ))
        }
        PureOp::CmltZero8b => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::V128, format!("evalCmltZero8b {}", get128(a[0])?)))
        }
        PureOp::Umaxv8b => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::V128, format!("evalUmaxv8b {}", get128(a[0])?)))
        }
        PureOp::Fmov64FromD => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I64, format!("{}.truncate 64", get128(a[0])?)))
        }
        PureOp::Fmov32FromS => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::I32, format!("{}.truncate 32", get128(a[0])?)))
        }
        PureOp::FmovDFrom64 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::V128, format!("{}.zeroExtend 128", get64(a[0])?)))
        }
        PureOp::FmovSFrom32 => {
            let a = expect_args(op, args, 1)?;
            Ok((ParamTy::V128, format!("{}.zeroExtend 128", get32(a[0])?)))
        }
        PureOp::Fmov64FromHiD => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::I64,
                format!("({} >>> 64).truncate 64", get128(a[0])?),
            ))
        }
        PureOp::FmovHiDFrom64 => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!(
                    "({} &&& 0xffffffffffffffff#128) ||| ({}.zeroExtend 128 <<< 64)",
                    get128(a[0])?,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::SimdThreeSame { q, u, size, opc } => {
            if args.len() == 2 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdThreeSameVal {} {} {}#2 {}#5 {} {} 0#128",
                        q,
                        u,
                        size,
                        opc,
                        get128(args[0])?,
                        get128(args[1])?
                    ),
                ))
            } else if args.len() == 3 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdThreeSameVal {} {} {}#2 {}#5 {} {} {}",
                        q,
                        u,
                        size,
                        opc,
                        get128(args[0])?,
                        get128(args[1])?,
                        get128(args[2])?
                    ),
                ))
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            }
        }
        PureOp::SimdTwoRegMisc { q, u, size, opc } => {
            if args.len() == 1 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdTwoRegMiscVal {} {} {}#2 {}#5 {} 0#128",
                        q,
                        u,
                        size,
                        opc,
                        get128(args[0])?
                    ),
                ))
            } else if args.len() == 2 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdTwoRegMiscVal {} {} {}#2 {}#5 {} {}",
                        q,
                        u,
                        size,
                        opc,
                        get128(args[0])?,
                        get128(args[1])?
                    ),
                ))
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            }
        }
        PureOp::SimdImmShift {
            q,
            op: s_op,
            immh,
            immb,
            opc,
        } => {
            if args.len() == 1 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdImmShiftVal {} {} {}#4 {}#3 {}#5 {} 0#128",
                        q,
                        s_op,
                        immh,
                        immb,
                        opc,
                        get128(args[0])?
                    ),
                ))
            } else if args.len() == 2 {
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdImmShiftVal {} {} {}#4 {}#3 {}#5 {} {}",
                        q,
                        s_op,
                        immh,
                        immb,
                        opc,
                        get128(args[0])?,
                        get128(args[1])?
                    ),
                ))
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            }
        }
        PureOp::SimdModImmRmw {
            q,
            op: s_op,
            immb,
            opc,
            rn,
        } => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::V128,
                format!(
                    "evalSimdModImmRmwVal {} {} {}#3 {}#5 {}#5 {}",
                    q,
                    s_op,
                    immb,
                    opc,
                    rn,
                    get128(a[0])?
                ),
            ))
        }
        PureOp::SimdInsDup {
            q,
            op: s_op,
            imm5,
            imm4,
        } => {
            if !s_op && (imm4 == 0b0111 || imm4 == 0b0101) {
                let a = expect_args(op, args, 1)?;
                if q {
                    Ok((
                        ParamTy::I64,
                        format!("evalSimdInsDupGprVal {}#5 {}#4 {}", imm5, imm4, get128(a[0])?),
                    ))
                } else {
                    Ok((
                        ParamTy::I32,
                        format!(
                            "(evalSimdInsDupGprVal {}#5 {}#4 {}).truncate 32",
                            imm5,
                            imm4,
                            get128(a[0])?
                        ),
                    ))
                }
            } else if !s_op && (imm4 == 0b0001 || imm4 == 0b0011) {
                let src = format!("({}.zeroExtend 128)", get64(args[0])?);
                let vd = if args.len() >= 2 {
                    get128(args[1])?
                } else {
                    "0#128".to_string()
                };
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdInsDupVecVal {} {} {}#5 {}#4 {} {}",
                        q, s_op, imm5, imm4, src, vd
                    ),
                ))
            } else {
                let src = get128(args[0])?;
                let vd = if args.len() >= 2 {
                    get128(args[1])?
                } else {
                    "0#128".to_string()
                };
                Ok((
                    ParamTy::V128,
                    format!(
                        "evalSimdInsDupVecVal {} {} {}#5 {}#4 {} {}",
                        q, s_op, imm5, imm4, src, vd
                    ),
                ))
            }
        }
        PureOp::SimdAcrossLanes { q, u, size, opc } => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::V128,
                format!(
                    "evalSimdAcrossLanesVal {} {} {}#2 {}#5 {}",
                    q,
                    u,
                    size,
                    opc,
                    get128(a[0])?
                ),
            ))
        }
        PureOp::SimdPermute { q, size, opc } => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdPermuteVal {} {}#2 {}#3 {} {}",
                    q,
                    size,
                    opc,
                    get128(a[0])?,
                    get128(a[1])?
                ),
            ))
        }
        PureOp::SimdExt { q, imm4 } => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!(
                    "evalSimdExtVal {} {}#4 {} {}",
                    q,
                    imm4,
                    get128(a[0])?,
                    get128(a[1])?
                ),
            ))
        }
        PureOp::SimdTbl { q, len, is_tbx } => {
            let n_tbl = (len as usize) + 1;
            let expected = n_tbl + 1 + usize::from(is_tbx);
            if args.len() != expected {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            }
            let t0 = get128(args[0])?;
            let t1 = if len == 0 {
                "0#128".to_string()
            } else {
                get128(args[1])?
            };
            let t2 = if len >= 2 {
                get128(args[2])?
            } else {
                "0#128".to_string()
            };
            let t3 = if len == 3 {
                get128(args[3])?
            } else {
                "0#128".to_string()
            };
            let vm = get128(args[n_tbl])?;
            let vd = if is_tbx {
                get128(args[n_tbl + 1])?
            } else {
                "0#128".to_string()
            };
            Ok((
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdTblVal {} {}#2 {} {} {} {} {} {} {}",
                    q, len, is_tbx, t0, t1, t2, t3, vm, vd
                ),
            ))
        }
        PureOp::SimdThreeDiff { q, u, size, opc } => {
            let vd = if args.len() == 3 {
                get128(args[2])?
            } else if args.len() == 2 {
                "0#128".to_string()
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            };
            Ok((
                ParamTy::V128,
                format!(
                    "Arm64.evalSimdThreeDiff {} {} {}#2 {}#4 {} {} {}",
                    q,
                    u,
                    size,
                    opc,
                    vd,
                    get128(args[0])?,
                    get128(args[1])?
                ),
            ))
        }
        PureOp::SimdDupScalar { imm5 } => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::V128,
                format!("Arm64.evalSimdDupScalar {}#5 {}", imm5, get128(a[0])?),
            ))
        }
        PureOp::SimdAddpScalar => {
            let a = expect_args(op, args, 1)?;
            let vn = get128(a[0])?;
            Ok((
                ParamTy::V128,
                format!("({0}.extractLsb' 0 64 + {0}.extractLsb' 64 64).zeroExtend 128", vn),
            ))
        }
        PureOp::SimdShlScalar { shift } => {
            let a = expect_args(op, args, 1)?;
            Ok((
                ParamTy::V128,
                format!("(({}.truncate 64) <<< {}).zeroExtend 128", get128(a[0])?, shift),
            ))
        }
        PureOp::SimdPmull { q, is64 } => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!(
                    "Arm64.evalPmull {} {} {} {}",
                    q,
                    is64,
                    get128(a[0])?,
                    get128(a[1])?
                ),
            ))
        }
        PureOp::SimdReplicate { q, w } => {
            let a = expect_args(op, args, 1)?;
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            Ok((
                ParamTy::V128,
                format!("Arm64.replicateSimdElem {} {} {}", q, w_str, get64(a[0])?),
            ))
        }
        PureOp::SimdSetLane { esize, idx } => {
            let a = expect_args(op, args, 2)?;
            Ok((
                ParamTy::V128,
                format!(
                    "Arm64.setSimdLane {} {} {} ({}.zeroExtend 128)",
                    get128(a[0])?,
                    esize * 8,
                    idx,
                    get64(a[1])?
                ),
            ))
        }
        PureOp::SimdGetLane { esize, idx } => {
            let a = expect_args(op, args, 1)?;
            if esize == 8 {
                Ok((
                    ParamTy::I64,
                    format!(
                        "(Arm64.getSimdLane {} {} {}).truncate 64",
                        get128(a[0])?,
                        esize * 8,
                        idx
                    ),
                ))
            } else {
                Ok((
                    ParamTy::I32,
                    format!(
                        "((Arm64.getSimdLane {} {} {}).truncate 64).truncate 32",
                        get128(a[0])?,
                        esize * 8,
                        idx
                    ),
                ))
            }
        }
        PureOp::SimdDeinterleave {
            q,
            size,
            selem,
            s_idx,
        } => {
            let g = |i: usize| -> Result<String> {
                if let Some(&db) = args.get(i) {
                    get128(db)
                } else {
                    Ok("0#128".to_string())
                }
            };
            Ok((
                ParamTy::V128,
                format!(
                    "Arm64.simdDeinterleaveReg {} {}#2 {} {} {} {} {} {}",
                    q,
                    size,
                    selem,
                    s_idx,
                    g(0)?,
                    g(1)?,
                    g(2)?,
                    g(3)?
                ),
            ))
        }
        PureOp::SimdInterleave { q, size, selem, k } => {
            let g = |i: usize| -> Result<String> {
                if let Some(&db) = args.get(i) {
                    get128(db)
                } else {
                    Ok("0#128".to_string())
                }
            };
            Ok((
                ParamTy::V128,
                format!(
                    "evalSimdInterleaveVal {} {}#2 {} {} {} {} {} {}",
                    q,
                    size,
                    selem,
                    k,
                    g(0)?,
                    g(1)?,
                    g(2)?,
                    g(3)?
                ),
            ))
        }
        PureOp::SimdLd4rLane { q, size, s } => {
            let raw0 = match size {
                0 => format!("({}.zeroExtend 128)", get32(args[0])?),
                1 => format!("({}.zeroExtend 128)", get64(args[0])?),
                _ => get128(args[0])?,
            };
            let raw1 = if args.len() >= 2 {
                get128(args[1])?
            } else {
                "0#128".to_string()
            };
            Ok((
                ParamTy::V128,
                format!(
                    "evalSimdLd4rLaneVal {} {}#2 {} {} {}",
                    q, size, s, raw0, raw1
                ),
            ))
        }
        PureOp::SimdPackSingle { w, idx } => {
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            let elems: Vec<String> = args.iter().map(|&db| get128(db)).collect::<Result<_>>()?;
            let bits = format!(
                "VDec.IR.evalSimdPackSingleBits {} {} [{}]",
                w_str,
                idx,
                elems.join(", ")
            );
            let total = args.len() * w.bytes();
            if total <= 4 {
                Ok((ParamTy::I32, format!("({}).truncate 32", bits)))
            } else if total <= 8 {
                Ok((ParamTy::I64, format!("({}).truncate 64", bits)))
            } else {
                Ok((ParamTy::V128, bits))
            }
        }
        PureOp::SimdSetLaneFromChunk { w, idx, s } => {
            let a = expect_args(op, args, 2)?;
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            let (raw_name, raw_ty) = lookup_env(env, a[1])?;
            let raw128 = match raw_ty {
                ParamTy::I32 | ParamTy::I64 => format!("({}.zeroExtend 128)", raw_name),
                ParamTy::V128 => raw_name.to_string(),
                ParamTy::Flags => "0#128".to_string(),
            };
            Ok((
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdSetLaneFromChunkVal {} {} {} {} {}",
                    w_str,
                    idx,
                    s,
                    get128(a[0])?,
                    raw128
                ),
            ))
        }
    }
}

/// Decode a byte list `bs_var` matching `VDec.IR.decodeLoadVal` definitionally.
pub(crate) fn emit_decode_load(width: MemWidth, signed: bool, out64: bool, bs_var: &str) -> (ParamTy, String) {
    let ty = if out64 { ParamTy::I64 } else { ParamTy::I32 };
    let expr = match (width, signed, out64) {
        (MemWidth::B8, false, false) => format!("({}.headD 0#8).zeroExtend 32", bs_var),
        (MemWidth::B8, false, true) => format!("({}.headD 0#8).zeroExtend 64", bs_var),
        (MemWidth::B8, true, false) => format!("({}.headD 0#8).signExtend 32", bs_var),
        (MemWidth::B8, true, true) => format!("({}.headD 0#8).signExtend 64", bs_var),
        (MemWidth::H16, false, false) => {
            format!("(Arm64.word16OfBytesLE {} 0).zeroExtend 32", bs_var)
        }
        (MemWidth::H16, false, true) => {
            format!("(Arm64.word16OfBytesLE {} 0).zeroExtend 64", bs_var)
        }
        (MemWidth::H16, true, false) => {
            format!("(Arm64.word16OfBytesLE {} 0).signExtend 32", bs_var)
        }
        (MemWidth::H16, true, true) => {
            format!("(Arm64.word16OfBytesLE {} 0).signExtend 64", bs_var)
        }
        (MemWidth::W32, false, false) => format!("Arm64.word32OfBytesLE {} 0", bs_var),
        (MemWidth::W32, false, true) => {
            format!("(Arm64.word32OfBytesLE {} 0).zeroExtend 64", bs_var)
        }
        (MemWidth::W32, true, false) => format!("Arm64.word32OfBytesLE {} 0", bs_var),
        (MemWidth::W32, true, true) => {
            format!("(Arm64.word32OfBytesLE {} 0).signExtend 64", bs_var)
        }
        (MemWidth::X64, _, false) => {
            format!("(Arm64.word64OfBytesLE {} 0).truncate 32", bs_var)
        }
        (MemWidth::X64, _, true) => format!("Arm64.word64OfBytesLE {} 0", bs_var),
    };
    (ty, expr)
}

/// Translate a `Cond` into a Lean `Bool` expression matching `VDec.IR.evalCond` definitionally.
pub(crate) fn emit_cond(cond: &Cond, env: &[(String, ParamTy)]) -> Result<String> {
    match *cond {
        Cond::Flags(cc, idx) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!(
                "Arm64.ConditionHolds {} {}",
                fmt_cond(cc),
                coerce_as_flags(n, t)
            ))
        }
        Cond::EqZero32(idx) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("{} == 0#32", coerce_as32(n, t)))
        }
        Cond::NeZero32(idx) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("{} != 0#32", coerce_as32(n, t)))
        }
        Cond::EqZero64(idx) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("{} == 0#64", coerce_as64(n, t)))
        }
        Cond::NeZero64(idx) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("{} != 0#64", coerce_as64(n, t)))
        }
        Cond::BitZero64(idx, bit) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("!({}.getLsbD {})", coerce_as64(n, t), bit))
        }
        Cond::BitOne64(idx, bit) => {
            let (n, t) = lookup_env(env, idx)?;
            Ok(format!("{}.getLsbD {}", coerce_as64(n, t), bit))
        }
    }
}

/// Encode an SSA binding `(name, ty)` as a little-endian byte list matching
/// `VDec.IR.encodeStoreVal` definitionally.
pub(crate) fn emit_encode_store(width: MemWidth, name: &str, ty: ParamTy) -> String {
    let v32 = || match ty {
        ParamTy::V128 | ParamTy::Flags => "(0#32)".to_string(),
        _ => coerce_as32(name, ty),
    };
    match width {
        MemWidth::B8 => format!("[{}.truncate 8]", v32()),
        MemWidth::H16 => format!("(Arm64.leBytes16 ({}.truncate 16))", v32()),
        MemWidth::W32 => format!("(Arm64.leBytes32 {})", v32()),
        MemWidth::X64 => format!("(Arm64.leBytes64 {})", coerce_as64(name, ty)),
    }
}

/// Compute which SSA ids (`0..final_env_len`) are live inside a single block.
/// Dead pure ops are omitted (keeping `evalPureFuel`/`evalStateFuel` equality intact while
/// avoiding unused variable warnings under `warningAsError = true`); `Op::Load` addresses
/// and `Op::Store` addresses + values are always live side-effects.
fn compute_block_liveness(blk: &BasicBlock) -> Vec<bool> {
    let p = blk.params.len();
    let mut op_env_len = Vec::with_capacity(blk.ops.len());
    let mut env_len = p;
    for op in &blk.ops {
        op_env_len.push(env_len);
        match op {
            Op::Pure(_, _) | Op::Load { .. } | Op::LoadD { .. } => env_len += 1,
            Op::LoadPair64 { .. } => env_len += 2,
            Op::Store { .. } | Op::StorePair64 { .. } => {}
            _ => {}
        }
    }
    let total = env_len;
    let mut live = vec![false; total];
    let mark = |live: &mut [bool], cur_len: usize, db: usize| {
        if let Some(id) = cur_len.checked_sub(1 + db) {
            live[id] = true;
        }
    };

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
        Term::Switch { scrut, cases } => {
            mark(&mut live, total, *scrut);
            for (_, _, args) in cases {
                for &db in args {
                    mark(&mut live, total, db);
                }
            }
        }
        Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. }
        | Term::Unreachable => {}
    }

    for (oi, op) in blk.ops.iter().enumerate().rev() {
        let cur_len = op_env_len[oi];
        match op {
            Op::Load { addr, .. } | Op::LoadPair64 { addr } | Op::LoadD { addr } => {
                mark(&mut live, cur_len, *addr);
            }
            Op::Store { addr, val, .. } => {
                mark(&mut live, cur_len, *addr);
                mark(&mut live, cur_len, *val);
            }
            Op::StorePair64 { addr, val1, val2 } => {
                mark(&mut live, cur_len, *addr);
                mark(&mut live, cur_len, *val1);
                mark(&mut live, cur_len, *val2);
            }
            Op::Pure(_, args) => {
                if live[cur_len] {
                    for &db in args {
                        mark(&mut live, cur_len, db);
                    }
                }
            }
            _ => {}
        }
    }

    live
}

fn block_has_load(blk: &BasicBlock) -> bool {
    blk.ops
        .iter()
        .any(|op| matches!(op, Op::Load { .. } | Op::LoadPair64 { .. } | Op::LoadD { .. }))
}

fn block_has_store(blk: &BasicBlock) -> bool {
    blk.ops
        .iter()
        .any(|op| matches!(op, Op::Store { .. } | Op::StorePair64 { .. }))
}

fn block_uses_sym(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut cur_id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::SymAddr(_, _), _) => {
                if live[cur_id] {
                    return true;
                }
                cur_id += 1;
            }
            Op::Pure(_, _) | Op::Load { .. } | Op::LoadD { .. } => {
                cur_id += 1;
            }
            Op::LoadPair64 { .. } => {
                cur_id += 2;
            }
            Op::Store { .. } | Op::StorePair64 { .. } => {}
            _ => {}
        }
    }
    false
}

pub(crate) fn fmt_val_ctor(ty: ParamTy, expr: &str) -> String {
    match ty {
        ParamTy::I32 => format!(".i32 {}", expr),
        ParamTy::I64 => format!(".i64 {}", expr),
        ParamTy::V128 => format!(".v128 {}", expr),
        ParamTy::Flags => format!(".flags {}", expr),
    }
}

pub(crate) fn fmt_val_list(params: &[ParamTy], prefix: &str) -> String {
    let elems: Vec<String> = params
        .iter()
        .enumerate()
        .map(|(i, &ty)| fmt_val_ctor(ty, &format!("{}{}", prefix, i)))
        .collect();
    format!("[{}]", elems.join(", "))
}

pub(crate) fn fmt_fuel_add(var: &str, delta: usize) -> String {
    if delta == 0 {
        var.to_string()
    } else {
        format!("({} + {})", var, delta)
    }
}

fn fmt_blk_eq_call(fn_name: &str, target: usize, slack: usize, target_nparams: usize) -> String {
    let mut parts = Vec::with_capacity(4 + target_nparams);
    parts.push(format!("{}PureBlk{}_eq", fn_name, target));
    parts.push("symAddr".to_string());
    parts.push("mem".to_string());
    parts.push(fmt_fuel_add("fuel", slack));
    for _ in 0..target_nparams {
        parts.push("_".to_string());
    }
    parts.join(" ")
}

fn fmt_block_call(
    fn_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    is_monadic: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + if is_monadic { 3 } else { 1 });
    parts.push(format!("{}PureBlk{}", fn_name, target));
    if is_monadic {
        parts.push("symAddr".to_string());
        parts.push("mem".to_string());
    }
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        if from_ty != target_ty {
            bail!(
                "--emit-pure: jump arg type mismatch to block {} (got {:?}, expected {:?})",
                target,
                from_ty,
                target_ty
            );
        }
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    Ok(parts.join(" "))
}

fn fmt_state_blk_eq_call(
    fn_name: &str,
    target: usize,
    slack: usize,
    target_nparams: usize,
) -> String {
    let mut parts = Vec::with_capacity(5 + target_nparams);
    parts.push(format!("{}PureBlk{}_eq", fn_name, target));
    parts.push("symAddr".to_string());
    parts.push("ro".to_string());
    parts.push(fmt_fuel_add("fuel", slack));
    for _ in 0..target_nparams {
        parts.push("_".to_string());
    }
    parts.push("_".to_string()); // rw
    parts.join(" ")
}

fn fmt_state_block_call(
    fn_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    uses_sym: bool,
    uses_mem: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 4);
    parts.push(format!("{}PureBlk{}", fn_name, target));
    if uses_sym {
        parts.push("symAddr".to_string());
    }
    if uses_mem {
        parts.push("ro".to_string());
    }
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        if from_ty != target_ty {
            bail!(
                "--emit-pure: jump arg type mismatch to block {} (got {:?}, expected {:?})",
                target,
                from_ty,
                target_ty
            );
        }
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    parts.push("rw".to_string());
    Ok(parts.join(" "))
}

fn emit_state_section(fn_name: &str, ir: &IrFn, plan: &PurePlan) -> Result<String> {
    let mut s = String::new();
    let ret_ty = match plan.ret_shape {
        RetShape::Void => "Option (List RWRegion)",
        RetShape::SingleI64 => "Option (BitVec 64 × List RWRegion)",
        RetShape::PairI64 => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
    };
    let map_fn = match plan.ret_shape {
        RetShape::Void => "(fun rw' => (([] : List Val), rw'))",
        RetShape::SingleI64 => "(fun p => ([Val.i64 p.1], p.2))",
        RetShape::PairI64 => "(fun p => ([Val.i64 p.1, Val.i64 p.2.1], p.2.2))",
    };

    writeln!(s, "/-! ## Extracted Readable Shallow View (`--emit-pure`) -/\n").unwrap();

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_block_liveness(blk);

        let blk_has_load = block_has_load(blk);
        let blk_has_store = block_has_store(blk);
        let blk_uses_sym = block_uses_sym(blk, &live);
        let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );

        let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(live.len());
        let mut binders: Vec<String> = Vec::new();
        if plan.uses_sym {
            let sym_name = if blk_uses_sym || blk_passes_ctx {
                "symAddr"
            } else {
                "_symAddr"
            };
            binders.push(format!("({} : SymId → BitVec 64)", sym_name));
        }
        if plan.uses_mem {
            let ro_name = if blk_has_load || blk_passes_ctx {
                "ro"
            } else {
                "_ro"
            };
            binders.push(format!("({} : List ReadRegion)", ro_name));
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = if live[pi] {
                format!("p{}", pi)
            } else {
                format!("_p{}", pi)
            };
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push((pname, ty));
        }
        let rw_name = if matches!(blk.term, Term::Unreachable) && !blk_has_load && !blk_has_store {
            "_rw"
        } else {
            "rw"
        };
        binders.push(format!("({} : List RWRegion)", rw_name));

        let do_suffix = if blk_has_load || blk_has_store {
            " do"
        } else {
            ""
        };
        writeln!(
            s,
            "@[expose] def {}PureBlk{} {} : {} :={}",
            fn_name,
            bi,
            binders.join(" "),
            ret_ty,
            do_suffix
        )
        .unwrap();

        for op in &blk.ops {
            match op {
                Op::Pure(pure_op, args) => {
                    let id = env.len();
                    let (ty, expr) = emit_pure_op(pure_op, args, &env)?;
                    let vname = format!("v{}", id);
                    if live[id] {
                        writeln!(s, "  let {} : {} := {}", vname, lean_ty(ty), expr).unwrap();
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
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let vname = format!("v{}", id);
                    if live[id] {
                        let bs_name = format!("bs{}", id);
                        writeln!(
                            s,
                            "  let {} ← readStateMem ro rw {} {}",
                            bs_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                        let (ty, decode_expr) = emit_decode_load(*width, *signed, *out64, &bs_name);
                        writeln!(s, "  let {} : {} := {}", vname, lean_ty(ty), decode_expr)
                            .unwrap();
                        env.push((vname, ty));
                    } else {
                        writeln!(
                            s,
                            "  let _ ← readStateMem ro rw {} {}",
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                        let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                        env.push((vname, ty));
                    }
                }
                Op::LoadPair64 { addr } => {
                    let id = env.len();
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let lo_name = format!("v{}", id);
                    let hi_name = format!("v{}", id + 1);
                    if live[id] || live[id + 1] {
                        let bs_name = format!("bs{}", id);
                        writeln!(s, "  let {} ← readStateMem16 ro rw {}", bs_name, addr_expr)
                            .unwrap();
                        if live[id] {
                            writeln!(
                                s,
                                "  let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.take 8) 0",
                                lo_name, bs_name
                            )
                            .unwrap();
                        }
                        if live[id + 1] {
                            writeln!(
                                s,
                                "  let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.drop 8) 0",
                                hi_name, bs_name
                            )
                            .unwrap();
                        }
                    } else {
                        writeln!(s, "  let _ ← readStateMem16 ro rw {}", addr_expr).unwrap();
                    }
                    env.push((lo_name, ParamTy::I64));
                    env.push((hi_name, ParamTy::I64));
                }
                Op::LoadD { addr } => {
                    let id = env.len();
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let vname = format!("v{}", id);
                    if live[id] {
                        let bs_name = format!("bs{}", id);
                        writeln!(
                            s,
                            "  let {} ← readStateMem ro rw {} .X64",
                            bs_name, addr_expr
                        )
                        .unwrap();
                        writeln!(
                            s,
                            "  let {} : BitVec 128 := (Arm64.word64OfBytesLE {} 0).zeroExtend 128",
                            vname, bs_name
                        )
                        .unwrap();
                    } else {
                        writeln!(s, "  let _ ← readStateMem ro rw {} .X64", addr_expr).unwrap();
                    }
                    env.push((vname, ParamTy::V128));
                }
                Op::Store { width, addr, val } => {
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let (vname, vty) = lookup_env(&env, *val)?;
                    let patch_expr = emit_encode_store(*width, vname, vty);
                    writeln!(
                        s,
                        "  let rw ← writeRWRegions rw {} {}",
                        addr_expr, patch_expr
                    )
                    .unwrap();
                }
                Op::StorePair64 { addr, val1, val2 } => {
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let (v1name, v1ty) = lookup_env(&env, *val1)?;
                    let (v2name, v2ty) = lookup_env(&env, *val2)?;
                    let v1_64 = coerce_as64(v1name, v1ty);
                    let v2_64 = coerce_as64(v2name, v2ty);
                    writeln!(
                        s,
                        "  let rw ← writeRWRegions rw {} (Arm64.leBytes64 {} ++ Arm64.leBytes64 {})",
                        addr_expr, v1_64, v2_64
                    )
                    .unwrap();
                }
                other => bail!("--emit-pure: unexpected op {:?}", other),
            }
        }

        match &blk.term {
            Term::Ret(vals) => match plan.ret_shape {
                RetShape::Void => {
                    writeln!(s, "  some rw").unwrap();
                }
                RetShape::SingleI64 => {
                    let (rname, rty) = lookup_env(&env, vals[0])?;
                    if rty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret value type {:?} != I64",
                            bi,
                            rty
                        );
                    }
                    let r64 = coerce_as64(rname, rty);
                    writeln!(s, "  some ({}, rw)", r64).unwrap();
                }
                RetShape::PairI64 => {
                    let (r0name, r0ty) = lookup_env(&env, vals[0])?;
                    let (r1name, r1ty) = lookup_env(&env, vals[1])?;
                    if r0ty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret[0] value type {:?} != I64",
                            bi,
                            r0ty
                        );
                    }
                    if r1ty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret[1] value type {:?} != I64",
                            bi,
                            r1ty
                        );
                    }
                    let r0 = coerce_as64(r0name, r0ty);
                    let r1 = coerce_as64(r1name, r1ty);
                    writeln!(s, "  some ({}, {}, rw)", r0, r1).unwrap();
                }
            },
            Term::Jump { target, args } => {
                let call = fmt_state_block_call(
                    fn_name,
                    *target,
                    args,
                    &ir.blocks[*target].params,
                    &env,
                    plan.uses_sym,
                    plan.uses_mem,
                )?;
                writeln!(s, "  {}", call).unwrap();
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_expr = emit_cond(cond, &env)?;
                let t_call = fmt_state_block_call(
                    fn_name,
                    *t_bid,
                    t_args,
                    &ir.blocks[*t_bid].params,
                    &env,
                    plan.uses_sym,
                    plan.uses_mem,
                )?;
                let f_call = fmt_state_block_call(
                    fn_name,
                    *f_bid,
                    f_args,
                    &ir.blocks[*f_bid].params,
                    &env,
                    plan.uses_sym,
                    plan.uses_mem,
                )?;
                writeln!(s, "  if {} then", cond_expr).unwrap();
                writeln!(s, "    {}", t_call).unwrap();
                writeln!(s, "  else").unwrap();
                writeln!(s, "    {}", f_call).unwrap();
            }
            Term::Switch { scrut, cases } => {
                let (sname, sty) = lookup_env(&env, *scrut)?;
                let scrut_expr = coerce_as64(sname, sty);
                writeln!(s, "  match {} with", scrut_expr).unwrap();
                for (k, tgt, args) in cases {
                    let call = fmt_state_block_call(
                        fn_name,
                        *tgt,
                        args,
                        &ir.blocks[*tgt].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                    )?;
                    writeln!(s, "  | 0x{:x}#64 => {}", k, call).unwrap();
                }
                writeln!(s, "  | _ => none").unwrap();
            }
            Term::Unreachable => {
                writeln!(s, "  none").unwrap();
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Pure` delegating to `<fn>PureBlk<entry>`.
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if plan.uses_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_call_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        top_binders.push("(ro : List ReadRegion)".to_string());
        top_call_args.push("ro".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname);
    }
    top_binders.push("(rw : List RWRegion)".to_string());
    top_call_args.push("rw".to_string());

    writeln!(
        s,
        "@[expose] def {}Pure {} : {} :=",
        fn_name,
        top_binders.join(" "),
        ret_ty
    )
    .unwrap();
    writeln!(
        s,
        "  {}PureBlk{} {}\n",
        fn_name,
        ir.entry,
        top_call_args.join(" ")
    )
    .unwrap();

    // Kernel-checked state extraction program and certificate.
    let max_fuel = ir.blocks.len();
    writeln!(
        s,
        "@[expose] def {}StateProg : StateProg :=\n  {{ fn := {}IR, maxFuel := {} }}\n",
        fn_name, fn_name, max_fuel
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_extractState :\n    extractState {}IR = some {}StateProg := by\n  decide +kernel\n",
        fn_name, fn_name, fn_name
    )
    .unwrap();

    // Automatic O(N) per-block translation-validation theorems in reverse topological order.
    let mut height = vec![0usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_) | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        };
    }

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let h = height[bi];

        let mut thm_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            "(ro : List ReadRegion)".to_string(),
            "(fuel : Nat)".to_string(),
        ];
        let mut pure_call_args = Vec::new();
        if plan.uses_sym {
            pure_call_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            pure_call_args.push("ro".to_string());
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            pure_call_args.push(pname);
        }
        thm_binders.push("(rw : List RWRegion)".to_string());
        pure_call_args.push("rw".to_string());

        let pure_call = format!("{}PureBlk{} {}", fn_name, bi, pure_call_args.join(" "));
        let rhs = format!("({}).map {}", pure_call, map_fn);
        let args_list = fmt_val_list(&blk.params, "p");

        writeln!(
            s,
            "private theorem {}PureBlk{}_eq {} :",
            fn_name,
            bi,
            thm_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalStateFuel {}IR symAddr ro (fuel + {}) {} {} rw =",
            fn_name, h, bi, args_list
        )
        .unwrap();
        writeln!(s, "      {} := by", rhs).unwrap();
        writeln!(
            s,
            "  rw [evalStateFuel_succ_blk (blk := {}_ir_{}) rfl]",
            fn_name, bi
        )
        .unwrap();
        writeln!(
            s,
            "  dsimp (config := {{ zeta := false }}) only [{}_ir_{}, {}PureBlk{}]",
            fn_name, bi, fn_name, bi
        )
        .unwrap();
        writeln!(s, "  ir_state_blk_ops").unwrap();

        let live = compute_block_liveness(blk);
        let mut cur_id = blk.params.len();
        let mut seen_mods: Vec<(usize, usize)> = Vec::new();
        for op in &blk.ops {
            match op {
                Op::Pure(pure_op, _) => {
                    if live[cur_id] {
                        let pair = match pure_op {
                            PureOp::Shl64Imm(n)
                            | PureOp::Lsr64Imm(n)
                            | PureOp::Asr64Imm(n)
                            | PureOp::Extr64(n) => Some((*n as usize, 64usize)),
                            PureOp::Shl32Imm(n)
                            | PureOp::Lsr32Imm(n)
                            | PureOp::Asr32Imm(n)
                            | PureOp::Extr32(n) => Some((*n as usize, 32usize)),
                            _ => None,
                        };
                        if let Some(mw) = pair {
                            if !seen_mods.contains(&mw) {
                                seen_mods.push(mw);
                            }
                        }
                    }
                    cur_id += 1;
                }
                Op::Load { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w)
                            .unwrap();
                    }
                    writeln!(s, "  ir_state_blk_load").unwrap();
                    cur_id += 1;
                }
                Op::LoadPair64 { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w)
                            .unwrap();
                    }
                    writeln!(s, "  ir_state_blk_loadPair64").unwrap();
                    cur_id += 2;
                }
                Op::LoadD { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w)
                            .unwrap();
                    }
                    writeln!(s, "  ir_state_blk_loadD").unwrap();
                    cur_id += 1;
                }
                Op::Store { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w)
                            .unwrap();
                    }
                    writeln!(s, "  ir_state_blk_store").unwrap();
                }
                Op::StorePair64 { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w)
                            .unwrap();
                    }
                    writeln!(s, "  ir_state_blk_storePair64").unwrap();
                }
                _ => {}
            }
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {
                writeln!(s, "  ir_state_blk_ret").unwrap();
            }
            Term::Jump { target, .. } => {
                writeln!(s, "  ir_state_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let slack = (h - 1) - height[*target];
                let call = fmt_state_blk_eq_call(
                    fn_name,
                    *target,
                    slack,
                    ir.blocks[*target].params.len(),
                );
                writeln!(s, "  exact {}", call).unwrap();
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                writeln!(s, "  ir_state_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let t_slack = (h - 1) - height[*t_bid];
                let f_slack = (h - 1) - height[*f_bid];
                let t_call = fmt_state_blk_eq_call(
                    fn_name,
                    *t_bid,
                    t_slack,
                    ir.blocks[*t_bid].params.len(),
                );
                let f_call = fmt_state_blk_eq_call(
                    fn_name,
                    *f_bid,
                    f_slack,
                    ir.blocks[*f_bid].params.len(),
                );
                writeln!(s, "  refine ite_bool_congr_map _ _ _ _ ?_ ?_").unwrap();
                writeln!(s, "  · exact {}", t_call).unwrap();
                writeln!(s, "  · exact {}", f_call).unwrap();
            }
            Term::Switch { cases, .. } => {
                writeln!(s, "  ir_state_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let mut sw_lines = Vec::new();
                emit_switch_tv_tactics(&mut sw_lines, cases, |tgt| {
                    let slack = (h - 1) - height[tgt];
                    fmt_state_blk_eq_call(fn_name, tgt, slack, ir.blocks[tgt].params.len())
                });
                for line in sw_lines {
                    writeln!(s, "  {}", line).unwrap();
                }
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Pure_eq` and `<fn>Pure_eq_some`.
    let top_slack = max_fuel - height[ir.entry];
    let mut eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(ro : List ReadRegion)".to_string(),
    ];
    let mut entry_eq_args = vec![
        "symAddr".to_string(),
        "ro".to_string(),
        top_slack.to_string(),
    ];
    let mut top_pure_args = Vec::new();
    if plan.uses_sym {
        top_pure_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        top_pure_args.push("ro".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        entry_eq_args.push(aname.clone());
        top_pure_args.push(aname);
    }
    eq_binders.push("(rw : List RWRegion)".to_string());
    entry_eq_args.push("rw".to_string());
    top_pure_args.push("rw".to_string());

    let top_pure_call = format!("{}Pure {}", fn_name, top_pure_args.join(" "));
    let top_args_list = fmt_val_list(&ir.params, "a");
    let top_rhs = format!("({}).map {}", top_pure_call, map_fn);

    writeln!(
        s,
        "theorem {}Pure_eq {} :",
        fn_name,
        eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    evalState {}StateProg symAddr ro {} rw =",
        fn_name, top_args_list
    )
    .unwrap();
    writeln!(s, "      {} :=", top_rhs).unwrap();
    writeln!(
        s,
        "  {}PureBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        entry_eq_args.join(" ")
    )
    .unwrap();

    match plan.ret_shape {
        RetShape::Void => {
            writeln!(
                s,
                "theorem {}Pure_eq_some {} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some rw') :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalState {}StateProg symAddr ro {} rw = some ([], rw') := by",
                fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
        }
        RetShape::SingleI64 => {
            writeln!(
                s,
                "theorem {}Pure_eq_some {} {{r : BitVec 64}} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some (r, rw')) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalState {}StateProg symAddr ro {} rw = some ([.i64 r], rw') := by",
                fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
        }
        RetShape::PairI64 => {
            writeln!(
                s,
                "theorem {}Pure_eq_some {} {{r0 r1 : BitVec 64}} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some (r0, r1, rw')) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalState {}StateProg symAddr ro {} rw = some ([.i64 r0, .i64 r1], rw') := by",
                fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
        }
    }

    Ok(s)
}

fn fmt_cyclic_block_call(
    fn_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    uses_sym: bool,
    uses_mem: bool,
    ro_name: &str,
    is_state: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 5);
    parts.push(format!("{}PureFuelBlk{}", fn_name, target));
    if uses_sym {
        parts.push("symAddr".to_string());
    }
    if uses_mem {
        parts.push(ro_name.to_string());
    }
    parts.push("fuel".to_string());
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        if from_ty != target_ty {
            bail!(
                "--emit-pure: jump arg type mismatch to block {} (got {:?}, expected {:?})",
                target,
                from_ty,
                target_ty
            );
        }
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    if is_state {
        parts.push("rw".to_string());
    }
    Ok(parts.join(" "))
}

/// Compute strongly connected components of `ir` via Tarjan's algorithm in reverse topological
/// order (sinks first, entry last). Each entry is `(sorted_block_ids, is_cyclic_scc)`, where a
/// singleton `[b]` is cyclic iff `b` has a self-edge.
pub(crate) fn compute_sccs_rev_topo(ir: &IrFn) -> Vec<(Vec<usize>, bool)> {
    let n = ir.blocks.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, blk) in ir.blocks.iter().enumerate() {
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {}
            Term::Jump { target, .. } => succs[bi].push(*target),
            Term::CondBr { t_bid, f_bid, .. } => {
                succs[bi].push(*t_bid);
                if *f_bid != *t_bid {
                    succs[bi].push(*f_bid);
                }
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    succs[bi].push(tgt);
                }
            }
            _ => {}
        }
    }

    struct Tarjan<'a> {
        succs: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<(Vec<usize>, bool)>,
    }

    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.succs[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w].unwrap());
                }
            }

            if self.lowlink[v] == self.indices[v].unwrap() {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                let is_cyclic = scc.len() > 1 || self.succs[scc[0]].contains(&scc[0]);
                self.sccs.push((scc, is_cyclic));
            }
        }
    }

    let mut t = Tarjan {
        succs: &succs,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if t.indices[v].is_none() {
            t.strongconnect(v);
        }
    }
    t.sccs
}

fn fmt_cps_call(
    k_name: &str,
    target: usize,
    args: &[usize],
    target_params: &[ParamTy],
    env: &[(String, ParamTy)],
    is_state: bool,
) -> Result<String> {
    let mut parts = Vec::with_capacity(args.len() + 2);
    parts.push(k_name.to_string());
    for (&db, &target_ty) in args.iter().zip(target_params.iter()) {
        let (name, from_ty) = lookup_env(env, db)?;
        if from_ty != target_ty {
            bail!(
                "--emit-pure: jump arg type mismatch to block {} (got {:?}, expected {:?})",
                target,
                from_ty,
                target_ty
            );
        }
        parts.push(coerce_to(name, from_ty, target_ty));
    }
    if is_state {
        parts.push("rw".to_string());
    }
    Ok(parts.join(" "))
}

fn fmt_cont_ty(params: &[ParamTy], is_state: bool, ret_ty: &str) -> String {
    let mut parts: Vec<String> = params.iter().map(|&t| lean_ty(t).to_string()).collect();
    if is_state {
        parts.push("List RWRegion".to_string());
    }
    parts.push(ret_ty.to_string());
    parts.join(" → ")
}

fn fmt_cont_ih_ty(
    ir_expr: &str,
    eval_fuel: &str,
    ro_name: &str,
    target: usize,
    params: &[ParamTy],
    k_name: &str,
    is_state: bool,
    map_fn: &str,
) -> String {
    let mut binders = Vec::new();
    let mut k_args = Vec::new();
    for (pi, &ty) in params.iter().enumerate() {
        let pname = format!("q{}", pi);
        binders.push(format!("({} : {})", pname, lean_ty(ty)));
        k_args.push(pname);
    }
    if is_state {
        binders.push("(rw : List RWRegion)".to_string());
        k_args.push("rw".to_string());
    }
    let args_list = fmt_val_list(params, "q");
    let rw_suffix = if is_state { " rw" } else { "" };
    let k_call = if k_args.is_empty() {
        k_name.to_string()
    } else {
        format!("{} {}", k_name, k_args.join(" "))
    };
    let eq = format!(
        "{} {} symAddr {} fuel {} {}{} = ({}).map {}",
        eval_fuel, ir_expr, ro_name, target, args_list, rw_suffix, k_call, map_fn
    );
    if binders.is_empty() {
        eq
    } else {
        format!("∀ {}, {}", binders.join(" "), eq)
    }
}

fn fmt_blk_partial_call(
    fn_name: &str,
    target: usize,
    uses_sym: bool,
    uses_mem: bool,
    ro_name: &str,
) -> String {
    let mut parts = vec![format!("{}PureFuelBlk{}", fn_name, target)];
    if uses_sym {
        parts.push("symAddr".to_string());
    }
    if uses_mem {
        parts.push(ro_name.to_string());
    }
    parts.push("fuel".to_string());
    format!("({})", parts.join(" "))
}

#[allow(clippy::too_many_arguments)]
fn emit_blk_ops_body(
    s: &mut String,
    indent: &str,
    blk: &BasicBlock,
    live: &[bool],
    env: &mut Vec<(String, ParamTy)>,
    is_state: bool,
) -> Result<()> {
    for op in &blk.ops {
        match op {
            Op::Pure(pure_op, args) => {
                let id = env.len();
                let (ty, expr) = emit_pure_op(pure_op, args, env)?;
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
                let read_expr = if is_state {
                    format!(
                        "readStateMem ro rw {} {}",
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                } else {
                    format!(
                        "readMemRegions mem {} {}",
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                };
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
                let read_expr = if is_state {
                    format!("readStateMem16 ro rw {}", addr_expr)
                } else {
                    format!("readMemRegions16 mem {}", addr_expr)
                };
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
                let read_expr = if is_state {
                    format!("readStateMem ro rw {} .X64", addr_expr)
                } else {
                    format!("readMemRegions mem {} .X64", addr_expr)
                };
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
            Op::Store { width, addr, val } => {
                let (aname, aty) = lookup_env(env, *addr)?;
                let addr_expr = coerce_as64(aname, aty);
                let (vname, vty) = lookup_env(env, *val)?;
                let patch_expr = emit_encode_store(*width, vname, vty);
                writeln!(
                    s,
                    "{}let rw ← writeRWRegions rw {} {}",
                    indent, addr_expr, patch_expr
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
                    "{}let rw ← writeRWRegions rw {} (Arm64.leBytes64 {} ++ Arm64.leBytes64 {})",
                    indent, addr_expr, v1_64, v2_64
                )
                .unwrap();
            }
            other => bail!("--emit-pure: unexpected op {:?}", other),
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_blk_tv_tactics(
    lines: &mut Vec<String>,
    blk: &BasicBlock,
    ops_tac: &str,
    load_tac: &str,
    load_pair_tac: &str,
    load_d_tac: &str,
    ret_tac: &str,
    term_tac: &str,
    jump_exact: impl FnOnce(usize) -> String,
    cond_exacts: impl FnOnce(usize, usize) -> (String, String),
    mut switch_exact: impl FnMut(usize) -> String,
) -> Result<()> {
    lines.push(ops_tac.to_string());
    for op in &blk.ops {
        match op {
            Op::Load { .. } => lines.push(load_tac.to_string()),
            Op::LoadPair64 { .. } => lines.push(load_pair_tac.to_string()),
            Op::LoadD { .. } => lines.push(load_d_tac.to_string()),
            Op::Store { .. } => lines.push("ir_state_blk_store".to_string()),
            Op::StorePair64 { .. } => lines.push("ir_state_blk_storePair64".to_string()),
            _ => {}
        }
    }
    match &blk.term {
        Term::Ret(_) | Term::Unreachable => {
            lines.push(ret_tac.to_string());
        }
        Term::Jump { target, .. } => {
            lines.push(term_tac.to_string());
            lines.push(format!("exact {}", jump_exact(*target)));
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            lines.push(term_tac.to_string());
            let (t_call, f_call) = cond_exacts(*t_bid, *f_bid);
            lines.push("refine ite_bool_congr_map _ _ _ _ ?_ ?_".to_string());
            lines.push(format!("· exact {}", t_call));
            lines.push(format!("· exact {}", f_call));
        }
        Term::Switch { cases, .. } => {
            lines.push(term_tac.to_string());
            emit_switch_tv_tactics(lines, cases, |tgt| switch_exact(tgt));
        }
        other => bail!("--emit-pure: unexpected terminator {:?}", other),
    }
    Ok(())
}

fn emit_cyclic_section(
    fn_name: &str,
    ir: &IrFn,
    plan: &PurePlan,
    is_state: bool,
    sharded: bool,
) -> Result<(String, BTreeMap<usize, String>)> {
    let mut s = String::new();
    let mut shard_blks: BTreeMap<usize, String> = BTreeMap::new();
    let n = ir.blocks.len();
    let ro_name = if is_state { "ro" } else { "mem" };
    let unused_ro_name = if is_state { "_ro" } else { "_mem" };
    let ret_ty = match (is_state, plan.ret_shape) {
        (false, RetShape::SingleI64) => "Option (BitVec 64)",
        (false, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        (false, RetShape::Void) => bail!("--emit-pure: internal error: void in non-state cyclic mode"),
        (true, RetShape::Void) => "Option (List RWRegion)",
        (true, RetShape::SingleI64) => "Option (BitVec 64 × List RWRegion)",
        (true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
    };
    let map_fn = match (is_state, plan.ret_shape) {
        (false, RetShape::SingleI64) => "(fun r => [Val.i64 r])",
        (false, RetShape::PairI64) => "(fun p => [Val.i64 p.1, Val.i64 p.2])",
        (false, RetShape::Void) => unreachable!(),
        (true, RetShape::Void) => "(fun rw' => (([] : List Val), rw'))",
        (true, RetShape::SingleI64) => "(fun p => ([Val.i64 p.1], p.2))",
        (true, RetShape::PairI64) => "(fun p => ([Val.i64 p.1, Val.i64 p.2.1], p.2.2))",
    };
    let eval_fuel = if is_state {
        "evalStateFuel"
    } else {
        "evalPureFuel"
    };
    let eval_succ_blk = if is_state {
        "evalStateFuel_succ_blk"
    } else {
        "evalPureFuel_succ_blk"
    };
    let ops_tac = if is_state {
        "ir_state_blk_ops"
    } else {
        "ir_pure_blk_ops"
    };
    let load_tac = if is_state {
        "ir_state_blk_load"
    } else {
        "ir_pure_blk_load"
    };
    let load_pair_tac = if is_state {
        "ir_state_blk_loadPair64"
    } else {
        "ir_pure_blk_loadPair64"
    };
    let load_d_tac = if is_state {
        "ir_state_blk_loadD"
    } else {
        "ir_pure_blk_loadD"
    };
    let ret_tac = if is_state {
        "ir_state_blk_ret"
    } else {
        "ir_pure_blk_ret"
    };
    let term_tac = if is_state {
        "ir_state_blk_term"
    } else {
        "ir_pure_blk_term"
    };

    writeln!(
        s,
        "/-! ## Extracted Readable Fuel-Indexed Shallow View (`--emit-pure`, Per-SCC / Per-Block TV) -/\n"
    )
    .unwrap();

    // Emit SCCs in reverse topological order:
    // - Acyclic singleton SCCs get standalone non-mutual `<fn>PureFuelBlk<i>` + `<fn>PureFuelBlk<i>_eq`.
    // - Cyclic SCCs get standalone non-mutual `<fn>Blk<i>Step` + `<fn>Blk<i>Step_eq` per block,
    //   a 1-line-per-block `mutual` dispatcher, and a 1-line-per-block `induction fuel` theorem.
    let sccs = compute_sccs_rev_topo(ir);
    let mut cyclic_scc_idx = 0usize;

    for (scc, is_cyclic_scc) in &sccs {
        if !is_cyclic_scc {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let live = compute_block_liveness(blk);
            let p = blk.params.len();
            let blk_has_load = block_has_load(blk);
            let blk_has_store = block_has_store(blk);
            let blk_uses_sym = block_uses_sym(blk, &live);
            let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );

            let mut ctx_binders: Vec<String> = Vec::new();
            if plan.uses_sym {
                let sym_name = if blk_uses_sym || blk_passes_ctx {
                    "symAddr"
                } else {
                    "_symAddr"
                };
                ctx_binders.push(format!("({} : SymId → BitVec 64)", sym_name));
            }
            if plan.uses_mem {
                let mem_name = if blk_has_load || blk_passes_ctx {
                    ro_name
                } else {
                    unused_ro_name
                };
                ctx_binders.push(format!("({} : List ReadRegion)", mem_name));
            }

            let mut ty_parts: Vec<String> = Vec::with_capacity(p + 3);
            ty_parts.push("Nat".to_string());
            for &ty in &blk.params {
                ty_parts.push(lean_ty(ty).to_string());
            }
            if is_state {
                ty_parts.push("List RWRegion".to_string());
            }
            ty_parts.push(ret_ty.to_string());

            if ctx_binders.is_empty() {
                writeln!(
                    s,
                    "@[expose] def {}PureFuelBlk{} : {}",
                    fn_name,
                    bi,
                    ty_parts.join(" → ")
                )
                .unwrap();
            } else {
                writeln!(
                    s,
                    "@[expose] def {}PureFuelBlk{} {} : {}",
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
            if is_state {
                zero_pats.push("_".to_string());
            }
            writeln!(s, "  | {} => none", zero_pats.join(", ")).unwrap();

            let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(p + blk.ops.len());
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
            if is_state {
                let rw_pat = if matches!(blk.term, Term::Unreachable) && !blk_has_load && !blk_has_store {
                    "_rw"
                } else {
                    "rw"
                };
                succ_pats.push(rw_pat.to_string());
            }
            let do_suffix = if blk_has_load || blk_has_store {
                " do"
            } else {
                ""
            };
            writeln!(s, "  | {} =>{}", succ_pats.join(", "), do_suffix).unwrap();
            emit_blk_ops_body(&mut s, "      ", blk, &live, &mut env, is_state)?;

            match &blk.term {
                Term::Ret(vals) => match (is_state, plan.ret_shape) {
                    (true, RetShape::Void) => writeln!(s, "      some rw").unwrap(),
                    (false, RetShape::Void) => unreachable!(),
                    (_, RetShape::SingleI64) => {
                        let (rname, rty) = lookup_env(&env, vals[0])?;
                        if rty != ParamTy::I64 {
                            bail!("--emit-pure: block {} ret value type {:?} != I64", bi, rty);
                        }
                        let r64 = coerce_as64(rname, rty);
                        if is_state {
                            writeln!(s, "      some ({}, rw)", r64).unwrap();
                        } else {
                            writeln!(s, "      some {}", r64).unwrap();
                        }
                    }
                    (_, RetShape::PairI64) => {
                        let (r0name, r0ty) = lookup_env(&env, vals[0])?;
                        let (r1name, r1ty) = lookup_env(&env, vals[1])?;
                        if r0ty != ParamTy::I64 || r1ty != ParamTy::I64 {
                            bail!("--emit-pure: block {} ret pair type != I64", bi);
                        }
                        let r0 = coerce_as64(r0name, r0ty);
                        let r1 = coerce_as64(r1name, r1ty);
                        if is_state {
                            writeln!(s, "      some ({}, {}, rw)", r0, r1).unwrap();
                        } else {
                            writeln!(s, "      some ({}, {})", r0, r1).unwrap();
                        }
                    }
                },
                Term::Jump { target, args } => {
                    let call = fmt_cyclic_block_call(
                        fn_name,
                        *target,
                        args,
                        &ir.blocks[*target].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    writeln!(s, "      {}", call).unwrap();
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_cond(cond, &env)?;
                    let t_call = fmt_cyclic_block_call(
                        fn_name,
                        *t_bid,
                        t_args,
                        &ir.blocks[*t_bid].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    let f_call = fmt_cyclic_block_call(
                        fn_name,
                        *f_bid,
                        f_args,
                        &ir.blocks[*f_bid].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    writeln!(s, "      if {} then", cond_expr).unwrap();
                    writeln!(s, "        {}", t_call).unwrap();
                    writeln!(s, "      else").unwrap();
                    writeln!(s, "        {}", f_call).unwrap();
                }
                Term::Switch { scrut, cases } => {
                    let (sname, sty) = lookup_env(&env, *scrut)?;
                    let scrut_expr = coerce_as64(sname, sty);
                    writeln!(s, "      match {} with", scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        let call = fmt_cyclic_block_call(
                            fn_name,
                            *tgt,
                            args,
                            &ir.blocks[*tgt].params,
                            &env,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                            is_state,
                        )?;
                        writeln!(s, "      | 0x{:x}#64 => {}", k, call).unwrap();
                    }
                    writeln!(s, "      | _ => none").unwrap();
                }
                Term::Unreachable => {
                    writeln!(s, "      none").unwrap();
                }
                other => bail!("--emit-pure: unexpected terminator {:?}", other),
            }
            writeln!(s).unwrap();
            writeln!(
                s,
                "abbrev {}PureFuelBlk{}_zero := @{}PureFuelBlk{}.eq_1\nabbrev {}PureFuelBlk{}_succ := @{}PureFuelBlk{}.eq_2\n",
                fn_name, bi, fn_name, bi, fn_name, bi, fn_name, bi
            )
            .unwrap();

            // Standalone non-mutual `<fn>PureFuelBlk<i>_eq` for acyclic block `bi`.
            let mut thm_binders = vec![
                "(symAddr : SymId → BitVec 64)".to_string(),
                format!("({} : List ReadRegion)", ro_name),
                "(fuel : Nat)".to_string(),
            ];
            let mut call_args = Vec::new();
            if plan.uses_sym {
                call_args.push("symAddr".to_string());
            }
            if plan.uses_mem {
                call_args.push(ro_name.to_string());
            }
            call_args.push("fuel".to_string());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                call_args.push(pname);
            }
            if is_state {
                thm_binders.push("(rw : List RWRegion)".to_string());
                call_args.push("rw".to_string());
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let rw_suffix = if is_state { " rw" } else { "" };
            writeln!(
                s,
                "theorem {}PureFuelBlk{}_eq {} :",
                fn_name,
                bi,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    {} {}IR symAddr {} fuel {} {}{} =",
                eval_fuel, fn_name, ro_name, bi, args_list, rw_suffix
            )
            .unwrap();
            writeln!(
                s,
                "      ({}PureFuelBlk{} {}).map {} := by",
                fn_name,
                bi,
                call_args.join(" "),
                map_fn
            )
            .unwrap();
            writeln!(s, "  cases fuel with").unwrap();
            writeln!(s, "  | zero => rfl").unwrap();
            writeln!(s, "  | succ fuel =>").unwrap();
            let mut lines = vec![
                format!(
                    "rw [{} (blk := {}_ir_{}) rfl, {}PureFuelBlk{}.eq_2]",
                    eval_succ_blk, fn_name, bi, fn_name, bi
                ),
                format!("delta {}_ir_{}", fn_name, bi),
            ];
            let fmt_succ_eq = |tgt: usize| -> String {
                let n_wild = ir.blocks[tgt].params.len() + if is_state { 1 } else { 0 };
                let wilds = if n_wild == 0 {
                    String::new()
                } else {
                    format!(" {}", vec!["_"; n_wild].join(" "))
                };
                format!(
                    "{}PureFuelBlk{}_eq symAddr {} fuel{}",
                    fn_name, tgt, ro_name, wilds
                )
            };
            emit_blk_tv_tactics(
                &mut lines,
                blk,
                ops_tac,
                load_tac,
                load_pair_tac,
                load_d_tac,
                ret_tac,
                term_tac,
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
        // 1. Standalone non-mutual CPS `<fn>Blk<i>Step` and `<fn>Blk<i>Step_eq` for each block.
        let scc_set: BTreeSet<usize> = scc.iter().copied().collect();
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let live = compute_block_liveness(blk);
            let p = blk.params.len();
            let blk_has_load = block_has_load(blk);
            let blk_has_store = block_has_store(blk);
            let blk_uses_sym = block_uses_sym(blk, &live);

            let mut step_binders: Vec<String> = Vec::new();
            if blk_uses_sym {
                step_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            }
            if blk_has_load {
                step_binders.push(format!("({} : List ReadRegion)", ro_name));
            }
            match &blk.term {
                Term::Jump { target, .. } => {
                    let kty = fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty);
                    step_binders.push(format!("(k : {})", kty));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    let kt_ty = fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty);
                    let kf_ty = fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty);
                    step_binders.push(format!("(kt : {})", kt_ty));
                    step_binders.push(format!("(kf : {})", kf_ty));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        let kty = fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty);
                        step_binders.push(format!("(k_b{} : {})", tgt, kty));
                    }
                }
                other => bail!("--emit-pure: unexpected terminator {:?} in cyclic SCC", other),
            }
            let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(p + blk.ops.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                step_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                env.push((pname, ty));
            }
            if is_state {
                step_binders.push("(rw : List RWRegion)".to_string());
            }
            let do_suffix = if blk_has_load || blk_has_store {
                " do"
            } else {
                ""
            };
            let mut blk_buf = String::new();
            writeln!(
                blk_buf,
                "@[expose] def {}Blk{}Step {} : {} :={}",
                fn_name,
                bi,
                step_binders.join(" "),
                ret_ty,
                do_suffix
            )
            .unwrap();
            emit_blk_ops_body(&mut blk_buf, "  ", blk, &live, &mut env, is_state)?;
            match &blk.term {
                Term::Jump { target, args } => {
                    let call = fmt_cps_call(
                        "k",
                        *target,
                        args,
                        &ir.blocks[*target].params,
                        &env,
                        is_state,
                    )?;
                    writeln!(blk_buf, "  {}", call).unwrap();
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_cond(cond, &env)?;
                    let t_call = fmt_cps_call(
                        "kt",
                        *t_bid,
                        t_args,
                        &ir.blocks[*t_bid].params,
                        &env,
                        is_state,
                    )?;
                    let f_call = fmt_cps_call(
                        "kf",
                        *f_bid,
                        f_args,
                        &ir.blocks[*f_bid].params,
                        &env,
                        is_state,
                    )?;
                    writeln!(blk_buf, "  if {} then", cond_expr).unwrap();
                    writeln!(blk_buf, "    {}", t_call).unwrap();
                    writeln!(blk_buf, "  else").unwrap();
                    writeln!(blk_buf, "    {}", f_call).unwrap();
                }
                Term::Switch { scrut, cases } => {
                    let (sname, sty) = lookup_env(&env, *scrut)?;
                    let scrut_expr = coerce_as64(sname, sty);
                    writeln!(blk_buf, "  match {} with", scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        let kname = format!("k_b{}", tgt);
                        let call = fmt_cps_call(
                            &kname,
                            *tgt,
                            args,
                            &ir.blocks[*tgt].params,
                            &env,
                            is_state,
                        )?;
                        writeln!(blk_buf, "  | 0x{:x}#64 => {}", k, call).unwrap();
                    }
                    writeln!(blk_buf, "  | _ => none").unwrap();
                }
                other => bail!("--emit-pure: unexpected terminator {:?} in cyclic SCC", other),
            }
            writeln!(blk_buf).unwrap();

            // Standalone non-mutual `<fn>Blk<i>Step_eq`.
            // In sharded mode (`--shards > 1`), parameterize over `(irFn : IRFn)` and
            // `(hblk : irFn.blocks[bi]? = some <fn>_ir_<bi>)` and omit `private` so each shard
            // compiles completely independently in parallel.
            let ir_expr_owned = format!("{}IR", fn_name);
            let ir_expr: &str = if sharded { "irFn" } else { &ir_expr_owned };
            let mut eq_binders: Vec<String> = Vec::new();
            if sharded {
                eq_binders.push("(irFn : IRFn)".to_string());
                eq_binders.push(format!(
                    "(hblk : irFn.blocks[{}]? = some {}_ir_{})",
                    bi, fn_name, bi
                ));
            }
            eq_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            eq_binders.push(format!("({} : List ReadRegion)", ro_name));
            eq_binders.push("(fuel : Nat)".to_string());
            let mut step_call_args = Vec::new();
            if blk_uses_sym {
                step_call_args.push("symAddr".to_string());
            }
            if blk_has_load {
                step_call_args.push(ro_name.to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => {
                    let kty = fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty);
                    let hk_ty = fmt_cont_ih_ty(
                        ir_expr,
                        eval_fuel,
                        ro_name,
                        *target,
                        &ir.blocks[*target].params,
                        "k",
                        is_state,
                        map_fn,
                    );
                    eq_binders.push(format!("(k : {})", kty));
                    eq_binders.push(format!("(hk : {})", hk_ty));
                    step_call_args.push("k".to_string());
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    let kt_ty = fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty);
                    let kf_ty = fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty);
                    let hkt_ty = fmt_cont_ih_ty(
                        ir_expr,
                        eval_fuel,
                        ro_name,
                        *t_bid,
                        &ir.blocks[*t_bid].params,
                        "kt",
                        is_state,
                        map_fn,
                    );
                    let hkf_ty = fmt_cont_ih_ty(
                        ir_expr,
                        eval_fuel,
                        ro_name,
                        *f_bid,
                        &ir.blocks[*f_bid].params,
                        "kf",
                        is_state,
                        map_fn,
                    );
                    eq_binders.push(format!("(kt : {})", kt_ty));
                    eq_binders.push(format!("(hkt : {})", hkt_ty));
                    eq_binders.push(format!("(kf : {})", kf_ty));
                    eq_binders.push(format!("(hkf : {})", hkf_ty));
                    step_call_args.push("kt".to_string());
                    step_call_args.push("kf".to_string());
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        let kname = format!("k_b{}", tgt);
                        let hkname = format!("hk_b{}", tgt);
                        let kty = fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty);
                        let hk_ty = fmt_cont_ih_ty(
                            ir_expr,
                            eval_fuel,
                            ro_name,
                            tgt,
                            &ir.blocks[tgt].params,
                            &kname,
                            is_state,
                            map_fn,
                        );
                        eq_binders.push(format!("({} : {})", kname, kty));
                        eq_binders.push(format!("({} : {})", hkname, hk_ty));
                        step_call_args.push(kname);
                    }
                }
                _ => unreachable!(),
            }
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                eq_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                step_call_args.push(pname);
            }
            if is_state {
                eq_binders.push("(rw : List RWRegion)".to_string());
                step_call_args.push("rw".to_string());
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let rw_suffix = if is_state { " rw" } else { "" };
            let vis = if sharded { "" } else { "private " };
            writeln!(
                blk_buf,
                "{}theorem {}Blk{}Step_eq {} :",
                vis,
                fn_name,
                bi,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(
                blk_buf,
                "    {} {} symAddr {} (fuel + 1) {} {}{} =",
                eval_fuel, ir_expr, ro_name, bi, args_list, rw_suffix
            )
            .unwrap();
            writeln!(
                blk_buf,
                "      ({}Blk{}Step {}).map {} := by",
                fn_name,
                bi,
                step_call_args.join(" "),
                map_fn
            )
            .unwrap();
            let first_rw = if sharded {
                format!("rw [{} hblk]", eval_succ_blk)
            } else {
                format!("rw [{} (blk := {}_ir_{}) rfl]", eval_succ_blk, fn_name, bi)
            };
            let mut lines = vec![
                first_rw,
                format!("delta {}_ir_{} {}Blk{}Step", fn_name, bi, fn_name, bi),
            ];
            let fmt_k_exact = |name: &str, tgt: usize| -> String {
                let n_wild = ir.blocks[tgt].params.len() + if is_state { 1 } else { 0 };
                if n_wild == 0 {
                    name.to_string()
                } else {
                    format!("{} {}", name, vec!["_"; n_wild].join(" "))
                }
            };
            emit_blk_tv_tactics(
                &mut lines,
                blk,
                ops_tac,
                load_tac,
                load_pair_tac,
                load_d_tac,
                ret_tac,
                term_tac,
                |t| fmt_k_exact("hk", t),
                |t, f| (fmt_k_exact("hkt", t), fmt_k_exact("hkf", f)),
                |t| fmt_k_exact(&format!("hk_b{}", t), t),
            )?;
            for line in &lines {
                writeln!(blk_buf, "  {}", line).unwrap();
            }
            writeln!(blk_buf).unwrap();
            if sharded {
                shard_blks.insert(bi, blk_buf);
            } else {
                s.push_str(&blk_buf);
            }
        }

        // 2. Fuel-indexed cyclic SCC dispatcher.
        // For single-block self-loops (`m == 1`), emit a tiny 1-function `mutual` block.
        // For multi-block cyclic SCCs (`m > 1`), bundle block functions in a flat record
        // `<fn>Scc<s>Fns` recursed by a single non-mutual `<fn>Scc<s>Run : Nat → Fns` so Lean
        // uses plain `Nat.rec` (O(m) compile time, zero `mutual`/`brecOn`/`mkEqns` blowup).
        let scc_fns_name = format!("{}Scc{}Fns", fn_name, cyclic_scc_idx);
        let scc_run_name = format!("{}Scc{}Run", fn_name, cyclic_scc_idx);
        let mut ctx_binders: Vec<String> = Vec::new();
        let mut ctx_args: Vec<String> = Vec::new();
        if plan.uses_sym {
            ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            ctx_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            ctx_binders.push(format!("({} : List ReadRegion)", ro_name));
            ctx_args.push(ro_name.to_string());
        }
        let ctx_binders_prefix = if ctx_binders.is_empty() {
            String::new()
        } else {
            format!("{} ", ctx_binders.join(" "))
        };
        let ctx_args_prefix = if ctx_args.is_empty() {
            String::new()
        } else {
            format!("{} ", ctx_args.join(" "))
        };

        if scc.len() == 1 {
            writeln!(s, "mutual").unwrap();
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let live = compute_block_liveness(blk);
            let p = blk.params.len();
            let blk_has_load = block_has_load(blk);
            let blk_has_store = is_state && block_has_store(blk);

            let mut ty_parts: Vec<String> = Vec::with_capacity(p + 3);
            ty_parts.push("Nat".to_string());
            for &ty in &blk.params {
                ty_parts.push(lean_ty(ty).to_string());
            }
            if is_state {
                ty_parts.push("List RWRegion".to_string());
            }
            ty_parts.push(ret_ty.to_string());

            writeln!(
                s,
                "@[expose] def {}PureFuelBlk{} {}: {}",
                fn_name,
                bi,
                ctx_binders_prefix,
                ty_parts.join(" → ")
            )
            .unwrap();
            let mut zero_pats = vec!["0".to_string()];
            for _ in 0..p {
                zero_pats.push("_".to_string());
            }
            if is_state {
                zero_pats.push("_".to_string());
            }
            writeln!(s, "  | {} => none", zero_pats.join(", ")).unwrap();

            let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(p + blk.ops.len());
            let mut succ_pats = vec!["fuel + 1".to_string()];
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                succ_pats.push(pname.clone());
                env.push((pname, ty));
            }
            if is_state {
                succ_pats.push("rw".to_string());
            }
            let do_suffix = if blk_has_load || blk_has_store {
                " do"
            } else {
                ""
            };
            writeln!(s, "  | {} =>{}", succ_pats.join(", "), do_suffix).unwrap();
            emit_blk_ops_body(&mut s, "      ", blk, &live, &mut env, is_state)?;
            match &blk.term {
                Term::Jump { target, args } => {
                    let call = fmt_cyclic_block_call(
                        fn_name,
                        *target,
                        args,
                        &ir.blocks[*target].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    writeln!(s, "      {}", call).unwrap();
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_cond(cond, &env)?;
                    let t_call = fmt_cyclic_block_call(
                        fn_name,
                        *t_bid,
                        t_args,
                        &ir.blocks[*t_bid].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    let f_call = fmt_cyclic_block_call(
                        fn_name,
                        *f_bid,
                        f_args,
                        &ir.blocks[*f_bid].params,
                        &env,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                        is_state,
                    )?;
                    writeln!(s, "      if {} then", cond_expr).unwrap();
                    writeln!(s, "        {}", t_call).unwrap();
                    writeln!(s, "      else").unwrap();
                    writeln!(s, "        {}", f_call).unwrap();
                }
                Term::Switch { scrut, cases } => {
                    let (sname, sty) = lookup_env(&env, *scrut)?;
                    let scrut_expr = coerce_as64(sname, sty);
                    writeln!(s, "      match {} with", scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        let call = fmt_cyclic_block_call(
                            fn_name,
                            *tgt,
                            args,
                            &ir.blocks[*tgt].params,
                            &env,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                            is_state,
                        )?;
                        writeln!(s, "      | 0x{:x}#64 => {}", k, call).unwrap();
                    }
                    writeln!(s, "      | _ => none").unwrap();
                }
                _ => unreachable!(),
            }
            writeln!(s, "end\n").unwrap();
            writeln!(
                s,
                "abbrev {}PureFuelBlk{}_zero := @{}PureFuelBlk{}.eq_1\nabbrev {}PureFuelBlk{}_succ := @{}PureFuelBlk{}.eq_2\n",
                fn_name, bi, fn_name, bi, fn_name, bi, fn_name, bi
            )
            .unwrap();
        } else {
            writeln!(s, "structure {} where", scc_fns_name).unwrap();
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut ty_parts: Vec<String> = Vec::with_capacity(blk.params.len() + 2);
                for &ty in &blk.params {
                    ty_parts.push(lean_ty(ty).to_string());
                }
                if is_state {
                    ty_parts.push("List RWRegion".to_string());
                }
                ty_parts.push(ret_ty.to_string());
                writeln!(s, "  f{} : {}", bi, ty_parts.join(" → ")).unwrap();
            }
            writeln!(s).unwrap();

            writeln!(
                s,
                "@[expose] def {} {}: Nat → {}",
                scc_run_name, ctx_binders_prefix, scc_fns_name
            )
            .unwrap();
            writeln!(s, "  | 0 => {{").unwrap();
            for &bi in scc {
                let nbinders = ir.blocks[bi].params.len() + if is_state { 1 } else { 0 };
                if nbinders == 0 {
                    writeln!(s, "      f{} := none", bi).unwrap();
                } else {
                    writeln!(
                        s,
                        "      f{} := fun {} => none",
                        bi,
                        vec!["_"; nbinders].join(" ")
                    )
                    .unwrap();
                }
            }
            writeln!(s, "    }}").unwrap();
            writeln!(s, "  | fuel + 1 =>").unwrap();
            writeln!(
                s,
                "    let prev := {} {}fuel",
                scc_run_name, ctx_args_prefix
            )
            .unwrap();
            writeln!(s, "    {{").unwrap();
            let fmt_scc_cont = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("prev.f{}", tgt)
                } else {
                    fmt_blk_partial_call(fn_name, tgt, plan.uses_sym, plan.uses_mem, ro_name)
                }
            };
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let live = compute_block_liveness(blk);
                let blk_has_load = block_has_load(blk);
                let blk_uses_sym = block_uses_sym(blk, &live);
                let mut step_args = Vec::new();
                if blk_uses_sym {
                    step_args.push("symAddr".to_string());
                }
                if blk_has_load {
                    step_args.push(ro_name.to_string());
                }
                match &blk.term {
                    Term::Jump { target, .. } => {
                        step_args.push(fmt_scc_cont(*target));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        step_args.push(fmt_scc_cont(*t_bid));
                        step_args.push(fmt_scc_cont(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            step_args.push(fmt_scc_cont(tgt));
                        }
                    }
                    _ => unreachable!(),
                }
                writeln!(
                    s,
                    "      f{} := {}Blk{}Step {}",
                    bi,
                    fn_name,
                    bi,
                    step_args.join(" ")
                )
                .unwrap();
            }
            writeln!(s, "    }}\n").unwrap();

            for &bi in scc {
                writeln!(
                    s,
                    "@[expose] def {}PureFuelBlk{} {}(fuel : Nat) := ({} {}fuel).f{}",
                    fn_name, bi, ctx_binders_prefix, scc_run_name, ctx_args_prefix, bi
                )
                .unwrap();
            }
            // Emit `_zero` and `_succ` unfolding lemmas after all SCC block wrappers are declared.
            // Deriving `_succ` via `Eq.trans rfl (BlkStep.eq_1 ...)` keeps the exact zeta-reduced
            // RHS Lean's own equation generator produces for `BlkStep` with O(1) output size.
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let live = compute_block_liveness(blk);
                let blk_has_load = block_has_load(blk);
                let blk_uses_sym = block_uses_sym(blk, &live);
                let mut eq1_binders: Vec<String> = ctx_binders.clone();
                let mut eq2_binders: Vec<String> = ctx_binders.clone();
                eq2_binders.push("(fuel : Nat)".to_string());
                let mut lhs_args: Vec<String> = Vec::with_capacity(blk.params.len() + 1);
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let pname = format!("p{}", pi);
                    let binder = format!("({} : {})", pname, lean_ty(ty));
                    eq1_binders.push(binder.clone());
                    eq2_binders.push(binder);
                    lhs_args.push(pname);
                }
                if is_state {
                    eq1_binders.push("(rw : List RWRegion)".to_string());
                    eq2_binders.push("(rw : List RWRegion)".to_string());
                    lhs_args.push("rw".to_string());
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
                if blk_uses_sym {
                    step_args.push("symAddr".to_string());
                }
                if blk_has_load {
                    step_args.push(ro_name.to_string());
                }
                match &blk.term {
                    Term::Jump { target, .. } => {
                        step_args.push(fmt_blk_partial_call(
                            fn_name,
                            *target,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        step_args.push(fmt_blk_partial_call(
                            fn_name,
                            *t_bid,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                        step_args.push(fmt_blk_partial_call(
                            fn_name,
                            *f_bid,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            step_args.push(fmt_blk_partial_call(
                                fn_name,
                                tgt,
                                plan.uses_sym,
                                plan.uses_mem,
                                ro_name,
                            ));
                        }
                    }
                    _ => unreachable!(),
                }
                let step_args_str = step_args.join(" ");
                writeln!(
                    s,
                    "theorem {}PureFuelBlk{}_zero{} :\n    {}PureFuelBlk{} {}0{} = none := rfl",
                    fn_name, bi, eq1_binders_str, fn_name, bi, ctx_args_prefix, lhs_tail
                )
                .unwrap();
                writeln!(
                    s,
                    "abbrev {}PureFuelBlk{}_succ {} :=\n    Eq.trans (rfl : {}PureFuelBlk{} {}(fuel + 1){} = {}Blk{}Step {}{}) ({}Blk{}Step.eq_1 {}{})",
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
        }

        // 3. 1-line-per-block `induction fuel` theorem for this cyclic SCC only.
        // For multi-block SCCs (`m > 1`), use a flat `Prop` structure instead of an `m`-deep
        // right-nested `And` chain so elaboration and projections stay strictly O(m).
        let scc_thm_name = format!("{}PureFuelScc{}_eq", fn_name, cyclic_scc_idx);
        let scc_inv_name = format!("{}Scc{}Inv", fn_name, cyclic_scc_idx);
        let m = scc.len();
        let mut scc_eq_props: Vec<String> = Vec::with_capacity(m);
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut blk_binders = Vec::new();
            let mut call_args = Vec::new();
            if plan.uses_sym {
                call_args.push("symAddr".to_string());
            }
            if plan.uses_mem {
                call_args.push(ro_name.to_string());
            }
            call_args.push("fuel".to_string());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                blk_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                call_args.push(pname);
            }
            if is_state {
                blk_binders.push("(rw : List RWRegion)".to_string());
                call_args.push("rw".to_string());
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let rw_suffix = if is_state { " rw" } else { "" };
            let lhs = format!(
                "{} {}IR symAddr {} fuel {} {}{}",
                eval_fuel, fn_name, ro_name, bi, args_list, rw_suffix
            );
            let rhs = format!(
                "({}PureFuelBlk{} {}).map {}",
                fn_name,
                bi,
                call_args.join(" "),
                map_fn
            );
            let prop = if blk_binders.is_empty() {
                format!("{} = {}", lhs, rhs)
            } else {
                format!("∀ {}, {} = {}", blk_binders.join(" "), lhs, rhs)
            };
            scc_eq_props.push(prop);
        }

        if m > 1 {
            writeln!(
                s,
                "private structure {} (symAddr : SymId → BitVec 64) ({} : List ReadRegion) (fuel : Nat) : Prop where",
                scc_inv_name, ro_name
            )
            .unwrap();
            for (&bi, prop) in scc.iter().zip(scc_eq_props.iter()) {
                writeln!(s, "  h{} : {}", bi, prop).unwrap();
            }
            writeln!(s).unwrap();
            writeln!(
                s,
                "private theorem {} (symAddr : SymId → BitVec 64) ({} : List ReadRegion) (fuel : Nat) :",
                scc_thm_name, ro_name
            )
            .unwrap();
            writeln!(s, "    {} symAddr {} fuel := by", scc_inv_name, ro_name).unwrap();
        } else {
            writeln!(
                s,
                "private theorem {} (symAddr : SymId → BitVec 64) ({} : List ReadRegion)",
                scc_thm_name, ro_name
            )
            .unwrap();
            writeln!(s, "    (fuel : Nat) :").unwrap();
            writeln!(s, "    ({}) := by", scc_eq_props[0]).unwrap();
        }

        let mut scc_has_in_pred: BTreeSet<usize> = BTreeSet::new();
        for &bi in scc {
            match &ir.blocks[bi].term {
                Term::Jump { target, .. } => {
                    if scc_set.contains(target) {
                        scc_has_in_pred.insert(*target);
                    }
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    if scc_set.contains(t_bid) {
                        scc_has_in_pred.insert(*t_bid);
                    }
                    if scc_set.contains(f_bid) {
                        scc_has_in_pred.insert(*f_bid);
                    }
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        if scc_set.contains(&tgt) {
                            scc_has_in_pred.insert(tgt);
                        }
                    }
                }
                _ => {}
            }
        }

        writeln!(s, "  induction fuel with").unwrap();
        let zero_terms: Vec<String> = scc
            .iter()
            .map(|&bi| {
                let nbinders = ir.blocks[bi].params.len() + if is_state { 1 } else { 0 };
                if nbinders == 0 {
                    "rfl".to_string()
                } else {
                    format!("fun {} => rfl", vec!["_"; nbinders].join(" "))
                }
            })
            .collect();

        let fmt_scc_ih = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                if m == 1 {
                    format!("ih{}", tgt)
                } else {
                    format!("ih.h{}", tgt)
                }
            } else {
                format!("({}PureFuelBlk{}_eq symAddr {} fuel)", fn_name, tgt, ro_name)
            }
        };

        if m == 1 {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            writeln!(s, "  | zero => exact {}", zero_terms[0]).unwrap();
            let ih_name = if scc_has_in_pred.contains(&bi) {
                format!("ih{}", bi)
            } else {
                "_".to_string()
            };
            writeln!(s, "  | succ fuel {} =>", ih_name).unwrap();
            let mut intro_names: Vec<String> = (0..blk.params.len())
                .map(|pi| format!("p{}", pi))
                .collect();
            if is_state {
                intro_names.push("rw".to_string());
            }
            let mut step_eq_args: Vec<String> = Vec::new();
            if sharded {
                step_eq_args.push(format!("{}IR", fn_name));
                step_eq_args.push("rfl".to_string());
            }
            step_eq_args.push("symAddr".to_string());
            step_eq_args.push(ro_name.to_string());
            step_eq_args.push("fuel".to_string());
            match &blk.term {
                Term::Jump { target, .. } => {
                    step_eq_args.push(fmt_blk_partial_call(
                        fn_name,
                        *target,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                    ));
                    step_eq_args.push(fmt_scc_ih(*target));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    step_eq_args.push(fmt_blk_partial_call(
                        fn_name,
                        *t_bid,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                    ));
                    step_eq_args.push(fmt_scc_ih(*t_bid));
                    step_eq_args.push(fmt_blk_partial_call(
                        fn_name,
                        *f_bid,
                        plan.uses_sym,
                        plan.uses_mem,
                        ro_name,
                    ));
                    step_eq_args.push(fmt_scc_ih(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        step_eq_args.push(fmt_blk_partial_call(
                            fn_name,
                            tgt,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                        step_eq_args.push(fmt_scc_ih(tgt));
                    }
                }
                _ => unreachable!(),
            }
            for name in &intro_names {
                step_eq_args.push(name.clone());
            }
            if !intro_names.is_empty() {
                writeln!(s, "      intro {}", intro_names.join(" ")).unwrap();
            }
            writeln!(
                s,
                "      rw [{}PureFuelBlk{}.eq_2]; exact {}Blk{}Step_eq {}",
                fn_name,
                bi,
                fn_name,
                bi,
                step_eq_args.join(" ")
            )
            .unwrap();
        } else {
            writeln!(s, "  | zero => exact {{").unwrap();
            for (&bi, zt) in scc.iter().zip(zero_terms.iter()) {
                writeln!(s, "      h{} := {}", bi, zt).unwrap();
            }
            writeln!(s, "    }}").unwrap();
            writeln!(s, "  | succ fuel ih => exact {{").unwrap();
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut step_eq_args: Vec<String> = Vec::new();
                if sharded {
                    step_eq_args.push(format!("{}IR", fn_name));
                    step_eq_args.push("rfl".to_string());
                }
                step_eq_args.push("symAddr".to_string());
                step_eq_args.push(ro_name.to_string());
                step_eq_args.push("fuel".to_string());
                match &blk.term {
                    Term::Jump { target, .. } => {
                        step_eq_args.push(fmt_blk_partial_call(
                            fn_name,
                            *target,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                        step_eq_args.push(fmt_scc_ih(*target));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        step_eq_args.push(fmt_blk_partial_call(
                            fn_name,
                            *t_bid,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                        step_eq_args.push(fmt_scc_ih(*t_bid));
                        step_eq_args.push(fmt_blk_partial_call(
                            fn_name,
                            *f_bid,
                            plan.uses_sym,
                            plan.uses_mem,
                            ro_name,
                        ));
                        step_eq_args.push(fmt_scc_ih(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            step_eq_args.push(fmt_blk_partial_call(
                                fn_name,
                                tgt,
                                plan.uses_sym,
                                plan.uses_mem,
                                ro_name,
                            ));
                            step_eq_args.push(fmt_scc_ih(tgt));
                        }
                    }
                    _ => unreachable!(),
                }
                writeln!(
                    s,
                    "      h{} := {}Blk{}Step_eq {}",
                    bi,
                    fn_name,
                    bi,
                    step_eq_args.join(" ")
                )
                .unwrap();
            }
            writeln!(s, "    }}").unwrap();
        }
        writeln!(s).unwrap();

        // 4. Public per-block projection theorems `<fn>PureFuelBlk<bi>_eq` for this SCC.
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut thm_binders = vec![
                "(symAddr : SymId → BitVec 64)".to_string(),
                format!("({} : List ReadRegion)", ro_name),
                "(fuel : Nat)".to_string(),
            ];
            let mut call_args = Vec::new();
            let mut proj_args = Vec::new();
            if plan.uses_sym {
                call_args.push("symAddr".to_string());
            }
            if plan.uses_mem {
                call_args.push(ro_name.to_string());
            }
            call_args.push("fuel".to_string());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                call_args.push(pname.clone());
                proj_args.push(pname);
            }
            if is_state {
                thm_binders.push("(rw : List RWRegion)".to_string());
                call_args.push("rw".to_string());
                proj_args.push("rw".to_string());
            }
            let args_list = fmt_val_list(&blk.params, "p");
            let rw_suffix = if is_state { " rw" } else { "" };
            let proj = if m == 1 {
                format!("{} symAddr {} fuel", scc_thm_name, ro_name)
            } else {
                format!("({} symAddr {} fuel).h{}", scc_thm_name, ro_name, bi)
            };
            let body = if proj_args.is_empty() {
                proj
            } else {
                format!("{} {}", proj, proj_args.join(" "))
            };
            writeln!(
                s,
                "theorem {}PureFuelBlk{}_eq {} :",
                fn_name,
                bi,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    {} {}IR symAddr {} fuel {} {}{} =",
                eval_fuel, fn_name, ro_name, bi, args_list, rw_suffix
            )
            .unwrap();
            writeln!(
                s,
                "      ({}PureFuelBlk{} {}).map {} :=",
                fn_name,
                bi,
                call_args.join(" "),
                map_fn
            )
            .unwrap();
            writeln!(s, "  {}\n", body).unwrap();
        }
        cyclic_scc_idx += 1;
    }

    // Top-level `<fn>PureFuel` delegating to `<fn>PureFuelBlk<entry>` + `<fn>_noAllocas`.
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if plan.uses_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_call_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        top_binders.push(format!("({} : List ReadRegion)", ro_name));
        top_call_args.push(ro_name.to_string());
    }
    top_binders.push("(fuel : Nat)".to_string());
    top_call_args.push("fuel".to_string());
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname);
    }
    if is_state {
        top_binders.push("(rw : List RWRegion)".to_string());
        top_call_args.push("rw".to_string());
    }

    writeln!(
        s,
        "@[expose] def {}PureFuel {} : {} :=",
        fn_name,
        top_binders.join(" "),
        ret_ty
    )
    .unwrap();
    writeln!(
        s,
        "  {}PureFuelBlk{} {}\n",
        fn_name,
        ir.entry,
        top_call_args.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_noAllocas : {}IR.allocas = [] := rfl\n",
        fn_name, fn_name
    )
    .unwrap();

    let _ = n;

    // 5. Public top-level `<fn>PureFuel_eq` and `<fn>PureFuel_eq_some`.
    let mut eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        format!("({} : List ReadRegion)", ro_name),
        "(fuel : Nat)".to_string(),
    ];
    let mut entry_eq_args = vec![
        "symAddr".to_string(),
        ro_name.to_string(),
        "fuel".to_string(),
    ];
    let mut top_pure_args = Vec::new();
    if plan.uses_sym {
        top_pure_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        top_pure_args.push(ro_name.to_string());
    }
    top_pure_args.push("fuel".to_string());
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        entry_eq_args.push(aname.clone());
        top_pure_args.push(aname);
    }
    if is_state {
        eq_binders.push("(rw : List RWRegion)".to_string());
        entry_eq_args.push("rw".to_string());
        top_pure_args.push("rw".to_string());
    }

    let top_pure_call = format!("{}PureFuel {}", fn_name, top_pure_args.join(" "));
    let top_args_list = fmt_val_list(&ir.params, "a");
    let rw_suffix = if is_state { " rw" } else { "" };

    writeln!(
        s,
        "theorem {}PureFuel_eq {} :",
        fn_name,
        eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    {} {}IR symAddr {} fuel {}IR.entry {}{} =",
        eval_fuel, fn_name, ro_name, fn_name, top_args_list, rw_suffix
    )
    .unwrap();
    writeln!(s, "      ({}).map {} :=", top_pure_call, map_fn).unwrap();
    writeln!(
        s,
        "  {}PureFuelBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        entry_eq_args.join(" ")
    )
    .unwrap();

    match (is_state, plan.ret_shape) {
        (false, RetShape::SingleI64) => {
            writeln!(
                s,
                "theorem {}PureFuel_eq_some {} {{r : BitVec 64}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some r) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalPureFuel {}IR symAddr mem fuel {}IR.entry {} = some [.i64 r] := by",
                fn_name, fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}PureFuel_eq, h]; rfl\n", fn_name).unwrap();
        }
        (false, RetShape::PairI64) => {
            writeln!(
                s,
                "theorem {}PureFuel_eq_some {} {{r0 r1 : BitVec 64}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some (r0, r1)) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalPureFuel {}IR symAddr mem fuel {}IR.entry {} = some [.i64 r0, .i64 r1] := by",
                fn_name, fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}PureFuel_eq, h]; rfl\n", fn_name).unwrap();
        }
        (false, RetShape::Void) => unreachable!(),
        (true, RetShape::Void) => {
            writeln!(
                s,
                "theorem {}PureFuel_eq_some {} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some rw') :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalStateFuel {}IR symAddr ro fuel {}IR.entry {} rw = some ([], rw') := by",
                fn_name, fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}PureFuel_eq, h]; rfl\n", fn_name).unwrap();
        }
        (true, RetShape::SingleI64) => {
            writeln!(
                s,
                "theorem {}PureFuel_eq_some {} {{r : BitVec 64}} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some (r, rw')) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalStateFuel {}IR symAddr ro fuel {}IR.entry {} rw = some ([.i64 r], rw') := by",
                fn_name, fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}PureFuel_eq, h]; rfl\n", fn_name).unwrap();
        }
        (true, RetShape::PairI64) => {
            writeln!(
                s,
                "theorem {}PureFuel_eq_some {} {{r0 r1 : BitVec 64}} {{rw' : List RWRegion}}",
                fn_name,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    (h : {} = some (r0, r1, rw')) :", top_pure_call).unwrap();
            writeln!(
                s,
                "    evalStateFuel {}IR symAddr ro fuel {}IR.entry {} rw = some ([.i64 r0, .i64 r1], rw') := by",
                fn_name, fn_name, top_args_list
            )
            .unwrap();
            writeln!(s, "  rw [{}PureFuel_eq, h]; rfl\n", fn_name).unwrap();
        }
    }

    Ok((s, shard_blks))
}

/// Emit per-block shallow pure/state Lean 4 definitions (`<fn>PureBlk<bi>` in reverse topological
/// order for acyclic functions, or fuel-indexed `<fn>PureFuelBlk<bi>` for cyclic functions),
/// top-level `<fn>Pure` / `<fn>PureFuel`, and O(N) translation-validation theorems.
pub fn emit_pure_section(fn_name: &str, ir: &IrFn) -> Result<PureEmitOutput> {
    emit_pure_section_with_sharding(fn_name, ir, false)
}

#[allow(clippy::too_many_arguments)]
fn fmt_acyclic_cont_ih_ty(
    ir_expr: &str,
    eval_fuel: &str,
    ro_name: &str,
    target: usize,
    params: &[ParamTy],
    k_name: &str,
    is_state: bool,
    is_monadic: bool,
    map_fn: &str,
) -> String {
    if is_monadic {
        return fmt_cont_ih_ty(
            ir_expr, eval_fuel, ro_name, target, params, k_name, is_state, map_fn,
        );
    }
    let mut binders = Vec::new();
    let mut k_args = Vec::new();
    for (pi, &ty) in params.iter().enumerate() {
        let pname = format!("q{}", pi);
        binders.push(format!("({} : {})", pname, lean_ty(ty)));
        k_args.push(pname);
    }
    let args_list = fmt_val_list(params, "q");
    let k_call = if k_args.is_empty() {
        k_name.to_string()
    } else {
        format!("{} {}", k_name, k_args.join(" "))
    };
    let eq = format!(
        "{} {} symAddr {} fuel {} {} = some [.i64 ({})]",
        eval_fuel, ir_expr, ro_name, target, args_list, k_call
    );
    if binders.is_empty() {
        eq
    } else {
        format!("∀ {}, {}", binders.join(" "), eq)
    }
}

/// Emit an acyclic function in sharded mode (`--shards > 1`), placing per-block CPS
/// `<fn>Blk<i>Step` + `<fn>Blk<i>Step_eq` definitions into `shard_blks` so `Shard0..Shard{N-1}`
/// compile all block translation-validation proofs in parallel while `<Out>.lean` only wires
/// 1-line `<fn>PureBlk<i>` wrappers and 1-line `<fn>PureBlk<i>_eq` term proofs.
fn emit_acyclic_sharded_section(
    fn_name: &str,
    ir: &IrFn,
    plan: &PurePlan,
    is_state: bool,
) -> Result<(String, BTreeMap<usize, String>)> {
    let mut s = String::new();
    let mut shard_blks: BTreeMap<usize, String> = BTreeMap::new();

    let is_monadic = is_state
        || plan.uses_mem
        || plan.uses_sym
        || plan.ret_shape == RetShape::PairI64
        || plan.has_unreachable;
    let ro_name = if is_state { "ro" } else { "mem" };
    let unused_ro_name = if is_state { "_ro" } else { "_mem" };
    let eval_fuel = if is_state {
        "evalStateFuel"
    } else {
        "evalPureFuel"
    };
    let eval_succ_blk = if is_state {
        "evalStateFuel_succ_blk"
    } else {
        "evalPureFuel_succ_blk"
    };
    let ops_tac = if is_state {
        "ir_state_blk_ops"
    } else {
        "ir_pure_blk_ops"
    };
    let load_tac = if is_state {
        "ir_state_blk_load"
    } else {
        "ir_pure_blk_load"
    };
    let load_pair_tac = if is_state {
        "ir_state_blk_loadPair64"
    } else {
        "ir_pure_blk_loadPair64"
    };
    let load_d_tac = if is_state {
        "ir_state_blk_loadD"
    } else {
        "ir_pure_blk_loadD"
    };
    let ret_tac = if is_state {
        "ir_state_blk_ret"
    } else {
        "ir_pure_blk_ret"
    };
    let term_tac = if is_state {
        "ir_state_blk_term"
    } else {
        "ir_pure_blk_term"
    };

    let ret_ty = match (is_state, is_monadic, plan.ret_shape) {
        (true, _, RetShape::Void) => "Option (List RWRegion)",
        (true, _, RetShape::SingleI64) => "Option (BitVec 64 × List RWRegion)",
        (true, _, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
        (false, false, RetShape::SingleI64) => "BitVec 64",
        (false, true, RetShape::SingleI64) => "Option (BitVec 64)",
        (false, true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        _ => unreachable!(),
    };
    let map_fn = match (is_state, plan.ret_shape) {
        (true, RetShape::Void) => "(fun rw' => (([] : List Val), rw'))",
        (true, RetShape::SingleI64) => "(fun p => ([Val.i64 p.1], p.2))",
        (true, RetShape::PairI64) => "(fun p => ([Val.i64 p.1, Val.i64 p.2.1], p.2.2))",
        (false, RetShape::SingleI64) => "(fun r => [Val.i64 r])",
        (false, RetShape::PairI64) => "(fun p => [Val.i64 p.1, Val.i64 p.2])",
        (false, RetShape::Void) => unreachable!(),
    };
    let fmt_rhs = |expr: &str| -> String {
        if is_monadic {
            format!("({}).map {}", expr, map_fn)
        } else {
            format!("some [.i64 ({})]", expr)
        }
    };

    // 1. Per-block standalone CPS `<fn>Blk<i>Step` + `<fn>Blk<i>Step_eq` into `shard_blks`.
    for bi in 0..ir.blocks.len() {
        let blk = &ir.blocks[bi];
        let live = compute_block_liveness(blk);
        let p = blk.params.len();
        let blk_has_load = block_has_load(blk);
        let blk_has_store = block_has_store(blk);
        let blk_uses_sym = block_uses_sym(blk, &live);

        let mut step_binders: Vec<String> = Vec::new();
        if blk_uses_sym {
            step_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        }
        if blk_has_load {
            step_binders.push(format!("({} : List ReadRegion)", ro_name));
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                let kty = fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty);
                step_binders.push(format!("(k : {})", kty));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                let kt_ty = fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty);
                let kf_ty = fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty);
                step_binders.push(format!("(kt : {})", kt_ty));
                step_binders.push(format!("(kf : {})", kf_ty));
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    let kty = fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty);
                    step_binders.push(format!("(k_b{} : {})", tgt, kty));
                }
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(p + blk.ops.len());
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = if live[pi] {
                format!("p{}", pi)
            } else {
                format!("_p{}", pi)
            };
            step_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push((pname, ty));
        }
        if is_state {
            let rw_name = if matches!(blk.term, Term::Unreachable) && !blk_has_load && !blk_has_store {
                "_rw"
            } else {
                "rw"
            };
            step_binders.push(format!("({} : List RWRegion)", rw_name));
        }
        let do_suffix = if blk_has_load || blk_has_store {
            " do"
        } else {
            ""
        };
        let mut blk_buf = String::new();
        if step_binders.is_empty() {
            writeln!(
                blk_buf,
                "@[expose] def {}Blk{}Step : {} :={}",
                fn_name, bi, ret_ty, do_suffix
            )
            .unwrap();
        } else {
            writeln!(
                blk_buf,
                "@[expose] def {}Blk{}Step {} : {} :={}",
                fn_name,
                bi,
                step_binders.join(" "),
                ret_ty,
                do_suffix
            )
            .unwrap();
        }
        emit_blk_ops_body(&mut blk_buf, "  ", blk, &live, &mut env, is_state)?;
        match &blk.term {
            Term::Ret(vals) => match (is_state, is_monadic, plan.ret_shape) {
                (true, _, RetShape::Void) => writeln!(blk_buf, "  some rw").unwrap(),
                (true, _, RetShape::SingleI64) => {
                    let (rname, rty) = lookup_env(&env, vals[0])?;
                    if rty != ParamTy::I64 {
                        bail!("--emit-pure: block {} ret value type {:?} != I64", bi, rty);
                    }
                    writeln!(blk_buf, "  some ({}, rw)", coerce_as64(rname, rty)).unwrap();
                }
                (true, _, RetShape::PairI64) => {
                    let (r0name, r0ty) = lookup_env(&env, vals[0])?;
                    let (r1name, r1ty) = lookup_env(&env, vals[1])?;
                    if r0ty != ParamTy::I64 || r1ty != ParamTy::I64 {
                        bail!("--emit-pure: block {} ret pair type != I64", bi);
                    }
                    writeln!(
                        blk_buf,
                        "  some ({}, {}, rw)",
                        coerce_as64(r0name, r0ty),
                        coerce_as64(r1name, r1ty)
                    )
                    .unwrap();
                }
                (false, false, RetShape::SingleI64) => {
                    let (rname, rty) = lookup_env(&env, vals[0])?;
                    if rty != ParamTy::I64 {
                        bail!("--emit-pure: block {} ret value type {:?} != I64", bi, rty);
                    }
                    writeln!(blk_buf, "  {}", coerce_as64(rname, rty)).unwrap();
                }
                (false, true, RetShape::SingleI64) => {
                    let (rname, rty) = lookup_env(&env, vals[0])?;
                    if rty != ParamTy::I64 {
                        bail!("--emit-pure: block {} ret value type {:?} != I64", bi, rty);
                    }
                    writeln!(blk_buf, "  some {}", coerce_as64(rname, rty)).unwrap();
                }
                (false, true, RetShape::PairI64) => {
                    let (r0name, r0ty) = lookup_env(&env, vals[0])?;
                    let (r1name, r1ty) = lookup_env(&env, vals[1])?;
                    if r0ty != ParamTy::I64 || r1ty != ParamTy::I64 {
                        bail!("--emit-pure: block {} ret pair type != I64", bi);
                    }
                    writeln!(
                        blk_buf,
                        "  some ({}, {})",
                        coerce_as64(r0name, r0ty),
                        coerce_as64(r1name, r1ty)
                    )
                    .unwrap();
                }
                _ => unreachable!(),
            },
            Term::Jump { target, args } => {
                let call = fmt_cps_call(
                    "k",
                    *target,
                    args,
                    &ir.blocks[*target].params,
                    &env,
                    is_state,
                )?;
                writeln!(blk_buf, "  {}", call).unwrap();
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_expr = emit_cond(cond, &env)?;
                let t_call = fmt_cps_call(
                    "kt",
                    *t_bid,
                    t_args,
                    &ir.blocks[*t_bid].params,
                    &env,
                    is_state,
                )?;
                let f_call = fmt_cps_call(
                    "kf",
                    *f_bid,
                    f_args,
                    &ir.blocks[*f_bid].params,
                    &env,
                    is_state,
                )?;
                writeln!(blk_buf, "  if {} then", cond_expr).unwrap();
                writeln!(blk_buf, "    {}", t_call).unwrap();
                writeln!(blk_buf, "  else").unwrap();
                writeln!(blk_buf, "    {}", f_call).unwrap();
            }
            Term::Switch { scrut, cases } => {
                let (sname, sty) = lookup_env(&env, *scrut)?;
                let scrut_expr = coerce_as64(sname, sty);
                writeln!(blk_buf, "  match {} with", scrut_expr).unwrap();
                for (k, tgt, args) in cases {
                    let kname = format!("k_b{}", tgt);
                    let call = fmt_cps_call(
                        &kname,
                        *tgt,
                        args,
                        &ir.blocks[*tgt].params,
                        &env,
                        is_state,
                    )?;
                    writeln!(blk_buf, "  | 0x{:x}#64 => {}", k, call).unwrap();
                }
                writeln!(blk_buf, "  | _ => none").unwrap();
            }
            Term::Unreachable => {
                writeln!(blk_buf, "  none").unwrap();
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        writeln!(blk_buf).unwrap();

        // Per-block `<fn>Blk<i>Step_eq` parameterized over `(irFn : IRFn)` and
        // `(hblk : irFn.blocks[bi]? = some <fn>_ir_<bi>)`.
        let mut eq_binders: Vec<String> = vec![
            "(irFn : IRFn)".to_string(),
            format!("(hblk : irFn.blocks[{}]? = some {}_ir_{})", bi, fn_name, bi),
            "(symAddr : SymId → BitVec 64)".to_string(),
            format!("({} : List ReadRegion)", ro_name),
            "(fuel : Nat)".to_string(),
        ];
        let mut step_call_args: Vec<String> = Vec::new();
        if blk_uses_sym {
            step_call_args.push("symAddr".to_string());
        }
        if blk_has_load {
            step_call_args.push(ro_name.to_string());
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                let kty = fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty);
                let hk_ty = fmt_acyclic_cont_ih_ty(
                    "irFn",
                    eval_fuel,
                    ro_name,
                    *target,
                    &ir.blocks[*target].params,
                    "k",
                    is_state,
                    is_monadic,
                    map_fn,
                );
                eq_binders.push(format!("(k : {})", kty));
                eq_binders.push(format!("(hk : {})", hk_ty));
                step_call_args.push("k".to_string());
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                let kt_ty = fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty);
                let kf_ty = fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty);
                let hkt_ty = fmt_acyclic_cont_ih_ty(
                    "irFn",
                    eval_fuel,
                    ro_name,
                    *t_bid,
                    &ir.blocks[*t_bid].params,
                    "kt",
                    is_state,
                    is_monadic,
                    map_fn,
                );
                let hkf_ty = fmt_acyclic_cont_ih_ty(
                    "irFn",
                    eval_fuel,
                    ro_name,
                    *f_bid,
                    &ir.blocks[*f_bid].params,
                    "kf",
                    is_state,
                    is_monadic,
                    map_fn,
                );
                eq_binders.push(format!("(kt : {})", kt_ty));
                eq_binders.push(format!("(hkt : {})", hkt_ty));
                eq_binders.push(format!("(kf : {})", kf_ty));
                eq_binders.push(format!("(hkf : {})", hkf_ty));
                step_call_args.push("kt".to_string());
                step_call_args.push("kf".to_string());
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    let kname = format!("k_b{}", tgt);
                    let hkname = format!("hk_b{}", tgt);
                    let kty = fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty);
                    let hk_ty = fmt_acyclic_cont_ih_ty(
                        "irFn",
                        eval_fuel,
                        ro_name,
                        tgt,
                        &ir.blocks[tgt].params,
                        &kname,
                        is_state,
                        is_monadic,
                        map_fn,
                    );
                    eq_binders.push(format!("({} : {})", kname, kty));
                    eq_binders.push(format!("({} : {})", hkname, hk_ty));
                    step_call_args.push(kname);
                }
            }
            _ => unreachable!(),
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            eq_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            step_call_args.push(pname);
        }
        if is_state {
            eq_binders.push("(rw : List RWRegion)".to_string());
            step_call_args.push("rw".to_string());
        }
        let args_list = fmt_val_list(&blk.params, "p");
        let rw_suffix = if is_state { " rw" } else { "" };
        let step_call = if step_call_args.is_empty() {
            format!("{}Blk{}Step", fn_name, bi)
        } else {
            format!("{}Blk{}Step {}", fn_name, bi, step_call_args.join(" "))
        };
        writeln!(
            blk_buf,
            "theorem {}Blk{}Step_eq {} :",
            fn_name,
            bi,
            eq_binders.join(" ")
        )
        .unwrap();
        writeln!(
            blk_buf,
            "    {} irFn symAddr {} (fuel + 1) {} {}{} =",
            eval_fuel, ro_name, bi, args_list, rw_suffix
        )
        .unwrap();
        writeln!(blk_buf, "      {} := by", fmt_rhs(&step_call)).unwrap();

        let mut lines = vec![
            format!("rw [{} hblk]", eval_succ_blk),
            format!("delta {}_ir_{} {}Blk{}Step", fn_name, bi, fn_name, bi),
        ];
        let fmt_k_exact = |name: &str, tgt: usize| -> String {
            let n_wild = ir.blocks[tgt].params.len() + if is_state { 1 } else { 0 };
            if n_wild == 0 {
                name.to_string()
            } else {
                format!("{} {}", name, vec!["_"; n_wild].join(" "))
            }
        };
        lines.push(ops_tac.to_string());
        for op in &blk.ops {
            match op {
                Op::Load { .. } => lines.push(load_tac.to_string()),
                Op::LoadPair64 { .. } => lines.push(load_pair_tac.to_string()),
                Op::LoadD { .. } => lines.push(load_d_tac.to_string()),
                Op::Store { .. } => lines.push("ir_state_blk_store".to_string()),
                Op::StorePair64 { .. } => lines.push("ir_state_blk_storePair64".to_string()),
                _ => {}
            }
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {
                lines.push(ret_tac.to_string());
            }
            Term::Jump { target, .. } => {
                lines.push(term_tac.to_string());
                lines.push(format!("exact {}", fmt_k_exact("hk", *target)));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                lines.push(term_tac.to_string());
                if is_monadic {
                    lines.push("refine ite_bool_congr_map _ _ _ _ ?_ ?_".to_string());
                } else {
                    lines.push("refine ite_bool_congr_some_i64 _ _ _ ?_ ?_".to_string());
                }
                lines.push(format!("· exact {}", fmt_k_exact("hkt", *t_bid)));
                lines.push(format!("· exact {}", fmt_k_exact("hkf", *f_bid)));
            }
            Term::Switch { cases, .. } => {
                lines.push(term_tac.to_string());
                emit_switch_tv_tactics(&mut lines, cases, |tgt| {
                    fmt_k_exact(&format!("hk_b{}", tgt), tgt)
                });
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        for line in &lines {
            writeln!(blk_buf, "  {}", line).unwrap();
        }
        writeln!(blk_buf).unwrap();
        shard_blks.insert(bi, blk_buf);
    }

    // 2. Top-level assembler `<Out>.lean`: thin 1-line `<fn>PureBlk<i>` wrappers + 1-line proofs.
    writeln!(s, "/-! ## Extracted Readable Shallow View (`--emit-pure`) -/\n").unwrap();

    let fmt_pure_blk_partial = |target: usize| -> String {
        let mut parts = vec![format!("{}PureBlk{}", fn_name, target)];
        if is_state {
            if plan.uses_sym {
                parts.push("symAddr".to_string());
            }
            if plan.uses_mem {
                parts.push(ro_name.to_string());
            }
        } else if is_monadic {
            parts.push("symAddr".to_string());
            parts.push(ro_name.to_string());
        }
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            format!("({})", parts.join(" "))
        }
    };

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_block_liveness(blk);
        let blk_has_load = block_has_load(blk);
        let blk_uses_sym = block_uses_sym(blk, &live);
        let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );

        let mut binders: Vec<String> = Vec::new();
        if is_state {
            if plan.uses_sym {
                let sym_name = if blk_uses_sym || blk_passes_ctx {
                    "symAddr"
                } else {
                    "_symAddr"
                };
                binders.push(format!("({} : SymId → BitVec 64)", sym_name));
            }
            if plan.uses_mem {
                let mem_name = if blk_has_load || blk_passes_ctx {
                    ro_name
                } else {
                    unused_ro_name
                };
                binders.push(format!("({} : List ReadRegion)", mem_name));
            }
        } else if is_monadic {
            let sym_name = if blk_uses_sym || blk_passes_ctx {
                "symAddr"
            } else {
                "_symAddr"
            };
            let mem_name = if blk_has_load || blk_passes_ctx {
                ro_name
            } else {
                unused_ro_name
            };
            binders.push(format!("({} : SymId → BitVec 64)", sym_name));
            binders.push(format!("({} : List ReadRegion)", mem_name));
        }
        let mut call_args: Vec<String> = Vec::new();
        if blk_uses_sym {
            call_args.push("symAddr".to_string());
        }
        if blk_has_load {
            call_args.push(ro_name.to_string());
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                call_args.push(fmt_pure_blk_partial(*target));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                call_args.push(fmt_pure_blk_partial(*t_bid));
                call_args.push(fmt_pure_blk_partial(*f_bid));
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    call_args.push(fmt_pure_blk_partial(tgt));
                }
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            call_args.push(pname);
        }
        if is_state {
            binders.push("(rw : List RWRegion)".to_string());
            call_args.push("rw".to_string());
        }
        if binders.is_empty() {
            writeln!(s, "@[expose] def {}PureBlk{} : {} :=", fn_name, bi, ret_ty).unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}PureBlk{} {} : {} :=",
                fn_name,
                bi,
                binders.join(" "),
                ret_ty
            )
            .unwrap();
        }
        if call_args.is_empty() {
            writeln!(s, "  {}Blk{}Step\n", fn_name, bi).unwrap();
        } else {
            writeln!(s, "  {}Blk{}Step {}\n", fn_name, bi, call_args.join(" ")).unwrap();
        }
    }

    // Top-level `<fn>Pure` delegating to `<fn>PureBlk<entry>`.
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if is_state {
        if plan.uses_sym {
            top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            top_call_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            top_binders.push("(ro : List ReadRegion)".to_string());
            top_call_args.push("ro".to_string());
        }
    } else if is_monadic {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_binders.push("(mem : List ReadRegion)".to_string());
        top_call_args.push("symAddr".to_string());
        top_call_args.push("mem".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname);
    }
    if is_state {
        top_binders.push("(rw : List RWRegion)".to_string());
        top_call_args.push("rw".to_string());
    }
    let entry_call = if top_call_args.is_empty() {
        format!("{}PureBlk{}", fn_name, ir.entry)
    } else {
        format!(
            "{}PureBlk{} {}",
            fn_name,
            ir.entry,
            top_call_args.join(" ")
        )
    };
    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}Pure : {} :=", fn_name, ret_ty).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}Pure {} : {} :=",
            fn_name,
            top_binders.join(" "),
            ret_ty
        )
        .unwrap();
    }
    writeln!(s, "  {}\n", entry_call).unwrap();

    // Kernel-checked extraction program and certificate.
    let max_fuel = ir.blocks.len();
    if is_state {
        writeln!(
            s,
            "@[expose] def {}StateProg : StateProg :=\n  {{ fn := {}IR, maxFuel := {} }}\n",
            fn_name, fn_name, max_fuel
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}_extractState :\n    extractState {}IR = some {}StateProg := by\n  decide +kernel\n",
            fn_name, fn_name, fn_name
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "theorem {}_extractPure :\n    extractPure {}IR = some {{ fn := {}IR, maxFuel := {} }} := by\n  decide +kernel\n",
            fn_name, fn_name, fn_name, max_fuel
        )
        .unwrap();
    }

    // 1-line per-block `<fn>PureBlk<i>_eq` delegating to `<fn>Blk<i>Step_eq`.
    let mut height = vec![0usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_) | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        };
    }

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let h = height[bi];
        let mut thm_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            format!("({} : List ReadRegion)", ro_name),
            "(fuel : Nat)".to_string(),
        ];
        let mut pure_call_args = Vec::new();
        if is_state {
            if plan.uses_sym {
                pure_call_args.push("symAddr".to_string());
            }
            if plan.uses_mem {
                pure_call_args.push(ro_name.to_string());
            }
        } else if is_monadic {
            pure_call_args.push("symAddr".to_string());
            pure_call_args.push(ro_name.to_string());
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            pure_call_args.push(pname);
        }
        if is_state {
            thm_binders.push("(rw : List RWRegion)".to_string());
            pure_call_args.push("rw".to_string());
        }
        let pure_call = if pure_call_args.is_empty() {
            format!("{}PureBlk{}", fn_name, bi)
        } else {
            format!("{}PureBlk{} {}", fn_name, bi, pure_call_args.join(" "))
        };
        let args_list = fmt_val_list(&blk.params, "p");
        let rw_suffix = if is_state { " rw" } else { "" };

        let step_fuel = if h == 1 {
            "fuel".to_string()
        } else {
            format!("(fuel + {})", h - 1)
        };
        let mut step_eq_args = vec![
            format!("{}IR", fn_name),
            "rfl".to_string(),
            "symAddr".to_string(),
            ro_name.to_string(),
            step_fuel,
        ];
        let fmt_hk = |tgt: usize| -> String {
            let slack = (h - 1) - height[tgt];
            let k_fuel = if slack == 0 {
                "fuel".to_string()
            } else {
                format!("(fuel + {})", slack)
            };
            format!("({}PureBlk{}_eq symAddr {} {})", fn_name, tgt, ro_name, k_fuel)
        };
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {}
            Term::Jump { target, .. } => {
                step_eq_args.push(fmt_pure_blk_partial(*target));
                step_eq_args.push(fmt_hk(*target));
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                step_eq_args.push(fmt_pure_blk_partial(*t_bid));
                step_eq_args.push(fmt_hk(*t_bid));
                step_eq_args.push(fmt_pure_blk_partial(*f_bid));
                step_eq_args.push(fmt_hk(*f_bid));
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    step_eq_args.push(fmt_pure_blk_partial(tgt));
                    step_eq_args.push(fmt_hk(tgt));
                }
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        for pi in 0..blk.params.len() {
            step_eq_args.push(format!("p{}", pi));
        }
        if is_state {
            step_eq_args.push("rw".to_string());
        }

        writeln!(
            s,
            "private theorem {}PureBlk{}_eq {} :",
            fn_name,
            bi,
            thm_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    {} {}IR symAddr {} (fuel + {}) {} {}{} =",
            eval_fuel, fn_name, ro_name, h, bi, args_list, rw_suffix
        )
        .unwrap();
        writeln!(s, "      {} :=", fmt_rhs(&pure_call)).unwrap();
        writeln!(
            s,
            "  {}Blk{}Step_eq {}\n",
            fn_name,
            bi,
            step_eq_args.join(" ")
        )
        .unwrap();
    }

    // Top-level `<fn>Pure_eq` and `<fn>Pure_eq_some`.
    let top_slack = max_fuel - height[ir.entry];
    let mut eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        format!("({} : List ReadRegion)", ro_name),
    ];
    let mut entry_eq_args = vec![
        "symAddr".to_string(),
        ro_name.to_string(),
        top_slack.to_string(),
    ];
    let mut top_pure_args = Vec::new();
    if is_state {
        if plan.uses_sym {
            top_pure_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            top_pure_args.push(ro_name.to_string());
        }
    } else if is_monadic {
        top_pure_args.push("symAddr".to_string());
        top_pure_args.push(ro_name.to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        entry_eq_args.push(aname.clone());
        top_pure_args.push(aname);
    }
    if is_state {
        eq_binders.push("(rw : List RWRegion)".to_string());
        entry_eq_args.push("rw".to_string());
        top_pure_args.push("rw".to_string());
    }
    let top_pure_call = if top_pure_args.is_empty() {
        format!("{}Pure", fn_name)
    } else {
        format!("{}Pure {}", fn_name, top_pure_args.join(" "))
    };
    let top_args_list = fmt_val_list(&ir.params, "a");

    writeln!(
        s,
        "theorem {}Pure_eq {} :",
        fn_name,
        eq_binders.join(" ")
    )
    .unwrap();
    if is_state {
        writeln!(
            s,
            "    evalState {}StateProg symAddr ro {} rw =",
            fn_name, top_args_list
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} =",
            fn_name, max_fuel, top_args_list
        )
        .unwrap();
    }
    writeln!(s, "      {} :=", fmt_rhs(&top_pure_call)).unwrap();
    writeln!(
        s,
        "  {}PureBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        entry_eq_args.join(" ")
    )
    .unwrap();

    if is_state {
        match plan.ret_shape {
            RetShape::Void => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{rw' : List RWRegion}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some rw') :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalState {}StateProg symAddr ro {} rw = some ([], rw') := by",
                    fn_name, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::SingleI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r : BitVec 64}} {{rw' : List RWRegion}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some (r, rw')) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalState {}StateProg symAddr ro {} rw = some ([.i64 r], rw') := by",
                    fn_name, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::PairI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r0 r1 : BitVec 64}} {{rw' : List RWRegion}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some (r0, r1, rw')) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalState {}StateProg symAddr ro {} rw = some ([.i64 r0, .i64 r1], rw') := by",
                    fn_name, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
        }
    } else if is_monadic {
        match plan.ret_shape {
            RetShape::SingleI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r : BitVec 64}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some r) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} = some [.i64 r] := by",
                    fn_name, max_fuel, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::PairI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r0 r1 : BitVec 64}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some (r0, r1)) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} = some [.i64 r0, .i64 r1] := by",
                    fn_name, max_fuel, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::Void => unreachable!(),
        }
    }

    Ok((s, shard_blks))
}

/// Same as `emit_pure_section`, optionally placing per-block CPS `Blk<i>Step` + `Blk<i>Step_eq`
/// declarations into `shard_blks` for parallel multi-module `--shards > 1` builds.
pub fn emit_pure_section_with_sharding(
    fn_name: &str,
    ir: &IrFn,
    sharded: bool,
) -> Result<PureEmitOutput> {
    let plan = validate_pure_ir(ir)?;
    if plan.is_cyclic {
        if plan.has_store || plan.ret_shape == RetShape::Void {
            let (code, shard_blks) = emit_cyclic_section(fn_name, ir, &plan, true, sharded)?;
            return Ok(PureEmitOutput {
                import_module: "ProofLib.VDec.Extract.State",
                code,
                shard_blks,
            });
        } else {
            let (code, shard_blks) = emit_cyclic_section(fn_name, ir, &plan, false, sharded)?;
            return Ok(PureEmitOutput {
                import_module: "ProofLib.VDec.Extract.Bridge",
                code,
                shard_blks,
            });
        }
    }
    let is_state = plan.has_store || plan.ret_shape == RetShape::Void;
    if sharded && ir.blocks.len() > 1 {
        let (code, shard_blks) = emit_acyclic_sharded_section(fn_name, ir, &plan, is_state)?;
        return Ok(PureEmitOutput {
            import_module: if is_state {
                "ProofLib.VDec.Extract.State"
            } else {
                "ProofLib.VDec.Extract.Bridge"
            },
            code,
            shard_blks,
        });
    }
    if is_state {
        return Ok(PureEmitOutput {
            import_module: "ProofLib.VDec.Extract.State",
            code: emit_state_section(fn_name, ir, &plan)?,
            shard_blks: BTreeMap::new(),
        });
    }
    let is_monadic =
        plan.uses_mem || plan.uses_sym || plan.ret_shape == RetShape::PairI64 || plan.has_unreachable;
    let ret_ty = match (is_monadic, plan.ret_shape) {
        (false, RetShape::SingleI64) => "BitVec 64",
        (true, RetShape::SingleI64) => "Option (BitVec 64)",
        (true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        _ => unreachable!(),
    };
    let map_fn = match plan.ret_shape {
        RetShape::SingleI64 => "(fun r => [Val.i64 r])",
        RetShape::PairI64 => "(fun p => [Val.i64 p.1, Val.i64 p.2])",
        RetShape::Void => unreachable!(),
    };
    let mut s = String::new();

    writeln!(s, "/-! ## Extracted Readable Shallow View (`--emit-pure`) -/\n").unwrap();

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let live = compute_block_liveness(blk);

        let blk_has_load = block_has_load(blk);
        let blk_uses_sym = block_uses_sym(blk, &live);
        let blk_passes_ctx = matches!(
            blk.term,
            Term::Jump { .. } | Term::CondBr { .. } | Term::Switch { .. }
        );

        let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(live.len());
        let mut binders: Vec<String> = Vec::new();
        if is_monadic {
            let sym_name = if blk_uses_sym || blk_passes_ctx {
                "symAddr"
            } else {
                "_symAddr"
            };
            let mem_name = if blk_has_load || blk_passes_ctx {
                "mem"
            } else {
                "_mem"
            };
            binders.push(format!("({} : SymId → BitVec 64)", sym_name));
            binders.push(format!("({} : List ReadRegion)", mem_name));
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = if live[pi] {
                format!("p{}", pi)
            } else {
                format!("_p{}", pi)
            };
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push((pname, ty));
        }

        let do_suffix = if blk_has_load { " do" } else { "" };
        if binders.is_empty() {
            writeln!(
                s,
                "@[expose] def {}PureBlk{} : {} :={}",
                fn_name, bi, ret_ty, do_suffix
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}PureBlk{} {} : {} :={}",
                fn_name,
                bi,
                binders.join(" "),
                ret_ty,
                do_suffix
            )
            .unwrap();
        }

        for op in &blk.ops {
            match op {
                Op::Pure(pure_op, args) => {
                    let id = env.len();
                    let (ty, expr) = emit_pure_op(pure_op, args, &env)?;
                    let vname = format!("v{}", id);
                    if live[id] {
                        writeln!(s, "  let {} : {} := {}", vname, lean_ty(ty), expr).unwrap();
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
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let vname = format!("v{}", id);
                    if live[id] {
                        let bs_name = format!("bs{}", id);
                        writeln!(
                            s,
                            "  let {} ← readMemRegions mem {} {}",
                            bs_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                        let (ty, decode_expr) = emit_decode_load(*width, *signed, *out64, &bs_name);
                        writeln!(s, "  let {} : {} := {}", vname, lean_ty(ty), decode_expr)
                            .unwrap();
                        env.push((vname, ty));
                    } else {
                        writeln!(
                            s,
                            "  let _ ← readMemRegions mem {} {}",
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                        let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                        env.push((vname, ty));
                    }
                }
                Op::LoadPair64 { addr } => {
                    let id = env.len();
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let lo_name = format!("v{}", id);
                    let hi_name = format!("v{}", id + 1);
                    if live[id] || live[id + 1] {
                        let bs_name = format!("bs{}", id);
                        writeln!(s, "  let {} ← readMemRegions16 mem {}", bs_name, addr_expr)
                            .unwrap();
                        if live[id] {
                            writeln!(
                                s,
                                "  let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.take 8) 0",
                                lo_name, bs_name
                            )
                            .unwrap();
                        }
                        if live[id + 1] {
                            writeln!(
                                s,
                                "  let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.drop 8) 0",
                                hi_name, bs_name
                            )
                            .unwrap();
                        }
                    } else {
                        writeln!(s, "  let _ ← readMemRegions16 mem {}", addr_expr).unwrap();
                    }
                    env.push((lo_name, ParamTy::I64));
                    env.push((hi_name, ParamTy::I64));
                }
                Op::LoadD { addr } => {
                    let id = env.len();
                    let (aname, aty) = lookup_env(&env, *addr)?;
                    let addr_expr = coerce_as64(aname, aty);
                    let vname = format!("v{}", id);
                    if live[id] {
                        let bs_name = format!("bs{}", id);
                        writeln!(s, "  let {} ← readMemRegions mem {} .X64", bs_name, addr_expr)
                            .unwrap();
                        writeln!(
                            s,
                            "  let {} : BitVec 128 := (Arm64.word64OfBytesLE {} 0).zeroExtend 128",
                            vname, bs_name
                        )
                        .unwrap();
                    } else {
                        writeln!(s, "  let _ ← readMemRegions mem {} .X64", addr_expr).unwrap();
                    }
                    env.push((vname, ParamTy::V128));
                }
                other => bail!("--emit-pure: unexpected op {:?}", other),
            }
        }

        match &blk.term {
            Term::Ret(vals) => match plan.ret_shape {
                RetShape::SingleI64 => {
                    let (rname, rty) = lookup_env(&env, vals[0])?;
                    if rty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret value type {:?} != I64",
                            bi,
                            rty
                        );
                    }
                    let r64 = coerce_as64(rname, rty);
                    if is_monadic {
                        writeln!(s, "  some {}", r64).unwrap();
                    } else {
                        writeln!(s, "  {}", r64).unwrap();
                    }
                }
                RetShape::PairI64 => {
                    let (r0name, r0ty) = lookup_env(&env, vals[0])?;
                    let (r1name, r1ty) = lookup_env(&env, vals[1])?;
                    if r0ty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret[0] value type {:?} != I64",
                            bi,
                            r0ty
                        );
                    }
                    if r1ty != ParamTy::I64 {
                        bail!(
                            "--emit-pure: block {} ret[1] value type {:?} != I64",
                            bi,
                            r1ty
                        );
                    }
                    let r0 = coerce_as64(r0name, r0ty);
                    let r1 = coerce_as64(r1name, r1ty);
                    writeln!(s, "  some ({}, {})", r0, r1).unwrap();
                }
                RetShape::Void => unreachable!(),
            },
            Term::Jump { target, args } => {
                let call = fmt_block_call(
                    fn_name,
                    *target,
                    args,
                    &ir.blocks[*target].params,
                    &env,
                    is_monadic,
                )?;
                writeln!(s, "  {}", call).unwrap();
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_expr = emit_cond(cond, &env)?;
                let t_call = fmt_block_call(
                    fn_name,
                    *t_bid,
                    t_args,
                    &ir.blocks[*t_bid].params,
                    &env,
                    is_monadic,
                )?;
                let f_call = fmt_block_call(
                    fn_name,
                    *f_bid,
                    f_args,
                    &ir.blocks[*f_bid].params,
                    &env,
                    is_monadic,
                )?;
                writeln!(s, "  if {} then", cond_expr).unwrap();
                writeln!(s, "    {}", t_call).unwrap();
                writeln!(s, "  else").unwrap();
                writeln!(s, "    {}", f_call).unwrap();
            }
            Term::Switch { scrut, cases } => {
                let (sname, sty) = lookup_env(&env, *scrut)?;
                let scrut_expr = coerce_as64(sname, sty);
                writeln!(s, "  match {} with", scrut_expr).unwrap();
                for (k, tgt, args) in cases {
                    let call = fmt_block_call(
                        fn_name,
                        *tgt,
                        args,
                        &ir.blocks[*tgt].params,
                        &env,
                        is_monadic,
                    )?;
                    writeln!(s, "  | 0x{:x}#64 => {}", k, call).unwrap();
                }
                writeln!(s, "  | _ => none").unwrap();
            }
            Term::Unreachable => {
                writeln!(s, "  none").unwrap();
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Pure` delegating to `<fn>PureBlk<entry>`.
    let mut top_binders = Vec::new();
    let mut top_call_args = Vec::new();
    if is_monadic {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_binders.push("(mem : List ReadRegion)".to_string());
        top_call_args.push("symAddr".to_string());
        top_call_args.push("mem".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        top_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        top_call_args.push(aname);
    }
    let entry_call = if top_call_args.is_empty() {
        format!("{}PureBlk{}", fn_name, ir.entry)
    } else {
        format!(
            "{}PureBlk{} {}",
            fn_name,
            ir.entry,
            top_call_args.join(" ")
        )
    };
    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}Pure : {} :=", fn_name, ret_ty).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}Pure {} : {} :=",
            fn_name,
            top_binders.join(" "),
            ret_ty
        )
        .unwrap();
    }
    writeln!(s, "  {}\n", entry_call).unwrap();

    // Kernel-checked extraction certificate.
    writeln!(
        s,
        "theorem {}_extractPure :\n    extractPure {}IR = some {{ fn := {}IR, maxFuel := {} }} := by\n  decide +kernel\n",
        fn_name,
        fn_name,
        fn_name,
        ir.blocks.len()
    )
    .unwrap();

    // Automatic O(N) per-block translation-validation theorems in reverse topological order.
    let mut height = vec![0usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_) | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        };
    }

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let h = height[bi];

        let mut thm_binders = vec![
            "(symAddr : SymId → BitVec 64)".to_string(),
            "(mem : List ReadRegion)".to_string(),
            "(fuel : Nat)".to_string(),
        ];
        let mut pure_call_args = Vec::new();
        if is_monadic {
            pure_call_args.push("symAddr".to_string());
            pure_call_args.push("mem".to_string());
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            thm_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            pure_call_args.push(pname);
        }
        let pure_call = if pure_call_args.is_empty() {
            format!("{}PureBlk{}", fn_name, bi)
        } else {
            format!("{}PureBlk{} {}", fn_name, bi, pure_call_args.join(" "))
        };
        let rhs = if is_monadic {
            format!("({}).map {}", pure_call, map_fn)
        } else {
            format!("some [.i64 ({})]", pure_call)
        };
        let args_list = fmt_val_list(&blk.params, "p");

        writeln!(
            s,
            "private theorem {}PureBlk{}_eq {} :",
            fn_name,
            bi,
            thm_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalPureFuel {}IR symAddr mem (fuel + {}) {} {} =",
            fn_name, h, bi, args_list
        )
        .unwrap();
        writeln!(s, "      {} := by", rhs).unwrap();
        writeln!(
            s,
            "  rw [evalPureFuel_succ_blk (blk := {}_ir_{}) rfl]",
            fn_name, bi
        )
        .unwrap();
        if is_monadic {
            writeln!(
                s,
                "  dsimp (config := {{ zeta := false }}) only [{}_ir_{}, {}PureBlk{}]",
                fn_name, bi, fn_name, bi
            )
            .unwrap();
        } else {
            writeln!(s, "  dsimp only [{}_ir_{}, {}PureBlk{}]", fn_name, bi, fn_name, bi).unwrap();
        }
        writeln!(s, "  ir_pure_blk_ops").unwrap();

        // Collect shift/extract immediate `(n, width)` modulo rewrites per load segment so
        // pre-load address shifts normalize before `ir_pure_blk_load*` and post-load shifts
        // normalize after `ir_pure_blk_term`, without invoking `simp` / `BitVec` simprocs.
        let live = compute_block_liveness(blk);
        let mut cur_id = blk.params.len();
        let mut seen_mods: Vec<(usize, usize)> = Vec::new();
        for op in &blk.ops {
            match op {
                Op::Pure(pure_op, _) => {
                    if live[cur_id] {
                        let pair = match pure_op {
                            PureOp::Shl64Imm(n)
                            | PureOp::Lsr64Imm(n)
                            | PureOp::Asr64Imm(n)
                            | PureOp::Extr64(n) => Some((*n as usize, 64usize)),
                            PureOp::Shl32Imm(n)
                            | PureOp::Lsr32Imm(n)
                            | PureOp::Asr32Imm(n)
                            | PureOp::Extr32(n) => Some((*n as usize, 32usize)),
                            _ => None,
                        };
                        if let Some(mw) = pair {
                            if !seen_mods.contains(&mw) {
                                seen_mods.push(mw);
                            }
                        }
                    }
                    cur_id += 1;
                }
                Op::Load { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                    }
                    writeln!(s, "  ir_pure_blk_load").unwrap();
                    cur_id += 1;
                }
                Op::LoadPair64 { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                    }
                    writeln!(s, "  ir_pure_blk_loadPair64").unwrap();
                    cur_id += 2;
                }
                Op::LoadD { .. } => {
                    for (n, w) in &seen_mods {
                        writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                    }
                    writeln!(s, "  ir_pure_blk_loadD").unwrap();
                    cur_id += 1;
                }
                _ => {}
            }
        }
        match &blk.term {
            Term::Ret(_) | Term::Unreachable => {
                writeln!(s, "  ir_pure_blk_ret").unwrap();
            }
            Term::Jump { target, .. } => {
                writeln!(s, "  ir_pure_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let slack = (h - 1) - height[*target];
                let call = fmt_blk_eq_call(
                    fn_name,
                    *target,
                    slack,
                    ir.blocks[*target].params.len(),
                );
                writeln!(s, "  exact {}", call).unwrap();
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                writeln!(s, "  ir_pure_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let t_slack = (h - 1) - height[*t_bid];
                let f_slack = (h - 1) - height[*f_bid];
                let t_call = fmt_blk_eq_call(
                    fn_name,
                    *t_bid,
                    t_slack,
                    ir.blocks[*t_bid].params.len(),
                );
                let f_call = fmt_blk_eq_call(
                    fn_name,
                    *f_bid,
                    f_slack,
                    ir.blocks[*f_bid].params.len(),
                );
                if is_monadic {
                    writeln!(s, "  refine ite_bool_congr_map _ _ _ _ ?_ ?_").unwrap();
                } else {
                    writeln!(s, "  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_").unwrap();
                }
                writeln!(s, "  · exact {}", t_call).unwrap();
                writeln!(s, "  · exact {}", f_call).unwrap();
            }
            Term::Switch { cases, .. } => {
                writeln!(s, "  ir_pure_blk_term").unwrap();
                for (n, w) in &seen_mods {
                    writeln!(s, "  try rw [show {} % {} = {} from rfl]", n, w, n % w).unwrap();
                }
                let mut sw_lines = Vec::new();
                emit_switch_tv_tactics(&mut sw_lines, cases, |tgt| {
                    let slack = (h - 1) - height[tgt];
                    fmt_blk_eq_call(fn_name, tgt, slack, ir.blocks[tgt].params.len())
                });
                for line in sw_lines {
                    writeln!(s, "  {}", line).unwrap();
                }
            }
            other => bail!("--emit-pure: unexpected terminator {:?}", other),
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>Pure_eq` (and `<fn>Pure_eq_some` for read-only / symbol functions).
    let max_fuel = ir.blocks.len();
    let top_slack = max_fuel - height[ir.entry];
    let mut eq_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(mem : List ReadRegion)".to_string(),
    ];
    let mut entry_eq_args = vec![
        "symAddr".to_string(),
        "mem".to_string(),
        top_slack.to_string(),
    ];
    let mut top_pure_args = Vec::new();
    if is_monadic {
        top_pure_args.push("symAddr".to_string());
        top_pure_args.push("mem".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = format!("a{}", ai);
        eq_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        entry_eq_args.push(aname.clone());
        top_pure_args.push(aname);
    }
    let top_pure_call = if top_pure_args.is_empty() {
        format!("{}Pure", fn_name)
    } else {
        format!("{}Pure {}", fn_name, top_pure_args.join(" "))
    };
    let top_args_list = fmt_val_list(&ir.params, "a");
    let top_rhs = if is_monadic {
        format!("({}).map {}", top_pure_call, map_fn)
    } else {
        format!("some [.i64 ({})]", top_pure_call)
    };

    writeln!(
        s,
        "theorem {}Pure_eq {} :",
        fn_name,
        eq_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} =",
        fn_name, max_fuel, top_args_list
    )
    .unwrap();
    writeln!(s, "      {} :=", top_rhs).unwrap();
    writeln!(
        s,
        "  {}PureBlk{}_eq {}\n",
        fn_name,
        ir.entry,
        entry_eq_args.join(" ")
    )
    .unwrap();

    if is_monadic {
        match plan.ret_shape {
            RetShape::SingleI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r : BitVec 64}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some r) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} = some [.i64 r] := by",
                    fn_name, max_fuel, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::PairI64 => {
                writeln!(
                    s,
                    "theorem {}Pure_eq_some {} {{r0 r1 : BitVec 64}}",
                    fn_name,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(s, "    (h : {} = some (r0, r1)) :", top_pure_call).unwrap();
                writeln!(
                    s,
                    "    evalPure {{ fn := {}IR, maxFuel := {} }} symAddr mem {} = some [.i64 r0, .i64 r1] := by",
                    fn_name, max_fuel, top_args_list
                )
                .unwrap();
                writeln!(s, "  rw [{}Pure_eq, h]; rfl\n", fn_name).unwrap();
            }
            RetShape::Void => unreachable!(),
        }
    }

    Ok(PureEmitOutput {
        import_module: "ProofLib.VDec.Extract.Bridge",
        code: s,
        shard_blks: BTreeMap::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::CondCode;

    #[test]
    fn emit_state_load_and_conditional_store_returning_i64() {
        // Synthetic `parse_2d`-like acyclic CFG:
        //   Block 0 (p0=buf, p1=out): load B8 at p0, subtract '0', cmp <= 9, condBr -> blk1 / blk2
        //   Block 1 (p0=out, p1=d0): store H16 d0 to p0, return 1
        //   Block 2 (): return 0
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=buf, %1=out
                    ops: vec![
                        Op::Load {
                            width: MemWidth::B8,
                            signed: false,
                            out64: false,
                            addr: 1, // %0 (buf)
                        }, // %2: i32
                        Op::Pure(PureOp::Const32(0x30), vec![]), // %3
                        Op::Pure(PureOp::Sub32, vec![1, 0]),     // %4 = %2 - 0x30
                        Op::Pure(PureOp::Const32(9), vec![]),    // %5
                        Op::Pure(PureOp::SubFlags32, vec![1, 0]), // %6 = subFlags32(%4, 9)
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::LS, 0), // %6
                        t_bid: 1,
                        t_args: vec![5, 2], // %1=out, %4=d0
                        f_bid: 2,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I32], // %0=out, %1=d0
                    ops: vec![
                        Op::Store {
                            width: MemWidth::H16,
                            addr: 1, // %0=out
                            val: 0,  // %1=d0
                        },
                        Op::Pure(PureOp::Const64(1), vec![]), // %2 (store does NOT bump env!)
                    ],
                    term: Term::Ret(vec![0]), // %2
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![Op::Pure(PureOp::Const64(0), vec![])], // %0
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let out = emit_pure_section("parse_2d", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.State");
        let code = &out.code;

        for needle in [
            "@[expose] def parse_2dPureBlk1 (_ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 32) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do",
            "let rw ← writeRWRegions rw p0 (Arm64.leBytes16 (p1.truncate 16))",
            "let v2 : BitVec 64 := 0x1#64",
            "some (v2, rw)",
            "@[expose] def parse_2dPureBlk2 (_ro : List ReadRegion) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) :=",
            "@[expose] def parse_2dPureBlk0 (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do",
            "let bs2 ← readStateMem ro rw p0 .B8",
            "parse_2dPureBlk1 ro p1 v4 rw",
            "parse_2dPureBlk2 ro rw",
            "@[expose] def parse_2dPure (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) :=",
            "parse_2dPureBlk0 ro a0 a1 rw",
            "@[expose] def parse_2dStateProg : StateProg :=",
            "{ fn := parse_2dIR, maxFuel := 3 }",
            "theorem parse_2d_extractState :",
            "extractState parse_2dIR = some parse_2dStateProg := by",
            "evalStateFuel parse_2dIR symAddr ro (fuel + 1) 1 [.i64 p0, .i32 p1] rw =",
            "(parse_2dPureBlk1 ro p0 p1 rw).map (fun p => ([Val.i64 p.1], p.2)) := by",
            "rw [evalStateFuel_succ_blk (blk := parse_2d_ir_1) rfl]",
            "ir_state_blk_store",
            "ir_state_blk_load",
            "ir_state_blk_ret",
            "ir_state_blk_term",
            "refine ite_bool_congr_map _ _ _ _ ?_ ?_",
            "exact parse_2dPureBlk1_eq symAddr ro fuel _ _ _",
            "exact parse_2dPureBlk2_eq symAddr ro fuel _",
            "theorem parse_2dPure_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) :",
            "evalState parse_2dStateProg symAddr ro [.i64 a0, .i64 a1] rw =",
            "(parse_2dPure ro a0 a1 rw).map (fun p => ([Val.i64 p.1], p.2)) :=",
            "parse_2dPureBlk0_eq symAddr ro 1 a0 a1 rw",
            "theorem parse_2dPure_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {r : BitVec 64} {rw' : List RWRegion}",
            "(h : parse_2dPure ro a0 a1 rw = some (r, rw')) :",
            "evalState parse_2dStateProg symAddr ro [.i64 a0, .i64 a1] rw = some ([.i64 r], rw') := by",
            "rw [parse_2dPure_eq, h]; rfl",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
        // No SymAddr in this function => `symAddr` must NOT be in `<fn>PureBlk*` or `<fn>Pure`.
        assert!(!code.contains("def parse_2dPure (symAddr"));
        // Sinks precede caller.
        let pos1 = code.find("def parse_2dPureBlk1").unwrap();
        let pos2 = code.find("def parse_2dPureBlk2").unwrap();
        let pos0 = code.find("def parse_2dPureBlk0").unwrap();
        assert!(pos1 < pos0 && pos2 < pos0);
    }

    #[test]
    fn emit_state_void_multiple_stores_with_symaddr_and_shift() {
        // Synthetic `rdn_to_ymd`-like void acyclic function:
        //   Reads a rodata table entry via `SymAddr`, shifts right by 2, stores 3 output fields
        //   (`H16`, `B8`, `W32`) into separate caller pointers, plus a dead pure op before a store,
        //   returning `[]` (`void`).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64], // rdn, yPtr, mPtr, dPtr
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64], // %0..%3
                ops: vec![
                    Op::Pure(PureOp::SymAddr(0, 0), vec![]),     // %4 = rodata base
                    Op::Pure(PureOp::Lsr64Imm(2), vec![4]),      // %5 = %0 >>> 2
                    Op::Pure(PureOp::Add64, vec![1, 0]),         // %6 = %4 + %5
                    Op::Load {
                        width: MemWidth::H16,
                        signed: false,
                        out64: false,
                        addr: 0, // %6
                    }, // %7 : i32
                    Op::Pure(PureOp::Const32(0xdead), vec![]),   // %8 (dead! omitted in shallow view)
                    Op::Store {
                        width: MemWidth::H16,
                        addr: 7, // %1 (yPtr; env has 9 items %0..%8, so db(1) = 7)
                        val: 1,  // %7
                    },
                    Op::Store {
                        width: MemWidth::B8,
                        addr: 6, // %2 (mPtr; store did NOT grow env!)
                        val: 1,  // %7
                    },
                    Op::Pure(PureOp::Trunc64to32, vec![3]),      // %9 = %5.truncate 32 (env len 9, db(5)=3)
                    Op::Store {
                        width: MemWidth::W32,
                        addr: 6, // %3 (dPtr; env has 10 items %0..%9, db(3)=6)
                        val: 0,  // %9
                    },
                ],
                term: Term::Ret(vec![]),
            }],
        };

        let out = emit_pure_section("rdn_to_ymd", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.State");
        let code = &out.code;

        for needle in [
            "@[expose] def rdn_to_ymdPureBlk0 (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do",
            "let v4 : BitVec 64 := symAddr 0 + BitVec.ofInt 64 0",
            "let v5 : BitVec 64 := p0 >>> 2",
            "let bs7 ← readStateMem ro rw v6 .H16",
            "let rw ← writeRWRegions rw p1 (Arm64.leBytes16 (v7.truncate 16))",
            "let rw ← writeRWRegions rw p2 [v7.truncate 8]",
            "let v9 : BitVec 32 := v5.truncate 32",
            "let rw ← writeRWRegions rw p3 (Arm64.leBytes32 v9)",
            "some rw",
            "@[expose] def rdn_to_ymdPure (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=",
            "@[expose] def rdn_to_ymdStateProg : StateProg :=",
            "extractState rdn_to_ymdIR = some rdn_to_ymdStateProg := by",
            "(rdn_to_ymdPureBlk0 symAddr ro p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) := by",
            "try rw [show 2 % 64 = 2 from rfl]",
            "ir_state_blk_load",
            "ir_state_blk_store",
            "ir_state_blk_ret",
            "theorem rdn_to_ymdPure_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) (rw : List RWRegion) :",
            "evalState rdn_to_ymdStateProg symAddr ro [.i64 a0, .i64 a1, .i64 a2, .i64 a3] rw =",
            "(rdn_to_ymdPure symAddr ro a0 a1 a2 a3 rw).map (fun rw' => (([] : List Val), rw')) :=",
            "theorem rdn_to_ymdPure_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) (rw : List RWRegion) {rw' : List RWRegion}",
            "(h : rdn_to_ymdPure symAddr ro a0 a1 a2 a3 rw = some rw') :",
            "evalState rdn_to_ymdStateProg symAddr ro [.i64 a0, .i64 a1, .i64 a2, .i64 a3] rw = some ([], rw') := by",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
        // Dead pure op `0xdead` is omitted.
        assert!(!code.contains("0xdead"), "dead op should be omitted:\n{}", code);
        // Exactly 3 `ir_state_blk_store` steps emitted.
        assert_eq!(code.matches("ir_state_blk_store").count(), 3);
    }

    #[test]
    fn emit_state_void_write_only_omits_sym_and_ro_params() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Store {
                    width: MemWidth::X64,
                    addr: 1,
                    val: 0,
                }],
                term: Term::Ret(vec![]),
            }],
        };

        let out = emit_pure_section("store_x64", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.State");
        assert!(out.code.contains(
            "@[expose] def store_x64Pure (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :="
        ));
        assert!(out.code.contains("let rw ← writeRWRegions rw p0 (Arm64.leBytes64 p1)"));
        assert!(!out.code.contains("readStateMem"));
    }

    #[test]
    fn emit_cyclic_ro_loop_emits_mutual_and_induction_tv() {
        // Synthetic `count_newlines`-like 3-block cyclic RO loop:
        //   Block 0 (p0=ptr, p1=len): if p1 == 0 -> blk2(0) else blk1(p0, 0, p1)
        //   Block 1 (p0=ptr, p1=acc, p2=rem): load B8 at p0, acc += (b == 10), rem -= 1;
        //     if rem != 0 -> blk1(ptr+1, acc', rem') else blk2(acc')
        //   Block 2 (p0=acc): ret p0
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=ptr, %1=len
                    ops: vec![Op::Pure(PureOp::Const64(0), vec![])], // %2=0
                    term: Term::CondBr {
                        cond: Cond::EqZero64(1), // %1 (len)
                        t_bid: 2,
                        t_args: vec![0], // %2=0
                        f_bid: 1,
                        f_args: vec![2, 0, 1], // %0=ptr, %2=0, %1=len
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // %0=ptr, %1=acc, %2=rem
                    ops: vec![
                        Op::Load {
                            width: MemWidth::B8,
                            signed: false,
                            out64: false,
                            addr: 2, // %0
                        }, // %3: i32
                        Op::Pure(PureOp::Const64(1), vec![]), // %4=1
                        Op::Pure(PureOp::Add64, vec![4, 0]),  // %5=ptr+1
                        Op::Pure(PureOp::Sub64, vec![3, 1]),  // %6=rem-1
                        Op::Pure(PureOp::Const32(10), vec![]), // %7=10
                        Op::Pure(PureOp::SubFlags32, vec![4, 0]), // %8=cmp(%3, 10)
                        Op::Pure(PureOp::Csinc64(CondCode::NE), vec![7, 7, 0]), // %9=acc+(b==10)
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(3), // %6=rem-1
                        t_bid: 1,
                        t_args: vec![4, 0, 3], // %5=ptr+1, %9=acc', %6=rem-1
                        f_bid: 2,
                        f_args: vec![0], // %9=acc'
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let out = emit_pure_section("scan_nl", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.Bridge");
        let code = &out.code;

        for needle in [
            "mutual",
            "@[expose] def scan_nlPureFuelBlk0 (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)",
            "| 0, _, _ => none",
            "| fuel + 1, p0, p1 =>",
            "@[expose] def scan_nlBlk1Step (mem : List ReadRegion)",
            "let bs3 ← readMemRegions mem p0 .B8",
            "private theorem scan_nlBlk1Step_eq",
            "@[expose] def scan_nlPureFuelBlk1 (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)",
            "scan_nlPureFuelBlk1 mem fuel",
            "scan_nlPureFuelBlk2 mem fuel",
            "@[expose] def scan_nlPureFuelBlk2 (_mem : List ReadRegion) : Nat → BitVec 64 → Option (BitVec 64)",
            "| _ + 1, p0 =>",
            "some p0",
            "@[expose] def scan_nlPureFuel (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) : Option (BitVec 64) :=",
            "scan_nlPureFuelBlk0 mem fuel a0 a1",
            "theorem scan_nl_noAllocas : scan_nlIR.allocas = [] := rfl",
            "private theorem scan_nlPureFuelScc0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)",
            "induction fuel with",
            "rw [evalPureFuel_succ_blk (blk := scan_nl_ir_1) rfl]",
            "ir_pure_blk_load",
            "exact hkt _ _ _",
            "exact hkf _",
            "theorem scan_nlPureFuelBlk1_eq",
            "scan_nlPureFuelScc0_eq symAddr mem fuel p0 p1 p2",
            "theorem scan_nlPureFuel_eq",
            "evalPureFuel scan_nlIR symAddr mem fuel scan_nlIR.entry [.i64 a0, .i64 a1] =",
            "theorem scan_nlPureFuel_eq_some",
            "rw [scan_nlPureFuel_eq, h]; rfl",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
        assert!(!code.contains("extractPure"));
        assert!(!code.contains("symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat"));
    }

    #[test]
    fn emit_cyclic_rw_void_and_i64_loops() {
        // 1. Cyclic RW void loop (in-place byte increment):
        //   Block 0 (p0=ptr, p1=len): if p1 == 0 -> blk2() else blk1(p0, p1)
        //   Block 1 (p0=ptr, p1=rem): load B8 at p0, add 1, store B8 at p0,
        //     if rem - 1 != 0 -> blk1(p0+1, rem-1) else blk2()
        //   Block 2 (): ret []
        let void_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 2,
                        t_args: vec![],
                        f_bid: 1,
                        f_args: vec![1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Load {
                            width: MemWidth::B8,
                            signed: false,
                            out64: false,
                            addr: 1,
                        }, // %2: i32
                        Op::Pure(PureOp::Const32(1), vec![]), // %3
                        Op::Pure(PureOp::Add32, vec![1, 0]),  // %4
                        Op::Store {
                            width: MemWidth::B8,
                            addr: 4, // %0
                            val: 0,  // %4
                        },
                        Op::Pure(PureOp::Const64(1), vec![]), // %5
                        Op::Pure(PureOp::Add64, vec![5, 0]),  // %6 = ptr + 1
                        Op::Pure(PureOp::Sub64, vec![5, 1]),  // %7 = rem - 1
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 1,
                        t_args: vec![1, 0],
                        f_bid: 2,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };

        let out_void = emit_pure_section("inc_buf", &void_ir).unwrap();
        assert_eq!(out_void.import_module, "ProofLib.VDec.Extract.State");
        for needle in [
            "@[expose] def inc_bufBlk1Step (ro : List ReadRegion)",
            "let bs2 ← readStateMem ro rw p0 .B8",
            "let rw ← writeRWRegions rw p0 [v4.truncate 8]",
            "@[expose] def inc_bufPureFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)",
            "| fuel + 1, p0, p1, rw => do",
            "inc_bufPureFuelBlk1 ro fuel v6 v7 rw",
            "inc_bufPureFuelBlk2 ro fuel rw",
            "@[expose] def inc_bufPureFuelBlk2 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)",
            "| _ + 1, rw =>",
            "some rw",
            "theorem inc_buf_noAllocas : inc_bufIR.allocas = [] := rfl",
            "rw [evalStateFuel_succ_blk (blk := inc_buf_ir_1) rfl]",
            "ir_state_blk_load",
            "ir_state_blk_store",
            "exact hkt _ _ _",
            "exact hkf _",
            "theorem inc_bufPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {rw' : List RWRegion}",
            "evalStateFuel inc_bufIR symAddr ro fuel inc_bufIR.entry [.i64 a0, .i64 a1] rw = some ([], rw') := by",
        ] {
            assert!(
                out_void.code.contains(needle),
                "missing `{}` in:\n{}",
                needle,
                out_void.code
            );
        }
        assert!(!out_void.code.contains("extractState"));

        // 2. Cyclic RW i64-returning loop (returns original ptr, like memmove):
        let i64_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=dst, %1=len
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 2,
                        t_args: vec![1],
                        f_bid: 1,
                        f_args: vec![1, 1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // %0=orig, %1=cur, %2=rem
                    ops: vec![
                        Op::Pure(PureOp::Const32(0), vec![]), // %3
                        Op::Store {
                            width: MemWidth::B8,
                            addr: 2, // %1=cur
                            val: 0,  // %3
                        },
                        Op::Pure(PureOp::Const64(1), vec![]), // %4
                        Op::Pure(PureOp::Add64, vec![3, 0]),  // %5 = cur + 1
                        Op::Pure(PureOp::Sub64, vec![3, 1]),  // %6 = rem - 1
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 1,
                        t_args: vec![6, 1, 0], // %0=orig, %5=cur+1, %6=rem-1
                        f_bid: 2,
                        f_args: vec![6], // %0=orig
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let out_i64 = emit_pure_section("zero_buf", &i64_ir).unwrap();
        assert_eq!(out_i64.import_module, "ProofLib.VDec.Extract.State");
        for needle in [
            "@[expose] def zero_bufPureFuelBlk1 : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (BitVec 64 × List RWRegion)",
            "some (p0, rw)",
            "theorem zero_bufPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {r : BitVec 64} {rw' : List RWRegion}",
            "(h : zero_bufPureFuel fuel a0 a1 rw = some (r, rw')) :",
            "evalStateFuel zero_bufIR symAddr ro fuel zero_bufIR.entry [.i64 a0, .i64 a1] rw = some ([.i64 r], rw') := by",
        ] {
            assert!(
                out_i64.code.contains(needle),
                "missing `{}` in:\n{}",
                needle,
                out_i64.code
            );
        }
        // Write-only loop omits `ro` and `symAddr` from shallow defs.
        assert!(!out_i64.code.contains("zero_bufPureFuelBlk1 (ro"));
    }

    #[test]
    fn emit_pure_rejects_allocas_even_when_cyclic() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![],
                term: Term::Jump {
                    target: 0,
                    args: vec![0],
                },
            }],
        };
        let err = emit_pure_section("bad_alloca", &ir).err().unwrap();
        assert!(err.to_string().contains("allocas"), "unexpected error: {}", err);
    }

    #[test]
    fn emit_pure_load_pair64_t2_order_and_dead_halves() {
        // Distinct words test (T2 De Bruijn push order):
        //   %0 = p0 (ptr)
        //   LoadPair64(0) pushes %1 = lo (bs.take 8), %2 = hi (bs.drop 8); env len = 3.
        //   db=0 is %2 (hi), db=1 is %1 (lo).
        //   Return [db=1 (%1=lo), db=0 (%2=hi)] => `some (v1, v2)`!
        //   Also test half-dead LoadPair64 where only `hi` is live (omits `v4`, keeps `bs4` and `v5`).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64, ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64], // %0
                ops: vec![
                    Op::LoadPair64 { addr: 0 },              // %1=lo, %2=hi
                    Op::Pure(PureOp::Sub64, vec![1, 0]),     // %3 = %1 - %2 (lo - hi; checks distinct order!)
                    Op::LoadPair64 { addr: 3 },              // %4=lo2 (dead), %5=hi2 (live); env len = 6
                ],
                term: Term::Ret(vec![2, 0]), // %3 (db=2), %5 (db=0)
            }],
        };

        let out = emit_pure_section("pair_read", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.Bridge");
        let code = &out.code;
        for needle in [
            "@[expose] def pair_readPureBlk0 (_symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) : Option (BitVec 64 × BitVec 64) := do",
            "let bs1 ← readMemRegions16 mem p0",
            "let v1 : BitVec 64 := Arm64.word64OfBytesLE (bs1.take 8) 0",
            "let v2 : BitVec 64 := Arm64.word64OfBytesLE (bs1.drop 8) 0",
            "let v3 : BitVec 64 := v1 - v2",
            "let bs4 ← readMemRegions16 mem p0",
            "let v5 : BitVec 64 := Arm64.word64OfBytesLE (bs4.drop 8) 0",
            "some (v3, v5)",
            "(pair_readPureBlk0 symAddr mem p0).map (fun p => [Val.i64 p.1, Val.i64 p.2]) := by",
            "ir_pure_blk_loadPair64",
            "theorem pair_readPure_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) {r0 r1 : BitVec 64}",
            "(h : pair_readPure symAddr mem a0 = some (r0, r1)) :",
            "evalPure { fn := pair_readIR, maxFuel := 1 } symAddr mem [.i64 a0] = some [.i64 r0, .i64 r1] := by",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
        // Dead low half `v4` must be omitted while `bs4` and `v5` remain live.
        assert!(!code.contains("let v4 :"), "dead lo half v4 should be omitted:\n{}", code);
        assert_eq!(code.matches("ir_pure_blk_loadPair64").count(), 2);
    }

    #[test]
    fn emit_state_store_pair64_and_pair_return_acyclic() {
        // Acyclic state function with LoadPair64 + StorePair64 returning `(lo, hi)`.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64], // %0=src, %1=dst
            ret_tys: vec![ParamTy::I64, ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::LoadPair64 { addr: 1 }, // %2=lo, %3=hi; env len = 4
                    Op::StorePair64 {
                        addr: 2, // %1=dst
                        val1: 0, // %3=hi (swap order!)
                        val2: 1, // %2=lo
                    },
                ],
                term: Term::Ret(vec![0, 1]), // (%3=hi, %2=lo)
            }],
        };

        let out = emit_pure_section("swap_pair", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.State");
        let code = &out.code;
        for needle in [
            "@[expose] def swap_pairPureBlk0 (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × BitVec 64 × List RWRegion) := do",
            "let bs2 ← readStateMem16 ro rw p0",
            "let v2 : BitVec 64 := Arm64.word64OfBytesLE (bs2.take 8) 0",
            "let v3 : BitVec 64 := Arm64.word64OfBytesLE (bs2.drop 8) 0",
            "let rw ← writeRWRegions rw p1 (Arm64.leBytes64 v3 ++ Arm64.leBytes64 v2)",
            "some (v3, v2, rw)",
            "(swap_pairPureBlk0 ro p0 p1 rw).map (fun p => ([Val.i64 p.1, Val.i64 p.2.1], p.2.2)) := by",
            "ir_state_blk_loadPair64",
            "ir_state_blk_storePair64",
            "theorem swap_pairPure_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {r0 r1 : BitVec 64} {rw' : List RWRegion}",
            "(h : swap_pairPure ro a0 a1 rw = some (r0, r1, rw')) :",
            "evalState swap_pairStateProg symAddr ro [.i64 a0, .i64 a1] rw = some ([.i64 r0, .i64 r1], rw') := by",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
    }

    #[test]
    fn emit_cyclic_ro_load_d_simd_and_pair_return() {
        // Synthetic Hashbrown-like cyclic RO function using LoadPair64 + LoadD + SIMD
        // (`Dup8b`, `Cmeq8b`, `Fmov64FromD`) and returning `[I64, I64]`.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64], // %0=tbl, %1=tag
            ret_tys: vec![ParamTy::I64, ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=tbl, %1=tag
                    ops: vec![
                        Op::Pure(PureOp::Trunc64to32, vec![0]), // %2=tag32
                        Op::Pure(PureOp::Dup8b, vec![0]),       // %3=vtag: v128
                        Op::LoadPair64 { addr: 3 },             // %4=ctrl, %5=mask; env len = 6
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![1, 0, 2], // %4=ctrl, %5=mask, %3=vtag
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::V128], // %0=ctrl, %1=mask, %2=vtag
                    ops: vec![
                        Op::LoadD { addr: 2 },                    // %3=grp: v128
                        Op::Pure(PureOp::Cmeq8b, vec![0, 1]),     // %4=eq: v128
                        Op::Pure(PureOp::Fmov64FromD, vec![0]),   // %5=bits: i64
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0), // %5 == 0 -> loop
                        t_bid: 1,
                        t_args: vec![5, 4, 3], // %0, %1, %2
                        f_bid: 2,
                        f_args: vec![0, 5], // %5=bits, %0=ctrl
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=bits, %1=ctrl
                    ops: vec![],
                    term: Term::Ret(vec![1, 0]), // (%0=bits, %1=ctrl)
                },
            ],
        };

        let out = emit_pure_section("hb_probe", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.Bridge");
        let code = &out.code;
        for needle in [
            "@[expose] def hb_probePureFuelBlk0 (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64 × BitVec 64)",
            "let v3 : BitVec 128 := evalDup8b v2",
            "let bs4 ← readMemRegions16 mem p0",
            "let v4 : BitVec 64 := Arm64.word64OfBytesLE (bs4.take 8) 0",
            "let v5 : BitVec 64 := Arm64.word64OfBytesLE (bs4.drop 8) 0",
            "hb_probePureFuelBlk1 mem fuel v4 v5 v3",
            "let bs3 ← readMemRegions mem p0 .X64",
            "let v3 : BitVec 128 := (Arm64.word64OfBytesLE bs3 0).zeroExtend 128",
            "let v4 : BitVec 128 := evalCmeq8b v3 p2",
            "let v5 : BitVec 64 := v4.truncate 64",
            "some (p0, p1)",
            "ir_pure_blk_loadPair64",
            "ir_pure_blk_loadD",
            "(hb_probePureFuelBlk0 mem fuel p0 p1).map (fun p => [Val.i64 p.1, Val.i64 p.2])",
            "theorem hb_probePureFuel_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) {r0 r1 : BitVec 64}",
            "(h : hb_probePureFuel mem fuel a0 a1 = some (r0, r1)) :",
            "evalPureFuel hb_probeIR symAddr mem fuel hb_probeIR.entry [.i64 a0, .i64 a1] = some [.i64 r0, .i64 r1] := by",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
    }

    #[test]
    fn emit_cyclic_state_load_d_store_pair64_and_pair_return() {
        // Synthetic Hashbrown-remove-like cyclic state function using LoadD + StorePair64 + 2-reg return.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64, ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64], // %0=ptr, %1=val
                    ops: vec![
                        Op::LoadD { addr: 1 },                  // %2: v128
                        Op::Pure(PureOp::Fmov64FromD, vec![0]), // %3: i64
                        Op::StorePair64 {
                            addr: 3, // %0
                            val1: 2, // %1
                            val2: 0, // %3
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 0,
                        t_args: vec![3, 2],
                        f_bid: 1,
                        f_args: vec![2, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![1, 0]),
                },
            ],
        };

        let out = emit_pure_section("hb_rm", &ir).unwrap();
        assert_eq!(out.import_module, "ProofLib.VDec.Extract.State");
        let code = &out.code;
        for needle in [
            "@[expose] def hb_rmPureFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (BitVec 64 × BitVec 64 × List RWRegion)",
            "let bs2 ← readStateMem ro rw p0 .X64",
            "let v2 : BitVec 128 := (Arm64.word64OfBytesLE bs2 0).zeroExtend 128",
            "let rw ← writeRWRegions rw p0 (Arm64.leBytes64 p1 ++ Arm64.leBytes64 v3)",
            "some (p0, p1, rw)",
            "ir_state_blk_loadD",
            "ir_state_blk_storePair64",
            "(hb_rmPureFuelBlk0 ro fuel p0 p1 rw).map (fun p => ([Val.i64 p.1, Val.i64 p.2.1], p.2.2))",
            "theorem hb_rmPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {r0 r1 : BitVec 64} {rw' : List RWRegion}",
            "(h : hb_rmPureFuel ro fuel a0 a1 rw = some (r0, r1, rw')) :",
            "evalStateFuel hb_rmIR symAddr ro fuel hb_rmIR.entry [.i64 a0, .i64 a1] rw = some ([.i64 r0, .i64 r1], rw') := by",
        ] {
            assert!(code.contains(needle), "missing `{}` in:\n{}", needle, code);
        }
    }

    #[test]
    fn emit_pure_still_rejects_undef64() {
        let ir = IrFn {
            entry: 0,
            params: vec![],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![],
                ops: vec![Op::Undef64],
                term: Term::Ret(vec![0]),
            }],
        };
        let err = emit_pure_section("has_undef", &ir).err().unwrap();
        assert!(err.to_string().contains("Undef64"), "unexpected error: {}", err);
    }

    #[test]
    fn multiway_switch_sharded_pure_avoids_wildcard_simp_and_postponed_dot_val() {
        // 32-way switch block with read-only memory load, mirroring a large jump-table
        // dispatcher whose `Blk0Step_eq` binds 32 `(k_b*, hk_b*)` continuation pairs.
        let n_arms = 32usize;
        let mut blocks = Vec::with_capacity(n_arms + 1);
        let cases: Vec<(u64, usize, Vec<usize>)> =
            (0..n_arms).map(|i| (i as u64, i + 1, vec![1])).collect();
        blocks.push(BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Load {
                width: crate::decode::MemWidth::H16,
                signed: false,
                out64: false,
                addr: 0,
            }],
            term: Term::Switch { scrut: 0, cases },
        });
        for i in 0..n_arms {
            blocks.push(BasicBlock {
                id: i + 1,
                params: vec![ParamTy::I64],
                ops: vec![Op::Pure(PureOp::Const64(i as u64), vec![])],
                term: Term::Ret(vec![0]),
            });
        }
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks,
        };
        let out = emit_pure_section_with_sharding("bigSwitch", &ir, true).unwrap();
        let blk0 = out.shard_blks.get(&0).expect("missing shard block 0");
        assert!(
            !blk0.contains(", *]"),
            "switch TV proof must not pass wildcard `*` to simp (re-ingests all hk_b* hypotheses):\n{}",
            blk0
        );
        assert!(
            !blk0.contains("at *"),
            "switch TV proof must not run `simp ... at *` across continuation hypotheses:\n{}",
            blk0
        );
        assert!(
            !blk0.contains("[.i64 r]"),
            "switch step theorem must qualify `Val.i64` inside Option.map to avoid exponential MVar postponement:\n{}",
            blk0
        );
        assert!(blk0.contains("(fun r => [Val.i64 r])"));
        assert!(blk0.contains("rename_i hsw_0 hsw_1 "));
        assert!(blk0.contains("simp only [VDec.Extract.lookupSwitch, beq_iff_eq, ↓reduceIte, hsw_0, hsw_1, "));
        assert!(blk0.contains("try rfl"));
    }
}
