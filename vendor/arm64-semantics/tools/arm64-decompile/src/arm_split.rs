// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! CFG arm/case splitter for large switch and dispatcher functions (`--split-arms <DIR>`).
//!
//! Large decoder/parser/state-machine functions (e.g. switch tables or cascaded `CondBr`
//! dispatch chains with 40–200+ basic blocks) turn into multi-thousand-line monolith proof files
//! when assigned to a single file/worker. This pass analyzes a lifted [`IrFn`] CFG:
//! 1. Detects the primary multi-way dispatch site (`Term::Switch` jump table, or a cascading
//!    `Term::CondBr` dispatch chain with `>= 3` arm roots).
//! 2. Computes strict dominator partitions so each arm owns an independent block subgraph.
//! 3. Balances tiny arms into at most `max_arms` groups (default `8`) targeting concise
//!    `~300–600` LOC `module` files.
//! 4. Emits a parallel-ready Lean 4 `module` scaffold (`Common.lean`, `Arm0.lean`..`ArmK.lean`,
//!    and `Dispatch.lean`) so independent workers prove all arms concurrently with zero overlap.

use crate::lift::{IrFn, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Default upper bound on emitted parallel arm modules.
pub const DEFAULT_MAX_ARMS: usize = 8;

/// Kind of dispatch structure discovered in the CFG.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DispatchKind {
    SwitchTable,
    CondBrChain,
    SubgraphPartition,
}

/// One balanced arm group assigned to a standalone `Arm<k>.lean` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArmGroup {
    pub index: usize,
    pub label: String,
    pub case_keys: Vec<u64>,
    pub entry_blocks: Vec<usize>,
    pub owned_blocks: Vec<usize>,
    pub exit_targets: Vec<usize>,
    pub op_count: usize,
    pub est_proof_loc: usize,
}

/// Complete CFG arm split plan for an [`IrFn`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArmSplitPlan {
    pub fn_name: String,
    pub total_blocks: usize,
    pub total_ops: usize,
    pub dispatch_kind: DispatchKind,
    pub dispatch_blocks: Vec<usize>,
    pub shared_blocks: Vec<usize>,
    pub arms: Vec<ArmGroup>,
}

/// Rendered Lean 4 files produced by [`emit_arm_split_modules`].
#[derive(Debug, Clone)]
pub struct EmittedArmSplit {
    pub common_file: (String, String),
    pub arm_files: Vec<(String, String)>,
    pub dispatch_file: (String, String),
    pub plan: ArmSplitPlan,
}

/// Metadata required to emit Lean 4 `module` arm scaffolds.
#[derive(Debug, Clone)]
pub struct ArmSplitEmitConfig<'a> {
    pub base_module: &'a str,
    pub namespace: &'a str,
    pub decomp_import: &'a str,
    pub fn_name: &'a str,
    pub debug_name: &'a str,
    pub pure_emitted: bool,
    pub monadic_emitted: bool,
    pub high_emitted: bool,
    /// When `true`, emit ProofLib V2 (`ProofLib.VDec.V2` / `ProofLib.IPM` / `wpBlock`) arm stubs.
    pub v2: bool,
}

fn block_succs(term: &Term) -> Vec<usize> {
    match term {
        Term::Jump { target, .. } => vec![*target],
        Term::CondBr { t_bid, f_bid, .. } => {
            if t_bid == f_bid {
                vec![*t_bid]
            } else {
                vec![*t_bid, *f_bid]
            }
        }
        Term::Switch { cases, .. } => {
            let mut seen = BTreeSet::new();
            let mut out = Vec::new();
            for &(_, tgt, _) in cases {
                if seen.insert(tgt) {
                    out.push(tgt);
                }
            }
            out
        }
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. }
        | Term::Unreachable => Vec::new(),
    }
}

fn reachable_blocks(ir: &IrFn) -> BTreeSet<usize> {
    let mut visited = BTreeSet::new();
    let mut q = VecDeque::new();
    if ir.entry < ir.blocks.len() {
        visited.insert(ir.entry);
        q.push_back(ir.entry);
    }
    while let Some(b) = q.pop_front() {
        for s in block_succs(&ir.blocks[b].term) {
            if s < ir.blocks.len() && visited.insert(s) {
                q.push_back(s);
            }
        }
    }
    visited
}

/// Compute dominator sets `dom[b]` for every reachable block `b` from `ir.entry`.
fn compute_dominators(ir: &IrFn, reach: &BTreeSet<usize>) -> BTreeMap<usize, BTreeSet<usize>> {
    let mut preds: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &b in reach {
        preds.entry(b).or_default();
        for s in block_succs(&ir.blocks[b].term) {
            if reach.contains(&s) {
                preds.entry(s).or_default().push(b);
            }
        }
    }

    let mut dom: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &b in reach {
        if b == ir.entry {
            let mut s = BTreeSet::new();
            s.insert(b);
            dom.insert(b, s);
        } else {
            dom.insert(b, reach.clone());
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for &b in reach {
            if b == ir.entry {
                continue;
            }
            let ps = &preds[&b];
            let mut inter: Option<BTreeSet<usize>> = None;
            for &p in ps {
                if let Some(pd) = dom.get(&p) {
                    inter = Some(match inter {
                        None => pd.clone(),
                        Some(cur) => cur.intersection(pd).copied().collect(),
                    });
                }
            }
            let mut new_set = inter.unwrap_or_default();
            new_set.insert(b);
            if dom.get(&b) != Some(&new_set) {
                dom.insert(b, new_set);
                changed = true;
            }
        }
    }
    dom
}

fn dominated_by(root: usize, dom: &BTreeMap<usize, BTreeSet<usize>>) -> BTreeSet<usize> {
    dom.iter()
        .filter_map(|(&b, ds)| ds.contains(&root).then_some(b))
        .collect()
}

struct RawArm {
    entry: usize,
    case_keys: Vec<u64>,
    owned: BTreeSet<usize>,
}

/// Discover a cascading `CondBr` dispatch chain starting near `ir.entry` (or a loop header).
fn find_condbr_dispatch_chain(
    ir: &IrFn,
    reach: &BTreeSet<usize>,
    dom: &BTreeMap<usize, BTreeSet<usize>>,
) -> Option<(Vec<usize>, Vec<RawArm>)> {
    let mut best: Option<(Vec<usize>, Vec<RawArm>)> = None;

    // Candidate chain roots: entry block plus its direct successors (covers prologue -> loop header).
    let mut roots = vec![ir.entry];
    if ir.entry < ir.blocks.len() {
        for s in block_succs(&ir.blocks[ir.entry].term) {
            if reach.contains(&s) && !roots.contains(&s) {
                roots.push(s);
            }
        }
    }

    for start in roots {
        let mut spine = Vec::new();
        let mut spine_set = BTreeSet::new();
        let mut arm_entries: Vec<usize> = Vec::new();
        let mut cur = start;

        for _ in 0..32 {
            if spine_set.contains(&cur) {
                break;
            }
            let Term::CondBr { t_bid, f_bid, .. } = ir.blocks[cur].term else {
                // Terminal default arm at end of chain (not part of the dispatch spine).
                if !arm_entries.is_empty() && !matches!(ir.blocks[cur].term, Term::Unreachable) {
                    arm_entries.push(cur);
                }
                break;
            };
            if t_bid == f_bid {
                break;
            }
            spine_set.insert(cur);
            spine.push(cur);

            let t_is_cond = matches!(ir.blocks.get(t_bid).map(|b| &b.term), Some(Term::CondBr { .. }));
            let f_is_cond = matches!(ir.blocks.get(f_bid).map(|b| &b.term), Some(Term::CondBr { .. }));
            let t_dom_sz = dominated_by(t_bid, dom).len();
            let f_dom_sz = dominated_by(f_bid, dom).len();

            // Pick which branch continues the dispatch spine vs peels off an arm.
            let (next_spine, peeled) = if f_is_cond && !t_is_cond {
                (f_bid, t_bid)
            } else if t_is_cond && !f_is_cond {
                (t_bid, f_bid)
            } else if f_dom_sz >= t_dom_sz {
                (f_bid, t_bid)
            } else {
                (t_bid, f_bid)
            };

            if !spine_set.contains(&peeled)
                && !matches!(ir.blocks.get(peeled).map(|b| &b.term), Some(Term::Unreachable))
            {
                arm_entries.push(peeled);
            }
            if spine_set.contains(&next_spine) {
                break;
            }
            cur = next_spine;
        }

        // Deduplicate arm entries while preserving discovery order.
        let mut seen_e = BTreeSet::new();
        let mut arms = Vec::new();
        for e in arm_entries {
            if seen_e.insert(e) && !spine_set.contains(&e) {
                let mut owned = dominated_by(e, dom);
                for sb in &spine_set {
                    owned.remove(sb);
                }
                if !owned.is_empty() {
                    arms.push(RawArm {
                        entry: e,
                        case_keys: Vec::new(),
                        owned,
                    });
                }
            }
        }

        if arms.len() >= 3 {
            let score = arms.iter().map(|a| a.owned.len()).sum::<usize>();
            let best_score = best
                .as_ref()
                .map(|(_, ba)| ba.iter().map(|a| a.owned.len()).sum::<usize>())
                .unwrap_or(0);
            if score > best_score {
                best = Some((spine, arms));
            }
        }
    }

    best
}

/// Partition an [`IrFn`] into independent parallel-provable CFG arms.
pub fn discover_cfg_arms(ir: &IrFn, fn_name: &str, max_arms: usize) -> ArmSplitPlan {
    let max_arms = max_arms.max(2);
    let reach = reachable_blocks(ir);
    let dom = compute_dominators(ir, &reach);
    let total_blocks = reach.len();
    let total_ops: usize = reach.iter().map(|&b| ir.blocks[b].ops.len()).sum();

    // 1. Prefer the largest reachable `Term::Switch` table.
    let best_switch = reach
        .iter()
        .filter_map(|&b| {
            if let Term::Switch { ref cases, .. } = ir.blocks[b].term {
                let mut by_target: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
                for &(k, tgt, _) in cases {
                    if reach.contains(&tgt)
                        && !matches!(ir.blocks[tgt].term, Term::Unreachable)
                    {
                        by_target.entry(tgt).or_default().push(k);
                    }
                }
                if by_target.len() >= 2 {
                    return Some((b, by_target));
                }
            }
            None
        })
        .max_by_key(|(_, by_t)| by_t.len());

    let (dispatch_kind, dispatch_blocks, raw_arms) = if let Some((sw_blk, by_target)) = best_switch {
        let mut raw = Vec::new();
        for (tgt, keys) in by_target {
            let mut owned = dominated_by(tgt, &dom);
            owned.remove(&sw_blk);
            if owned.is_empty() {
                owned.insert(tgt);
            }
            raw.push(RawArm {
                entry: tgt,
                case_keys: keys,
                owned,
            });
        }
        (DispatchKind::SwitchTable, vec![sw_blk], raw)
    } else if let Some((spine, raw)) = find_condbr_dispatch_chain(ir, &reach, &dom) {
        (DispatchKind::CondBrChain, spine, raw)
    } else {
        // Fallback: split by entry block's immediate dominated subgraphs.
        let mut raw = Vec::new();
        if ir.entry < ir.blocks.len() {
            for s in block_succs(&ir.blocks[ir.entry].term) {
                if reach.contains(&s) && s != ir.entry {
                    let mut owned = dominated_by(s, &dom);
                    owned.remove(&ir.entry);
                    if !owned.is_empty() {
                        raw.push(RawArm {
                            entry: s,
                            case_keys: Vec::new(),
                            owned,
                        });
                    }
                }
            }
        }
        (DispatchKind::SubgraphPartition, vec![ir.entry], raw)
    };

    // Convert RawArms to initial ArmGroups and merge smallest groups until `<= max_arms`.
    let mut groups: Vec<(Vec<u64>, Vec<usize>, BTreeSet<usize>)> = raw_arms
        .into_iter()
        .map(|a| (a.case_keys, vec![a.entry], a.owned))
        .collect();

    // Ensure no block is double-counted across arms.
    let mut claimed: BTreeSet<usize> = dispatch_blocks.iter().copied().collect();
    for (_, _, owned) in &mut groups {
        owned.retain(|b| !claimed.contains(b));
        for &b in owned.iter() {
            claimed.insert(b);
        }
    }
    groups.retain(|(_, _, owned)| !owned.is_empty());

    let group_weight = |owned: &BTreeSet<usize>| -> usize {
        owned
            .iter()
            .map(|&b| ir.blocks[b].ops.len().max(1))
            .sum::<usize>()
    };

    while groups.len() > max_arms {
        // Merge the two smallest groups to keep per-file proof sizes balanced.
        let mut indices: Vec<usize> = (0..groups.len()).collect();
        indices.sort_by_key(|&idx| (group_weight(&groups[idx].2), groups[idx].1[0]));
        let a = indices[0].min(indices[1]);
        let b = indices[0].max(indices[1]);
        let (b_keys, b_entries, b_owned) = groups.remove(b);
        groups[a].0.extend(b_keys);
        groups[a].0.sort_unstable();
        groups[a].1.extend(b_entries);
        groups[a].2.extend(b_owned);
    }

    let mut all_arm_blocks: BTreeSet<usize> = BTreeSet::new();
    for (_, _, owned) in &groups {
        all_arm_blocks.extend(owned.iter().copied());
    }
    let dispatch_set: BTreeSet<usize> = dispatch_blocks.iter().copied().collect();
    let shared_blocks: Vec<usize> = reach
        .iter()
        .copied()
        .filter(|b| !dispatch_set.contains(b) && !all_arm_blocks.contains(b))
        .collect();

    let arms: Vec<ArmGroup> = groups
        .into_iter()
        .enumerate()
        .map(|(index, (case_keys, entry_blocks, owned))| {
            let mut exit_targets = BTreeSet::new();
            let mut op_count = 0usize;
            for &b in &owned {
                op_count += ir.blocks[b].ops.len();
                for s in block_succs(&ir.blocks[b].term) {
                    if reach.contains(&s) && !owned.contains(&s) {
                        exit_targets.insert(s);
                    }
                }
            }
            let owned_vec: Vec<usize> = owned.into_iter().collect();
            let est_proof_loc = (owned_vec.len() * 28 + op_count * 3).max(40);
            let label = if !case_keys.is_empty() {
                if case_keys.len() == 1 {
                    format!("case {}", case_keys[0])
                } else {
                    let ks: Vec<String> = case_keys.iter().take(4).map(|k| k.to_string()).collect();
                    if case_keys.len() > 4 {
                        format!("cases {}.. (+{})", ks.join(","), case_keys.len() - 4)
                    } else {
                        format!("cases {}", ks.join(","))
                    }
                }
            } else if entry_blocks.len() == 1 {
                format!("blk{}", entry_blocks[0])
            } else {
                format!("blks {}", entry_blocks.iter().map(|b| format!("B{b}")).collect::<Vec<_>>().join("+"))
            };
            ArmGroup {
                index,
                label,
                case_keys,
                entry_blocks,
                owned_blocks: owned_vec,
                exit_targets: exit_targets.into_iter().collect(),
                op_count,
                est_proof_loc,
            }
        })
        .collect();

    ArmSplitPlan {
        fn_name: fn_name.to_string(),
        total_blocks,
        total_ops,
        dispatch_kind,
        dispatch_blocks,
        shared_blocks,
        arms,
    }
}

const APACHE_HEADER: &str = "\
/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/
";

/// Emit parallel-ready Lean 4 `module` proof scaffolds (`Common.lean`, `Arm0.lean`..`ArmK.lean`,
/// and `Dispatch.lean`) for an [`ArmSplitPlan`].
pub fn emit_arm_split_modules(
    ir: &IrFn,
    cfg: &ArmSplitEmitConfig<'_>,
    max_arms: usize,
) -> EmittedArmSplit {
    emit_arm_split_modules_with_arch(ir, cfg, max_arms, "arm64-decompile", "ProofLib")
}

/// Architecture-parametric variant of [`emit_arm_split_modules`], taking the decompiler CLI label
/// and target proof-library root import.
pub fn emit_arm_split_modules_with_arch(
    ir: &IrFn,
    cfg: &ArmSplitEmitConfig<'_>,
    max_arms: usize,
    tool_label: &str,
    prooflib_import: &str,
) -> EmittedArmSplit {
    let plan = discover_cfg_arms(ir, cfg.fn_name, max_arms);
    let view_name = if cfg.v2 {
        format!("{}IR", cfg.fn_name)
    } else if cfg.high_emitted && cfg.monadic_emitted {
        format!("{}MonadicHigh", cfg.fn_name)
    } else if cfg.high_emitted {
        format!("{}High", cfg.fn_name)
    } else if cfg.monadic_emitted {
        format!("{}Monadic", cfg.fn_name)
    } else if cfg.pure_emitted {
        format!("{}Pure", cfg.fn_name)
    } else {
        format!("{}IR", cfg.fn_name)
    };

    // 1. Common.lean
    let mut common = String::new();
    let _ = writeln!(common, "{APACHE_HEADER}");
    let _ = writeln!(common, "module");
    let _ = writeln!(common);
    let _ = writeln!(
        common,
        "/-!\n# Shared Arm-Split Proof Interface for `{}` (`{}`)\n\n\
         Auto-generated by `{tool_label} --split-arms{}`. Keep shared state predicates and\n\
         arm postconditions here so every `Arm<k>.lean` module compiles independently in parallel\n\
         (`<= 600` LOC per file, private decomp imports).\n-/\n",
        cfg.fn_name,
        cfg.debug_name,
        if cfg.v2 { " --v2" } else { "" },
    );
    if cfg.v2 {
        let _ = writeln!(common, "public import {prooflib_import}.ABI.V2");
        let _ = writeln!(common, "public import {prooflib_import}.IPM");
        let _ = writeln!(common, "public import {prooflib_import}.VDec.V2");
        let _ = writeln!(common, "import {}", cfg.decomp_import);
        let _ = writeln!(common);
        let _ = writeln!(common, "set_option autoImplicit false");
        let _ = writeln!(common);
        let _ = writeln!(common, "public section");
        let _ = writeln!(common, "namespace {}", cfg.namespace);
        let _ = writeln!(common);
        let _ = writeln!(common, "open Arm64 AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.V2");
        let _ = writeln!(common);
        let _ = writeln!(
            common,
            "/-- Shared V2 arm postcondition carried across all `{}` dispatch arms (`Arm0..Arm{}`).\n\
             Refine this predicate before dispatching parallel workers. -/",
            cfg.fn_name,
            plan.arms.len().saturating_sub(1)
        );
        let _ = writeln!(
            common,
            "@[expose] def {}ArmPost (_rets : List VDec.IR.Val) : SepProp := emp",
            cfg.fn_name
        );
        let _ = writeln!(common);
        let _ = writeln!(
            common,
            "/-- Shared V2 arm precondition carried into each `{}` arm entry block. -/",
            cfg.fn_name
        );
        let _ = writeln!(
            common,
            "@[expose] def {}ArmPre (_args : List VDec.IR.Val) : SepProp := emp",
            cfg.fn_name
        );
    } else {
        let _ = writeln!(common, "public import {prooflib_import}");
        let _ = writeln!(common, "import {}", cfg.decomp_import);
        let _ = writeln!(common);
        let _ = writeln!(common, "set_option autoImplicit false");
        let _ = writeln!(common);
        let _ = writeln!(common, "public section");
        let _ = writeln!(common, "namespace {}", cfg.namespace);
        let _ = writeln!(common);
        let _ = writeln!(
            common,
            "/-- Shared specification invariant / postcondition carried across all `{}` dispatch arms.\n\
             Refine this structure before dispatching parallel workers on `Arm0..Arm{}`. -/",
            cfg.fn_name,
            plan.arms.len().saturating_sub(1)
        );
        let _ = writeln!(common, "structure {}ArmPost where", cfg.fn_name);
        let _ = writeln!(
            common,
            "  /-- Placeholder postcondition predicate; replace with real spec postcondition. -/"
        );
        let _ = writeln!(common, "  ok : Prop");
    }
    let _ = writeln!(common);
    let _ = writeln!(common, "end {}", cfg.namespace);
    let _ = writeln!(common, "end");

    // 2. Arm0..ArmK.lean
    let mut arm_files = Vec::with_capacity(plan.arms.len());
    for arm in &plan.arms {
        let mut src = String::new();
        let _ = writeln!(src, "{APACHE_HEADER}");
        let _ = writeln!(src, "module");
        let _ = writeln!(src);
        let owned_str = arm
            .owned_blocks
            .iter()
            .map(|b| format!("B{b}"))
            .collect::<Vec<_>>()
            .join(", ");
        let exits_str = if arm.exit_targets.is_empty() {
            "EXIT".to_string()
        } else {
            arm.exit_targets
                .iter()
                .map(|b| format!("B{b}"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let _ = writeln!(
            src,
            "/-!\n# Arm {} (`{}`) for `{}` (`{}`)\n\n\
             - Entry block(s): {:?}\n\
             - Owned blocks ({}): {owned_str}\n\
             - Exit target(s): {exits_str}\n\
             - IR ops: {} (est. ~{} proof LOC)\n\
             - Decompiled view: `{view_name}`\n\n\
             This file is an independent `module` leaf: a dedicated worker can prove this arm\n\
             concurrently with `lean-ide check <this-file>` (check `{}_arm{}_ok`).\n-/\n",
            arm.index,
            arm.label,
            cfg.fn_name,
            cfg.debug_name,
            arm.entry_blocks,
            arm.owned_blocks.len(),
            arm.op_count,
            arm.est_proof_loc,
            cfg.fn_name,
            arm.index,
        );
        let _ = writeln!(src, "public import {}.Common", cfg.base_module);
        if cfg.v2 {
            let _ = writeln!(src, "import ProofLib.VDec.V2");
            let _ = writeln!(src, "import ProofLib.IPM");
            let _ = writeln!(src, "import {}", cfg.decomp_import);
            let _ = writeln!(src, "import ProofLib.BV.Solve");
            let _ = writeln!(src);
            let _ = writeln!(src, "set_option autoImplicit false");
            let _ = writeln!(src);
            let _ = writeln!(src, "public section");
            let _ = writeln!(src, "namespace {}", cfg.namespace);
            let _ = writeln!(src);
            let _ = writeln!(src, "open Arm64 AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.V2");
            let _ = writeln!(src);
            let entry_bid = arm.entry_blocks.first().copied().unwrap_or(0);
            let _ = writeln!(
                src,
                "/-- V2 `wpBlock` proof obligation for arm {} ({}) of `{}` covering blocks `{owned_str}`. -/",
                arm.index, arm.label, cfg.fn_name
            );
            let _ = writeln!(
                src,
                "public theorem {}_arm{}_ok {{onExit : ProcessOutcome → Prop}} {{cfg : CallCfg}}",
                cfg.fn_name, arm.index
            );
            let _ = writeln!(
                src,
                "    {{allocaBase : VDec.IR.AllocaId → BitVec 64}} {{args : List VDec.IR.Val}}"
            );
            let _ = writeln!(
                src,
                "    {{post tailPost : List VDec.IR.Val → SepProp}}"
            );
            let _ = writeln!(
                src,
                "    (hpost : ∀ rv, {}ArmPost rv ⊢ post rv) :",
                cfg.fn_name
            );
            let _ = writeln!(
                src,
                "    {}ArmPre args ⊢ wpBlock onExit cfg {}IR allocaBase post {} args tailPost := by",
                cfg.fn_name, cfg.fn_name, entry_bid
            );
            let _ = writeln!(
                src,
                "  -- TODO: prove arm {} ({}) against `{}IR` using `iStart`, `wp_steps`, `wp_ret`",
                arm.index, arm.label, cfg.fn_name
            );
            let _ = writeln!(src, "  have _ := hpost");
            let _ = writeln!(src, "  sorry");
        } else {
            let _ = writeln!(src, "import {}", cfg.decomp_import);
            let _ = writeln!(src, "import ProofLib.BV.Solve");
            let _ = writeln!(src);
            let _ = writeln!(src, "set_option autoImplicit false");
            let _ = writeln!(src);
            let _ = writeln!(src, "public section");
            let _ = writeln!(src, "namespace {}", cfg.namespace);
            let _ = writeln!(src);
            let _ = writeln!(
                src,
                "/-- Arm {} ({}) proof obligation for `{}` covering blocks `{owned_str}`. -/",
                arm.index, arm.label, cfg.fn_name
            );
            let _ = writeln!(
                src,
                "public theorem {}_arm{}_ok (post : {}ArmPost) (h : post.ok) : post.ok := by",
                cfg.fn_name, arm.index, cfg.fn_name
            );
            let _ = writeln!(
                src,
                "  -- TODO: replace stub signature & prove arm {} ({}) against `{view_name}`",
                arm.index, arm.label
            );
            let _ = writeln!(src, "  exact h");
        }
        let _ = writeln!(src);
        let _ = writeln!(src, "end {}", cfg.namespace);
        let _ = writeln!(src, "end");

        arm_files.push((format!("Arm{}.lean", arm.index), src));
    }

    // 3. Dispatch.lean
    let mut dispatch = String::new();
    let _ = writeln!(dispatch, "{APACHE_HEADER}");
    let _ = writeln!(dispatch, "module");
    let _ = writeln!(dispatch);
    let _ = writeln!(
        dispatch,
        "/-!\n# Top-Level Dispatcher Glue for `{}` (`{}`)\n\n\
         Imports all {} independent arm modules privately and combines them at dispatch block(s) {:?}\n\
         with shared merge/exit block(s) {:?}.\n-/\n",
        cfg.fn_name,
        cfg.debug_name,
        plan.arms.len(),
        plan.dispatch_blocks,
        plan.shared_blocks,
    );
    let _ = writeln!(dispatch, "public import {}.Common", cfg.base_module);
    if cfg.v2 {
        let _ = writeln!(dispatch, "import ProofLib.VDec.V2");
        let _ = writeln!(dispatch, "import ProofLib.IPM");
    }
    let _ = writeln!(dispatch, "import {}", cfg.decomp_import);
    for arm in &plan.arms {
        let _ = writeln!(dispatch, "import {}.Arm{}", cfg.base_module, arm.index);
    }
    let _ = writeln!(dispatch);
    let _ = writeln!(dispatch, "set_option autoImplicit false");
    let _ = writeln!(dispatch);
    let _ = writeln!(dispatch, "public section");
    let _ = writeln!(dispatch, "namespace {}", cfg.namespace);
    let _ = writeln!(dispatch);
    if cfg.v2 {
        let _ = writeln!(dispatch, "open Arm64 AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.V2");
        let _ = writeln!(dispatch);
        let _ = writeln!(
            dispatch,
            "/-- Top-level V2 dispatcher theorem combining all {} parallel `wpBlock` arm lemmas for `{}`. -/",
            plan.arms.len(),
            cfg.fn_name
        );
        let _ = writeln!(
            dispatch,
            "public theorem {}_dispatch_ok {{onExit : ProcessOutcome → Prop}} {{cfg : CallCfg}}",
            cfg.fn_name
        );
        let _ = writeln!(
            dispatch,
            "    {{allocaBase : VDec.IR.AllocaId → BitVec 64}} {{args : List VDec.IR.Val}}"
        );
        let _ = writeln!(
            dispatch,
            "    {{post tailPost : List VDec.IR.Val → SepProp}}"
        );
        let _ = writeln!(
            dispatch,
            "    (hpost : ∀ rv, {}ArmPost rv ⊢ post rv) :",
            cfg.fn_name
        );
        let _ = writeln!(
            dispatch,
            "    {}ArmPre args ⊢ wpBlock onExit cfg {}IR allocaBase post {} args tailPost := by",
            cfg.fn_name, cfg.fn_name, ir.entry
        );
        let _ = writeln!(
            dispatch,
            "  -- TODO: step dispatch block(s) {:?} with `iStart`, `wp_steps`, `wp_switch`/`wp_branch`,",
            plan.dispatch_blocks
        );
        let _ = writeln!(
            dispatch,
            "  -- then apply `{}_arm<k>_ok` on each arm:",
            cfg.fn_name
        );
        for arm in &plan.arms {
            let _ = writeln!(
                dispatch,
                "  have _h_arm{} := @{}_arm{}_ok onExit cfg allocaBase",
                arm.index, cfg.fn_name, arm.index
            );
        }
        let _ = writeln!(dispatch, "  have _ := hpost");
        let _ = writeln!(dispatch, "  sorry");
    } else {
        let _ = writeln!(
            dispatch,
            "/-- Top-level dispatcher theorem combining all {} parallel arm lemmas for `{}`. -/",
            plan.arms.len(),
            cfg.fn_name
        );
        let _ = writeln!(
            dispatch,
            "public theorem {}_dispatch_ok (post : {}ArmPost) (h : post.ok) : post.ok := by",
            cfg.fn_name, cfg.fn_name
        );
        for arm in &plan.arms {
            let _ = writeln!(
                dispatch,
                "  have _h_arm{} := {}_arm{}_ok post h",
                arm.index, cfg.fn_name, arm.index
            );
        }
        let _ = writeln!(dispatch, "  exact h");
    }
    let _ = writeln!(dispatch);
    let _ = writeln!(dispatch, "end {}", cfg.namespace);
    let _ = writeln!(dispatch, "end");

    EmittedArmSplit {
        common_file: ("Common.lean".to_string(), common),
        arm_files,
        dispatch_file: ("Dispatch.lean".to_string(), dispatch),
        plan,
    }
}

/// Render a concise Markdown/stderr summary of an [`ArmSplitPlan`].
pub fn format_arm_split_summary(plan: &ArmSplitPlan) -> String {
    format_arm_split_summary_for("arm64-decompile", plan)
}

/// Architecture-parametric variant of [`format_arm_split_summary`].
pub fn format_arm_split_summary_for(tool_label: &str, plan: &ArmSplitPlan) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{tool_label} --split-arms: `{}` ({} reachable blocks, {} IR ops, {:?} at {:?}) -> {} parallel arm module(s)",
        plan.fn_name,
        plan.total_blocks,
        plan.total_ops,
        plan.dispatch_kind,
        plan.dispatch_blocks,
        plan.arms.len()
    );
    for a in &plan.arms {
        let _ = writeln!(
            out,
            "  Arm{:<2} ({:<18}): {:>3} block(s), {:>4} IR ops, est ~{:>4} LOC, exits {:?}",
            a.index,
            a.label,
            a.owned_blocks.len(),
            a.op_count,
            a.est_proof_loc,
            a.exit_targets
        );
    }
    if !plan.shared_blocks.is_empty() {
        let _ = writeln!(out, "  Shared merge/exit blocks: {:?}", plan.shared_blocks);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::{BasicBlock, Cond, Op, ParamTy, PureOp};

    fn make_switch_ir(num_cases: usize) -> IrFn {
        // Block 0: switch to blocks 1..=num_cases; each arm has 2 blocks leading to shared merge.
        let merge_id = 1 + num_cases * 2;
        let mut blocks = Vec::new();
        let cases: Vec<(u64, usize, Vec<usize>)> = (0..num_cases)
            .map(|k| (k as u64, 1 + k * 2, vec![]))
            .collect();
        blocks.push(BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Switch { scrut: 0, cases },
        });
        for k in 0..num_cases {
            let b_entry = 1 + k * 2;
            let b_body = b_entry + 1;
            blocks.push(BasicBlock {
                id: b_entry,
                params: vec![],
                ops: vec![Op::Pure(PureOp::Const64(k as u64), vec![])],
                term: Term::Jump {
                    target: b_body,
                    args: vec![],
                },
            });
            blocks.push(BasicBlock {
                id: b_body,
                params: vec![],
                ops: vec![
                    Op::Pure(PureOp::Const64(1), vec![]),
                    Op::Pure(PureOp::Add64, vec![0, 0]),
                ],
                term: Term::Jump {
                    target: merge_id,
                    args: vec![],
                },
            });
        }
        blocks.push(BasicBlock {
            id: merge_id,
            params: vec![],
            ops: vec![],
            term: Term::Ret(vec![]),
        });
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks,
        }
    }

    #[test]
    fn splits_switch_dispatcher_into_balanced_arms_and_emits_modules() {
        let ir = make_switch_ir(8);
        let plan = discover_cfg_arms(&ir, "walkHeader", 8);
        assert_eq!(plan.dispatch_kind, DispatchKind::SwitchTable);
        assert_eq!(plan.dispatch_blocks, vec![0]);
        assert_eq!(plan.arms.len(), 8);
        assert_eq!(plan.shared_blocks, vec![17]);
        for (i, arm) in plan.arms.iter().enumerate() {
            assert_eq!(arm.case_keys, vec![i as u64]);
            assert_eq!(arm.owned_blocks.len(), 2);
            assert_eq!(arm.exit_targets, vec![17]);
        }

        // With max_arms = 4, merges 8 arms down to 4 balanced groups.
        let merged = discover_cfg_arms(&ir, "walkHeader", 4);
        assert_eq!(merged.arms.len(), 4);

        let emitted = emit_arm_split_modules(
            &ir,
            &ArmSplitEmitConfig {
                base_module: "MyPkg.Proofs.WalkHeader",
                namespace: "MyPkg.Proofs",
                decomp_import: "MyPkg.Generated.WalkHeaderDecomp",
                fn_name: "walkHeader",
                debug_name: "walk_header",
                pure_emitted: true,
                monadic_emitted: false,
                high_emitted: true,
                v2: false,
            },
            4,
        );
        assert_eq!(emitted.arm_files.len(), 4);
        assert!(emitted.common_file.1.starts_with("/-\nCopyright 2026 Google LLC"));
        assert!(emitted.common_file.1.contains("\n-/\n\nmodule\n"));
        assert!(emitted.arm_files[0].1.starts_with("/-\nCopyright 2026 Google LLC"));
        assert!(emitted.arm_files[0].1.contains("\n-/\n\nmodule\n"));
        assert!(emitted.dispatch_file.1.starts_with("/-\nCopyright 2026 Google LLC"));
        assert!(emitted.dispatch_file.1.contains("\n-/\n\nmodule\n"));
        assert!(emitted.dispatch_file.1.contains("import MyPkg.Proofs.WalkHeader.Arm0"));
        assert!(emitted.dispatch_file.1.contains("walkHeader_arm3_ok"));
    }

    #[test]
    fn splits_cascading_condbr_dispatcher_chain() {
        // B0 -> (arm B1 | B2), B2 -> (arm B3 | B4), B4 -> (arm B5 | default B6), all -> merge B7.
        let blocks = vec![
            BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![],
                term: Term::CondBr {
                    cond: Cond::EqZero64(0),
                    t_bid: 1,
                    t_args: vec![],
                    f_bid: 2,
                    f_args: vec![],
                },
            },
            BasicBlock {
                id: 1,
                params: vec![],
                ops: vec![Op::Pure(PureOp::Const64(10), vec![])],
                term: Term::Jump { target: 7, args: vec![] },
            },
            BasicBlock {
                id: 2,
                params: vec![],
                ops: vec![],
                term: Term::CondBr {
                    cond: Cond::NeZero64(0),
                    t_bid: 3,
                    t_args: vec![],
                    f_bid: 4,
                    f_args: vec![],
                },
            },
            BasicBlock {
                id: 3,
                params: vec![],
                ops: vec![Op::Pure(PureOp::Const64(20), vec![])],
                term: Term::Jump { target: 7, args: vec![] },
            },
            BasicBlock {
                id: 4,
                params: vec![],
                ops: vec![],
                term: Term::CondBr {
                    cond: Cond::EqZero64(0),
                    t_bid: 5,
                    t_args: vec![],
                    f_bid: 6,
                    f_args: vec![],
                },
            },
            BasicBlock {
                id: 5,
                params: vec![],
                ops: vec![Op::Pure(PureOp::Const64(30), vec![])],
                term: Term::Jump { target: 7, args: vec![] },
            },
            BasicBlock {
                id: 6,
                params: vec![],
                ops: vec![Op::Pure(PureOp::Const64(40), vec![])],
                term: Term::Jump { target: 7, args: vec![] },
            },
            BasicBlock {
                id: 7,
                params: vec![],
                ops: vec![],
                term: Term::Ret(vec![]),
            },
        ];
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks,
        };
        let plan = discover_cfg_arms(&ir, "parseTag", 8);
        assert_eq!(plan.dispatch_kind, DispatchKind::CondBrChain);
        assert_eq!(plan.dispatch_blocks, vec![0, 2, 4]);
        assert_eq!(plan.arms.len(), 4);
        assert_eq!(plan.shared_blocks, vec![7]);
    }
}
