// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Pure-Rust LLVM-22 compiler-oracle sidecar parser and symbol index for `arm64-decompile`.
//!
//! Consumes compiler-emitted sidecar artifacts with zero C++ / `llvm-sys` dependencies:
//! - LLVM textual IR (`.ll`): exact AAPCS64 `arg_regs`/`ret_regs`/`sret`, `noreturn`,
//!   `ParamKind` (pointer vs integer/float/aggregate), `RO`/`WO`/`RW`/`noalias`/
//!   `dereferenceable`/`captures`, `!tbaa` accesses, `nuw`/`nsw` loop induction variables,
//!   `memcpy`/`memset`/`memmove`/`memcmp` sites, `@_ZTV` vtable globals, LLVM `alias`es,
//!   and indirect-call vtable slot metadata.
//! - `rustc --emit=mir` textual MIR (`.mir`): Rust `&[T]`/`&mut [T]`/`&T`/`&mut T`/
//!   `Option`/`Result` parameter/return borrow roles, debug names, inlined scopes, and
//!   generic monomorphization call sites.
//! - Clang `-Xclang -fdump-record-layouts` and `-Xclang -fdump-vtable-layouts`: C/C++
//!   struct/class/union/bitfield layouts and Itanium vtable slot maps joined against
//!   `.ll` `@_ZTV` globals.
//! - LLVM optimization remarks: Clang `-fsave-optimization-record=yaml` (`.opt.yaml`)
//!   and `rustc -C remark=all` logs.
//!
//! All oracle metadata is strictly advisory: translation soundness is always certified
//! against the machine bytes by `decide +kernel` in Lean.

#![allow(dead_code)]

use anyhow::{Context, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

// ============================================================================
// 1. Pure-Rust LLVM Textual IR (`.ll`) Parser
// ============================================================================

/// Coarse LLVM parameter type classification used for AAPCS64 slot assignment and
/// pointer-vs-scalar alias filtering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamKind {
    Pointer,
    Integer(u32),
    Float,
    Aggregate(String),
}

/// Memory access role inferred from LLVM parameter attributes on a `ptr` parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessRole {
    ReadOnly,
    WriteOnly,
    ReadWrite,
    ReadNone,
}

impl AccessRole {
    pub fn as_str(self) -> &'static str {
        match self {
            AccessRole::ReadOnly => "RO",
            AccessRole::WriteOnly => "WO",
            AccessRole::ReadWrite => "RW",
            AccessRole::ReadNone => "NONE",
        }
    }
}

/// Single parsed LLVM function parameter and its AAPCS64 register slot mapping.
#[derive(Debug, Clone)]
pub struct LlParam {
    pub index: usize,
    pub name: Option<String>,
    pub ty: String,
    pub kind: ParamKind,
    pub reg_slots: Vec<u8>,
    pub is_sret: bool,
    pub sret_ty: Option<String>,
    pub is_byval: bool,
    pub noalias: bool,
    pub nonnull: bool,
    pub readonly: bool,
    pub writeonly: bool,
    pub readnone: bool,
    pub captures: Option<String>,
    pub dereferenceable: Option<u64>,
    pub align: Option<u64>,
    pub range: Option<String>,
}

impl LlParam {
    pub fn access_role(&self) -> Option<AccessRole> {
        if self.kind != ParamKind::Pointer {
            return None;
        }
        if self.readnone {
            Some(AccessRole::ReadNone)
        } else if self.readonly {
            Some(AccessRole::ReadOnly)
        } else if self.writeonly {
            Some(AccessRole::WriteOnly)
        } else {
            Some(AccessRole::ReadWrite)
        }
    }
}

/// Parsed LLVM function attribute group (`attributes #N = { ... }`).
#[derive(Debug, Clone, Default)]
pub struct FnAttrGroup {
    pub noreturn: bool,
    pub nounwind: bool,
    pub willreturn: bool,
    pub readonly: bool,
    pub writeonly: bool,
    pub readnone: bool,
    pub cold: bool,
    pub memory: Option<String>,
}

/// Bulk memory operation (`memcpy`, `memset`, `memmove`, `memcmp`) observed in an IR body.
#[derive(Debug, Clone)]
pub struct MemOpSite {
    pub kind: String,
    pub callee: String,
    pub raw_args: String,
}

/// Loop induction variable update tagged with `nuw` and/or `nsw` in LLVM IR.
#[derive(Debug, Clone)]
pub struct LoopIvInfo {
    pub phi_var: String,
    pub step_var: String,
    pub nuw: bool,
    pub nsw: bool,
    pub op: String,
}

/// Indirect call site (`call ... %fn_ptr(...)`) extracted from an LLVM function body,
/// including recovered Itanium vtable slot metadata when dispatched through a vptr.
#[derive(Debug, Clone)]
pub struct IndirectCallSite {
    pub ret_ty: String,
    pub arg_types: Vec<String>,
    pub arg_count: usize,
    pub ret_count: usize,
    pub uses_sret: bool,
    pub is_tail: bool,
    pub vtable_byte_offset: Option<u64>,
    pub vtable_slot: Option<usize>,
}

/// Parsed LLVM function definition or declaration with exact AAPCS64 ABI summary.
#[derive(Debug, Clone)]
pub struct LlFunction {
    pub name: String,
    pub is_definition: bool,
    pub linkage: String,
    pub calling_conv: String,
    pub ret_ty: String,
    pub params: Vec<LlParam>,
    /// Ordered AAPCS64 entry GPRs (`x8` first when `uses_sret` is true, matching `abiEntryLocsSret`).
    pub arg_regs: Vec<u8>,
    pub ret_regs: Vec<u8>,
    pub uses_sret: bool,
    pub noreturn: bool,
    pub memory_effect: Option<String>,
    pub attrs: FnAttrGroup,
    pub tbaa_tags_used: BTreeSet<u32>,
    pub tbaa_struct_accesses: Vec<(String, u64)>,
    pub nuw_nsw_ivs: Vec<LoopIvInfo>,
    pub mem_ops: Vec<MemOpSite>,
    pub indirect_calls: Vec<IndirectCallSite>,
    pub direct_callees: BTreeSet<String>,
}

impl LlFunction {
    /// Number of positional `x0..x7` argument registers (excluding `x8` sret).
    pub fn positional_arg_count(&self) -> usize {
        self.arg_regs
            .iter()
            .filter(|&&r| r < 8)
            .map(|&r| (r as usize) + 1)
            .max()
            .unwrap_or(0)
    }

    /// Ordered entry argument registers with `x8` first when `uses_sret` is true
    /// (matching `abiEntryLocsSret`).
    pub fn ordered_entry_args(&self) -> Vec<u8> {
        let mut regs = Vec::new();
        if self.uses_sret {
            regs.push(8);
        }
        let n = self.positional_arg_count();
        for r in 0..n as u8 {
            regs.push(r);
        }
        regs
    }

    /// Look up the [`LlParam`] assigned to AAPCS64 integer register `reg` (`0..=8`).
    pub fn param_for_reg(&self, reg: u8) -> Option<&LlParam> {
        self.params.iter().find(|p| p.reg_slots.contains(&reg))
    }

    /// Look up the [`ParamKind`] assigned to AAPCS64 integer register `reg` (`0..=8`).
    pub fn param_kind_for_reg(&self, reg: u8) -> Option<&ParamKind> {
        self.param_for_reg(reg).map(|p| &p.kind)
    }

    /// True if any parameter might be passed in AAPCS64 FP/SIMD registers (`v0..v7`).
    pub fn may_use_simd_args(&self) -> bool {
        self.params
            .iter()
            .any(|p| !matches!(p.kind, ParamKind::Pointer | ParamKind::Integer(_)))
    }

    /// True if the return type might be returned in AAPCS64 FP/SIMD registers (`v0..v7`).
    pub fn may_use_simd_ret(&self) -> bool {
        let t = self.ret_ty.trim();
        if t == "void" {
            return false;
        }
        !matches!(
            classify_llvm_type(t),
            ParamKind::Pointer | ParamKind::Integer(_)
        )
    }

    /// Pairwise pointer-alias summary `(noalias_disjoint_pairs, may_alias_ptr_pairs)`.
    /// Excludes integer (`size_t`) and `sret` parameters.
    pub fn pointer_alias_pairs(&self) -> (Vec<(usize, usize)>, Vec<(usize, usize)>) {
        let ptr_params: Vec<&LlParam> = self
            .params
            .iter()
            .filter(|p| p.kind == ParamKind::Pointer && !p.is_sret)
            .collect();
        let mut disjoint = Vec::new();
        let mut may_alias = Vec::new();
        for i in 0..ptr_params.len() {
            for j in (i + 1)..ptr_params.len() {
                let a = ptr_params[i];
                let b = ptr_params[j];
                let both_ro = a.readonly && b.readonly;
                if !both_ro {
                    if a.noalias || b.noalias {
                        disjoint.push((a.index, b.index));
                    } else {
                        may_alias.push((a.index, b.index));
                    }
                }
            }
        }
        (disjoint, may_alias)
    }
}

/// Parsed `!tbaa` metadata node.
#[derive(Debug, Clone)]
pub struct TbaaNode {
    pub id: u32,
    pub label: Option<String>,
    pub fields: Vec<(u32, u64)>,
    pub access_tag: Option<(u32, u32, u64)>,
}

/// Parsed Itanium C++ vtable global (`@_ZTV...`) mapping raw array index to mangled target symbol.
#[derive(Debug, Clone)]
pub struct LlVtableGlobal {
    pub symbol: String,
    pub entries: Vec<Option<String>>,
}

/// Parsed contents of a single LLVM textual IR (`.ll`) module.
#[derive(Debug, Default)]
pub struct LlModule {
    pub functions: Vec<LlFunction>,
    pub aliases: BTreeMap<String, String>,
    pub attr_groups: BTreeMap<u32, FnAttrGroup>,
    pub tbaa_nodes: BTreeMap<u32, TbaaNode>,
    pub vtables: BTreeMap<String, LlVtableGlobal>,
    pub parse_warnings: Vec<String>,
}

impl LlModule {
    pub fn by_name(&self) -> BTreeMap<&str, &LlFunction> {
        let mut m = BTreeMap::new();
        for f in &self.functions {
            m.entry(f.name.as_str())
                .and_modify(|cur: &mut &LlFunction| {
                    if !cur.is_definition && f.is_definition {
                        *cur = f;
                    }
                })
                .or_insert(f);
        }
        m
    }
}

/// Parse an LLVM textual IR (`.ll`) file into an [`LlModule`].
pub fn parse_ll(text: &str) -> LlModule {
    let mut module = LlModule::default();

    // Pass 1: parse attribute groups, vtable globals, aliases, and TBAA metadata nodes.
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("attributes #") {
            if let Some((id, grp)) = parse_attr_group(rest) {
                module.attr_groups.insert(id, grp);
            }
        } else if trimmed.starts_with("@_ZTV") {
            if let Some(vt) = parse_vtable_global(trimmed) {
                module.vtables.insert(vt.symbol.clone(), vt);
            }
        } else if trimmed.starts_with('@') && trimmed.contains(" alias ") {
            if let Some((alias_sym, target_sym)) = parse_llvm_alias(trimmed) {
                module.aliases.insert(alias_sym, target_sym);
            }
        } else if trimmed.starts_with('!') && trimmed.contains(" = !{") {
            if let Some(node) = parse_tbaa_node(trimmed) {
                module.tbaa_nodes.insert(node.id, node);
            }
        }
    }

    // Pass 2: parse function definitions (+ bodies) and declarations.
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed.starts_with("define ") {
            let mut header = trimmed.to_string();
            while !header.contains('{') && i + 1 < lines.len() {
                i += 1;
                header.push(' ');
                header.push_str(lines[i].trim());
            }
            let body_start = i + 1;
            let mut body_end = body_start;
            while body_end < lines.len() && lines[body_end].trim() != "}" {
                body_end += 1;
            }
            match parse_fn_header(&header, true, &module.attr_groups) {
                Some(mut func) => {
                    analyze_fn_body(&lines[body_start..body_end], &mut func, &module.tbaa_nodes);
                    module.functions.push(func);
                }
                None => module.parse_warnings.push(format!(
                    "failed to parse define at line {}: {}",
                    i + 1,
                    &header[..header.len().min(120)]
                )),
            }
            i = body_end + 1;
            continue;
        } else if trimmed.starts_with("declare ") {
            match parse_fn_header(trimmed, false, &module.attr_groups) {
                Some(func) => module.functions.push(func),
                None => module.parse_warnings.push(format!(
                    "failed to parse declare at line {}: {}",
                    i + 1,
                    &trimmed[..trimmed.len().min(120)]
                )),
            }
        }
        i += 1;
    }

    module
}

fn parse_attr_group(rest: &str) -> Option<(u32, FnAttrGroup)> {
    let eq = rest.find('=')?;
    let id: u32 = rest[..eq].trim().parse().ok()?;
    let open = rest.find('{')?;
    let close = rest.rfind('}')?;
    let body = &rest[open + 1..close];
    Some((id, parse_attr_tokens(body)))
}

fn parse_attr_tokens(body: &str) -> FnAttrGroup {
    let mut g = FnAttrGroup::default();
    for tok in split_top_level_whitespace(body) {
        if tok == "noreturn" {
            g.noreturn = true;
        } else if tok == "nounwind" {
            g.nounwind = true;
        } else if tok == "willreturn" {
            g.willreturn = true;
        } else if tok == "readonly" {
            g.readonly = true;
        } else if tok == "writeonly" {
            g.writeonly = true;
        } else if tok == "readnone" {
            g.readnone = true;
        } else if tok == "cold" {
            g.cold = true;
        } else if tok.starts_with("memory(") && tok.ends_with(')') {
            g.memory = Some(tok.to_string());
        }
    }
    if g.memory.is_none() {
        if g.readnone {
            g.memory = Some("memory(none)".to_string());
        } else if g.readonly {
            g.memory = Some("memory(read)".to_string());
        } else if g.writeonly {
            g.memory = Some("memory(write)".to_string());
        }
    }
    g
}

fn parse_llvm_alias(line: &str) -> Option<(String, String)> {
    let eq = line.find('=')?;
    let alias_sym = line[1..eq].trim().trim_matches('"').to_string();
    let after_eq = &line[eq + 1..];
    let at_pos = after_eq.rfind('@')?;
    let target_raw = &after_eq[at_pos + 1..];
    let target_sym = target_raw
        .split(|c: char| c.is_whitespace() || c == ',' || c == ')')
        .next()?
        .trim_matches('"')
        .to_string();
    Some((alias_sym, target_sym))
}

fn parse_vtable_global(line: &str) -> Option<LlVtableGlobal> {
    let eq = line.find('=')?;
    let symbol = line[1..eq].trim().trim_matches('"').to_string();
    let start_pat = "x ptr] [";
    let pos = line.find(start_pat)? + start_pat.len();
    let end = line[pos..].find(']')? + pos;
    let body = &line[pos..end];
    let mut entries = Vec::new();
    for item in split_top_level_commas(body) {
        let t = item.trim();
        if let Some(at) = t.find('@') {
            let sym_part = &t[at + 1..];
            let sym = sym_part
                .split(|c: char| c.is_whitespace() || c == ',' || c == ')')
                .next()
                .unwrap_or("")
                .trim_matches('"')
                .to_string();
            entries.push(Some(sym));
        } else {
            entries.push(None);
        }
    }
    Some(LlVtableGlobal { symbol, entries })
}

fn parse_tbaa_node(line: &str) -> Option<TbaaNode> {
    let eq = line.find(" = !{")?;
    let id: u32 = line[1..eq].trim().parse().ok()?;
    let end = line.rfind('}')?;
    let inner = &line[eq + 5..end];
    let parts: Vec<&str> = split_top_level_commas(inner)
        .into_iter()
        .map(|s| s.trim())
        .collect();
    if parts.is_empty() {
        return None;
    }
    // Case A: access tag `!{!base, !access, i64 offset[, i64 imm]}`
    if parts.len() >= 3
        && parts[0].starts_with('!')
        && !parts[0].starts_with("!\"")
        && parts[1].starts_with('!')
        && !parts[1].starts_with("!\"")
    {
        let base_id = parts[0][1..].parse::<u32>().ok()?;
        let acc_id = parts[1][1..].parse::<u32>().ok()?;
        let off = parts[2].strip_prefix("i64 ")?.trim().parse::<u64>().ok()?;
        return Some(TbaaNode {
            id,
            label: None,
            fields: Vec::new(),
            access_tag: Some((base_id, acc_id, off)),
        });
    }
    // Case B: scalar/struct type node `!{!"name", !parent, i64 0, ...}`
    if let Some(lbl) = parts[0].strip_prefix("!\"").and_then(|s| s.strip_suffix('"')) {
        let mut fields = Vec::new();
        let mut idx = 1;
        while idx + 1 < parts.len() {
            if let (Some(cid_s), Some(off_s)) = (
                parts[idx].strip_prefix('!'),
                parts[idx + 1].strip_prefix("i64 "),
            ) {
                if let (Ok(cid), Ok(off)) = (cid_s.parse::<u32>(), off_s.trim().parse::<u64>()) {
                    fields.push((cid, off));
                }
            }
            idx += 2;
        }
        return Some(TbaaNode {
            id,
            label: Some(lbl.to_string()),
            fields,
            access_tag: None,
        });
    }
    None
}

fn parse_fn_header(
    header: &str,
    is_definition: bool,
    attr_groups: &BTreeMap<u32, FnAttrGroup>,
) -> Option<LlFunction> {
    let rest = if is_definition {
        header.strip_prefix("define ")?
    } else {
        header.strip_prefix("declare ")?
    };

    let at_pos = find_top_level_at(rest)?;
    let prefix = rest[..at_pos].trim();
    let after_at = &rest[at_pos + 1..];

    let (name, open_paren_rel) = if let Some(quoted) = after_at.strip_prefix('"') {
        let end_q = quoted.find('"')?;
        let nm = quoted[..end_q].to_string();
        let open_p = after_at[end_q + 2..].find('(')? + end_q + 2;
        (nm, open_p)
    } else {
        let open_p = after_at.find('(')?;
        (after_at[..open_p].trim().to_string(), open_p)
    };

    let close_paren_rel = find_matching_paren(after_at, open_paren_rel)?;
    let params_str = &after_at[open_paren_rel + 1..close_paren_rel];
    let suffix = after_at[close_paren_rel + 1..].trim();

    let (linkage, calling_conv, ret_ty) = parse_prefix_and_ret_ty(prefix);

    let mut attrs = FnAttrGroup::default();
    let suffix_head = suffix.split('{').next().unwrap_or(suffix);
    for tok in split_top_level_whitespace(suffix_head) {
        if let Some(num) = tok.strip_prefix('#') {
            if let Ok(id) = num.parse::<u32>() {
                if let Some(g) = attr_groups.get(&id) {
                    merge_attr_group(&mut attrs, g);
                }
            }
        } else if tok == "noreturn" {
            attrs.noreturn = true;
        } else if tok.starts_with("memory(") && tok.ends_with(')') {
            attrs.memory = Some(tok.to_string());
        } else if tok == "readonly" {
            attrs.readonly = true;
        } else if tok == "writeonly" {
            attrs.writeonly = true;
        } else if tok == "readnone" {
            attrs.readnone = true;
        } else if tok == "cold" {
            attrs.cold = true;
        }
    }

    let mut params = Vec::new();
    let mut next_gpr: u8 = 0;
    let mut uses_sret = false;

    if !params_str.trim().is_empty() {
        for (idx, raw_param) in split_top_level_commas(params_str).into_iter().enumerate() {
            let raw = raw_param.trim();
            if raw == "..." {
                continue;
            }
            let mut p = parse_single_param(idx, raw)?;
            if p.is_sret {
                uses_sret = true;
                p.reg_slots.push(8);
            } else {
                p.reg_slots = assign_aapcs64_gpr_slots(&mut next_gpr, &p.kind, &p.ty);
            }
            params.push(p);
        }
    }

    // Order `x8` first when `uses_sret` is true to match `abiEntryLocsSret`, followed by the
    // exact assigned `x0..x7` register slots (preserving AAPCS64 C.3 alignment gaps and C.11 spills).
    let mut arg_regs = Vec::new();
    if uses_sret {
        arg_regs.push(8);
    }
    for p in &params {
        if !p.is_sret {
            arg_regs.extend(p.reg_slots.iter().copied());
        }
    }

    let ret_regs = if uses_sret || ret_ty == "void" {
        Vec::new()
    } else {
        let slots = aapcs64_ret_gpr_slots(&ret_ty);
        (0..slots as u8).collect()
    };

    Some(LlFunction {
        name,
        is_definition,
        linkage,
        calling_conv,
        ret_ty,
        params,
        arg_regs,
        ret_regs,
        uses_sret,
        noreturn: attrs.noreturn,
        memory_effect: attrs.memory.clone(),
        attrs,
        tbaa_tags_used: BTreeSet::new(),
        tbaa_struct_accesses: Vec::new(),
        nuw_nsw_ivs: Vec::new(),
        mem_ops: Vec::new(),
        indirect_calls: Vec::new(),
        direct_callees: BTreeSet::new(),
    })
}

fn merge_attr_group(dst: &mut FnAttrGroup, src: &FnAttrGroup) {
    dst.noreturn |= src.noreturn;
    dst.nounwind |= src.nounwind;
    dst.willreturn |= src.willreturn;
    dst.readonly |= src.readonly;
    dst.writeonly |= src.writeonly;
    dst.readnone |= src.readnone;
    dst.cold |= src.cold;
    if dst.memory.is_none() {
        dst.memory = src.memory.clone();
    }
}

fn parse_prefix_and_ret_ty(prefix: &str) -> (String, String, String) {
    let tokens = split_top_level_whitespace(prefix);
    let mut linkage = String::new();
    let mut cc = "ccc".to_string();
    let mut idx = 0;

    let linkage_kws = [
        "private",
        "internal",
        "available_externally",
        "linkonce",
        "weak",
        "common",
        "appending",
        "extern_weak",
        "linkonce_odr",
        "weak_odr",
        "external",
        "dso_local",
        "dso_preemptable",
        "hidden",
        "protected",
        "default",
        "dllimport",
        "dllexport",
        "unnamed_addr",
        "local_unnamed_addr",
    ];
    let cc_kws = [
        "ccc",
        "fastcc",
        "coldcc",
        "aarch64_vector_pcs",
        "tailcc",
        "swiftcc",
        "swifttailcc",
        "preserve_mostcc",
        "preserve_allcc",
    ];
    let ret_attr_kws = [
        "noundef",
        "zeroext",
        "signext",
        "inreg",
        "noalias",
        "nonnull",
        "readonly",
        "writeonly",
        "writable",
        "dead_on_unwind",
    ];

    while idx < tokens.len() {
        let t = tokens[idx];
        if linkage_kws.contains(&t) {
            if !linkage.is_empty() {
                linkage.push(' ');
            }
            linkage.push_str(t);
            idx += 1;
        } else if cc_kws.contains(&t) {
            cc = t.to_string();
            idx += 1;
        } else if ret_attr_kws.contains(&t)
            || t.starts_with("dereferenceable")
            || t.starts_with("range(")
            || t.starts_with("align(")
            || t.starts_with("captures(")
            || t.starts_with("initializes(")
        {
            idx += 1;
        } else if t == "align" && idx + 1 < tokens.len() {
            idx += 2;
        } else {
            break;
        }
    }

    let ret_ty = if idx < tokens.len() {
        tokens[idx..].join(" ")
    } else {
        "void".to_string()
    };
    (linkage, cc, ret_ty)
}

fn parse_single_param(index: usize, raw: &str) -> Option<LlParam> {
    let tokens = split_top_level_whitespace(raw);
    if tokens.is_empty() {
        return None;
    }

    let ty = tokens[0].to_string();
    let kind = classify_llvm_type(&ty);

    let mut p = LlParam {
        index,
        name: None,
        ty,
        kind,
        reg_slots: Vec::new(),
        is_sret: false,
        sret_ty: None,
        is_byval: false,
        noalias: false,
        nonnull: false,
        readonly: false,
        writeonly: false,
        readnone: false,
        captures: None,
        dereferenceable: None,
        align: None,
        range: None,
    };

    let mut k = 1;
    while k < tokens.len() {
        let tok = tokens[k];
        if let Some(rest) = tok.strip_prefix('%') {
            p.name = Some(rest.trim_matches('"').to_string());
        } else if tok == "noalias" {
            p.noalias = true;
        } else if tok == "nonnull" {
            p.nonnull = true;
        } else if tok == "readonly" {
            p.readonly = true;
        } else if tok == "writeonly" {
            p.writeonly = true;
        } else if tok == "readnone" {
            p.readnone = true;
        } else if tok == "nocapture" {
            p.captures = Some("captures(none)".to_string());
        } else if tok.starts_with("captures(") && tok.ends_with(')') {
            p.captures = Some(tok.to_string());
        } else if let Some(inner) = tok.strip_prefix("sret(").and_then(|s| s.strip_suffix(')')) {
            p.is_sret = true;
            p.sret_ty = Some(inner.to_string());
        } else if tok == "sret" {
            p.is_sret = true;
        } else if tok.starts_with("byval(") || tok == "byval" {
            p.is_byval = true;
        } else if let Some(inner) = tok
            .strip_prefix("dereferenceable(")
            .and_then(|s| s.strip_suffix(')'))
        {
            p.dereferenceable = inner.parse().ok();
        } else if let Some(inner) = tok
            .strip_prefix("dereferenceable_or_null(")
            .and_then(|s| s.strip_suffix(')'))
        {
            p.dereferenceable = inner.parse().ok();
        } else if tok == "align" && k + 1 < tokens.len() {
            p.align = tokens[k + 1].parse().ok();
            k += 1;
        } else if let Some(inner) = tok.strip_prefix("align(").and_then(|s| s.strip_suffix(')')) {
            p.align = inner.parse().ok();
        } else if tok.starts_with("range(") && tok.ends_with(')') {
            p.range = Some(tok.to_string());
        }
        k += 1;
    }

    Some(p)
}

fn classify_llvm_type(ty: &str) -> ParamKind {
    let t = ty.trim();
    if t == "ptr" || t.ends_with('*') || t.starts_with("ptr ") {
        ParamKind::Pointer
    } else if let Some(bits) = t.strip_prefix('i').and_then(|s| s.parse::<u32>().ok()) {
        ParamKind::Integer(bits)
    } else if matches!(t, "half" | "bfloat" | "float" | "double" | "fp128") {
        ParamKind::Float
    } else {
        ParamKind::Aggregate(t.to_string())
    }
}

/// Assign AAPCS64 integer argument registers (`x0..x7`) for one non-`sret` parameter:
/// - Enforces even-GPR alignment for 16-byte scalars (`i128`, AAPCS64 C.3).
/// - Prevents splitting a 2-register argument across `x7` and the stack (AAPCS64 C.11).
fn assign_aapcs64_gpr_slots(next_gpr: &mut u8, kind: &ParamKind, ty: &str) -> Vec<u8> {
    let nregs = aapcs64_gpr_slots(kind, ty);
    if nregs == 0 {
        return Vec::new();
    }
    if nregs == 2 {
        if matches!(kind, ParamKind::Integer(bits) if *bits > 64) && *next_gpr % 2 == 1 {
            *next_gpr += 1;
        }
        if *next_gpr + 2 > 8 {
            *next_gpr = 8;
            return Vec::new();
        }
    }
    let mut slots = Vec::new();
    if *next_gpr as usize + nregs <= 8 {
        for _ in 0..nregs {
            slots.push(*next_gpr);
            *next_gpr += 1;
        }
    } else {
        *next_gpr = 8;
    }
    slots
}

fn aapcs64_gpr_slots(kind: &ParamKind, ty: &str) -> usize {
    match kind {
        ParamKind::Pointer => 1,
        ParamKind::Integer(bits) => {
            if *bits <= 64 {
                1
            } else {
                ((*bits as usize) + 63) / 64
            }
        }
        ParamKind::Float => 0,
        ParamKind::Aggregate(_) => {
            let t = ty.trim();
            // LLVM SIMD vectors (`<4 x i32>`, `<vscale x 4 x i32>`) pass/return in `v0..v7`
            // (0 GPR slots); packed literal structs `<{ ... }>` are handled below.
            if t.starts_with('<') && !t.starts_with("<{") && t.ends_with('>') {
                return 0;
            }
            if let Some(inner) = t
                .strip_prefix("<{")
                .and_then(|s| s.strip_suffix("}>"))
                .or_else(|| t.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
            {
                let elems = split_top_level_commas(inner);
                elems
                    .iter()
                    .map(|e| aapcs64_gpr_slots(&classify_llvm_type(e.trim()), e.trim()))
                    .sum::<usize>()
                    .min(2)
            } else if t.starts_with('[') && t.ends_with(']') {
                if let Some(x) = t.find(" x ") {
                    let count: usize = t[1..x].trim().parse().unwrap_or(1);
                    let elem = t[x + 3..t.len() - 1].trim();
                    let bytes = match elem {
                        "i8" => count,
                        "i16" => count * 2,
                        "i32" => count * 4,
                        "i64" | "ptr" => count * 8,
                        _ => 8,
                    };
                    ((bytes + 7) / 8).min(2)
                } else {
                    1
                }
            } else {
                1
            }
        }
    }
}

fn aapcs64_ret_gpr_slots(ret_ty: &str) -> usize {
    let t = ret_ty.trim();
    if t == "void" {
        return 0;
    }
    let kind = classify_llvm_type(t);
    match kind {
        ParamKind::Pointer => 1,
        ParamKind::Integer(bits) => {
            if bits <= 64 {
                1
            } else {
                2
            }
        }
        ParamKind::Float => 0,
        ParamKind::Aggregate(_) => aapcs64_gpr_slots(&kind, t),
    }
}

fn analyze_fn_body(lines: &[&str], func: &mut LlFunction, tbaa_nodes: &BTreeMap<u32, TbaaNode>) {
    let mut phi_vars: BTreeSet<String> = BTreeSet::new();
    let mut gep_offsets: BTreeMap<String, (String, u64)> = BTreeMap::new();
    let mut ptr_loads: BTreeMap<String, String> = BTreeMap::new();
    let mut vptr_vars: BTreeSet<String> = BTreeSet::new();

    for &raw_line in lines {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with(';') {
            continue;
        }

        // 1. Collect `!tbaa !N` references.
        if let Some(pos) = line.find("!tbaa !") {
            let num_str: String = line[pos + 7..]
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            if let Ok(tid) = num_str.parse::<u32>() {
                func.tbaa_tags_used.insert(tid);
                if let Some(node) = tbaa_nodes.get(&tid) {
                    if let Some((base_id, _acc_id, off)) = node.access_tag {
                        if let Some(base) = tbaa_nodes.get(&base_id) {
                            if let Some(lbl) = &base.label {
                                if !lbl.is_empty() {
                                    let entry = (lbl.clone(), off);
                                    if !func.tbaa_struct_accesses.contains(&entry) {
                                        func.tbaa_struct_accesses.push(entry);
                                    }
                                    if lbl.contains("vtable") {
                                        if let Some(lhs) = extract_lhs_var(line) {
                                            vptr_vars.insert(lhs);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Track `phi` nodes.
        if line.contains(" = phi ") {
            if let Some(lhs) = extract_lhs_var(line) {
                phi_vars.insert(lhs);
            }
        }

        // 3. Track `nuw`/`nsw` IV updates and vtable pointer chains.
        if let Some(lhs) = extract_lhs_var(line) {
            let rhs = line.split_once(" = ").map(|x| x.1).unwrap_or("");
            if rhs.starts_with("add ")
                || rhs.starts_with("sub ")
                || rhs.starts_with("getelementptr ")
            {
                let nuw = rhs.contains(" nuw ");
                let nsw = rhs.contains(" nsw ");
                if nuw || nsw {
                    for pv in &phi_vars {
                        let needle = format!("%{}", pv);
                        if rhs.contains(&needle) {
                            let op = rhs.split_whitespace().next().unwrap_or("").to_string();
                            func.nuw_nsw_ivs.push(LoopIvInfo {
                                phi_var: pv.clone(),
                                step_var: lhs.clone(),
                                nuw,
                                nsw,
                                op,
                            });
                            break;
                        }
                    }
                }
            }
            if rhs.starts_with("getelementptr ") {
                if let Some((base, off)) = parse_simple_byte_gep(rhs) {
                    gep_offsets.insert(lhs.clone(), (base, off));
                }
            }
            if let Some(rest) = rhs.strip_prefix("load ptr, ptr %") {
                let src = rest
                    .split(|c: char| c == ',' || c.is_whitespace())
                    .next()
                    .unwrap_or("")
                    .to_string();
                ptr_loads.insert(lhs.clone(), src);
            }
        }

        // 4. Call sites (direct, memory ops, and indirect).
        if let Some(call_pos) = find_call_keyword(line) {
            let call_part = &line[call_pos..];
            parse_call_site(call_part, func, &ptr_loads, &gep_offsets, &vptr_vars);
        }
    }
}

fn extract_lhs_var(line: &str) -> Option<String> {
    let rest = line.strip_prefix('%')?;
    let eq = rest.find(" = ")?;
    Some(rest[..eq].trim().to_string())
}

fn parse_simple_byte_gep(rhs: &str) -> Option<(String, u64)> {
    let after_gep = rhs.strip_prefix("getelementptr ")?;
    let parts = split_top_level_commas(after_gep);
    if parts.len() < 3 {
        return None;
    }
    let elem_is_i8 = parts[0].trim().ends_with("i8");
    let elem_is_ptr = parts[0].trim().ends_with("ptr");
    if !elem_is_i8 && !elem_is_ptr {
        return None;
    }
    let base_tok = parts[1].trim().strip_prefix("ptr %")?;
    let base = base_tok.split_whitespace().next()?.to_string();
    let off_tok = parts[2].trim();
    let off_val: u64 = off_tok
        .strip_prefix("i64 ")
        .or_else(|| off_tok.strip_prefix("i32 "))?
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?
        .parse()
        .ok()?;
    let byte_off = if elem_is_ptr { off_val * 8 } else { off_val };
    Some((base, byte_off))
}

fn find_call_keyword(line: &str) -> Option<usize> {
    if line.starts_with("call ")
        || line.starts_with("tail call ")
        || line.starts_with("musttail call ")
        || line.starts_with("invoke ")
    {
        return Some(0);
    }
    for pat in [
        " = call ",
        " = tail call ",
        " = musttail call ",
        " = invoke ",
    ] {
        if let Some(p) = line.find(pat) {
            return Some(p + 3);
        }
    }
    None
}

fn parse_call_site(
    call_part: &str,
    func: &mut LlFunction,
    ptr_loads: &BTreeMap<String, String>,
    gep_offsets: &BTreeMap<String, (String, u64)>,
    vptr_vars: &BTreeSet<String>,
) {
    let bytes = call_part.as_bytes();
    let mut depth_paren = 0i32;
    let mut depth_brace = 0i32;
    let mut in_quotes = false;
    let mut target_pos: Option<(usize, char)> = None;

    for (idx, &b) in bytes.iter().enumerate() {
        let ch = b as char;
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if in_quotes {
            continue;
        }
        match ch {
            '(' => depth_paren += 1,
            ')' => depth_paren -= 1,
            '{' => depth_brace += 1,
            '}' => depth_brace -= 1,
            '@' | '%' if depth_paren == 0 && depth_brace == 0 => {
                let rest = &call_part[idx + 1..];
                let open_ok = if let Some(q) = rest.strip_prefix('"') {
                    q.find('"').is_some_and(|e| q[e + 1..].starts_with('('))
                } else {
                    rest.find(|c: char| c == '(' || c.is_whitespace() || c == ',')
                        .is_some_and(|e| rest.as_bytes()[e] == b'(')
                };
                if open_ok {
                    target_pos = Some((idx, ch));
                    break;
                }
            }
            _ => {}
        }
    }

    let Some((tpos, kind_ch)) = target_pos else {
        return;
    };
    let before = call_part[..tpos].trim();
    let after = &call_part[tpos + 1..];
    let (callee_name, open_rel) = if let Some(q) = after.strip_prefix('"') {
        let Some(eq) = q.find('"') else { return };
        (q[..eq].to_string(), eq + 2)
    } else {
        let Some(op) = after.find('(') else { return };
        (after[..op].to_string(), op)
    };
    let Some(close_rel) = find_matching_paren(after, open_rel) else {
        return;
    };
    let args_raw = &after[open_rel + 1..close_rel];

    if kind_ch == '@' {
        if !callee_name.starts_with("llvm.dbg.") && !callee_name.starts_with("llvm.lifetime.") {
            func.direct_callees.insert(callee_name.clone());
        }
        if callee_name.starts_with("llvm.memcpy.") || callee_name == "memcpy" {
            func.mem_ops.push(MemOpSite {
                kind: "memcpy".to_string(),
                callee: callee_name,
                raw_args: args_raw.to_string(),
            });
        } else if callee_name.starts_with("llvm.memset.") || callee_name == "memset" {
            func.mem_ops.push(MemOpSite {
                kind: "memset".to_string(),
                callee: callee_name,
                raw_args: args_raw.to_string(),
            });
        } else if callee_name.starts_with("llvm.memmove.") || callee_name == "memmove" {
            func.mem_ops.push(MemOpSite {
                kind: "memmove".to_string(),
                callee: callee_name,
                raw_args: args_raw.to_string(),
            });
        } else if callee_name == "memcmp" || callee_name == "bcmp" {
            func.mem_ops.push(MemOpSite {
                kind: "memcmp".to_string(),
                callee: callee_name,
                raw_args: args_raw.to_string(),
            });
        }
    } else {
        let is_tail = before.starts_with("tail ") || before.starts_with("musttail ");
        let ret_ty = extract_call_ret_ty(before);
        let arg_items = if args_raw.trim().is_empty() {
            Vec::new()
        } else {
            split_top_level_commas(args_raw)
        };
        let mut arg_types = Vec::new();
        let mut next_gpr: u8 = 0;
        let mut max_gpr_count = 0usize;
        let mut has_sret = false;
        for item in &arg_items {
            let toks = split_top_level_whitespace(item.trim());
            if let Some(ty) = toks.first() {
                arg_types.push((*ty).to_string());
                let is_sret = toks.iter().any(|t| t.starts_with("sret"));
                if is_sret {
                    has_sret = true;
                } else {
                    let kind = classify_llvm_type(ty);
                    let slots = assign_aapcs64_gpr_slots(&mut next_gpr, &kind, ty);
                    if let Some(&last) = slots.last() {
                        max_gpr_count = max_gpr_count.max(last as usize + 1);
                    }
                }
            }
        }
        let ret_count = if has_sret {
            0
        } else {
            aapcs64_ret_gpr_slots(&ret_ty)
        };

        let mut vtable_byte_offset = None;
        if let Some(slot_ptr) = ptr_loads.get(&callee_name) {
            if let Some((base, off)) = gep_offsets.get(slot_ptr) {
                if vptr_vars.contains(base) || ptr_loads.contains_key(base) {
                    vtable_byte_offset = Some(*off);
                }
            } else if vptr_vars.contains(slot_ptr) {
                vtable_byte_offset = Some(0);
            }
        }
        let vtable_slot = vtable_byte_offset.map(|off| (off / 8) as usize);

        func.indirect_calls.push(IndirectCallSite {
            ret_ty,
            arg_types,
            arg_count: max_gpr_count,
            ret_count,
            uses_sret: has_sret,
            is_tail,
            vtable_byte_offset,
            vtable_slot,
        });
    }
}

fn extract_call_ret_ty(before: &str) -> String {
    let toks = split_top_level_whitespace(before);
    let skip = [
        "tail",
        "musttail",
        "notail",
        "call",
        "invoke",
        "fastcc",
        "ccc",
        "coldcc",
        "noundef",
        "zeroext",
        "signext",
        "noalias",
        "nonnull",
        "readonly",
        "writeonly",
    ];
    let mut rest = Vec::new();
    for t in toks {
        if rest.is_empty()
            && (skip.contains(&t)
                || t.starts_with("range(")
                || t.starts_with("dereferenceable"))
        {
            continue;
        }
        rest.push(t);
    }
    if rest.is_empty() {
        "void".to_string()
    } else {
        rest.join(" ")
    }
}

// ============================================================================
// 2. Pure-Rust `rustc --emit=mir` Textual MIR Parser
// ============================================================================

/// High-level Rust borrow or container classification for MIR parameter/return types.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustBorrowRole {
    SharedSlice,
    MutSlice,
    SharedRef,
    MutRef,
    RawConstPtr,
    RawMutPtr,
    OptionTy,
    ResultTy,
    VecTy,
    OwnedValue,
}

impl RustBorrowRole {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::SharedSlice => "&[T] (RO slice)",
            Self::MutSlice => "&mut [T] (RW/noalias slice)",
            Self::SharedRef => "&T (RO ref)",
            Self::MutRef => "&mut T (RW/noalias ref)",
            Self::RawConstPtr => "*const T",
            Self::RawMutPtr => "*mut T",
            Self::OptionTy => "Option<T>",
            Self::ResultTy => "Result<T, E>",
            Self::VecTy => "Vec<T>",
            Self::OwnedValue => "owned",
        }
    }
}

/// Parsed parameter from a `rustc` MIR function signature.
#[derive(Debug, Clone)]
pub struct MirParam {
    pub local_idx: usize,
    pub debug_name: Option<String>,
    pub rust_ty: String,
    pub role: RustBorrowRole,
}

/// Parsed `rustc` MIR function summary.
#[derive(Debug, Clone)]
pub struct MirFunction {
    pub raw_path: String,
    pub norm_key: String,
    pub leaf_name: String,
    pub params: Vec<MirParam>,
    pub ret_ty: String,
    pub ret_role: RustBorrowRole,
    pub local_types: BTreeMap<usize, String>,
    pub debug_names: BTreeMap<usize, String>,
    pub inlined_scopes: Vec<String>,
    pub generic_calls: BTreeSet<String>,
}

/// Parsed contents of a textual `.mir` file.
#[derive(Debug, Default)]
pub struct MirModule {
    pub functions: Vec<MirFunction>,
}

/// Parse a `rustc --emit=mir` textual MIR file into a [`MirModule`].
pub fn parse_mir(text: &str) -> MirModule {
    let mut module = MirModule::default();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;

    while i < lines.len() {
        let line = lines[i];
        if line.starts_with("fn ") && line.trim_end().ends_with('{') {
            if let Some(mut f) = parse_mir_fn_header(line) {
                i += 1;
                while i < lines.len() && lines[i] != "}" {
                    let t = lines[i].trim();
                    if let Some(rest) = t.strip_prefix("debug ") {
                        if let Some((nm, rhs)) = rest.split_once(" => ") {
                            let rhs = rhs.trim().trim_end_matches(';');
                            if let Some(idx_s) = rhs.strip_prefix('_') {
                                if let Ok(idx) = idx_s.parse::<usize>() {
                                    f.debug_names.insert(idx, nm.trim().to_string());
                                }
                            }
                        }
                    } else if t.starts_with("let ") {
                        let rest = t
                            .strip_prefix("let mut ")
                            .or_else(|| t.strip_prefix("let "))
                            .unwrap_or("");
                        if let Some((lhs, ty)) = rest.split_once(':') {
                            if let Some(idx_s) = lhs.trim().strip_prefix('_') {
                                if let Ok(idx) = idx_s.parse::<usize>() {
                                    let ty_clean = ty.trim().trim_end_matches(';').to_string();
                                    f.local_types.insert(idx, ty_clean);
                                }
                            }
                        }
                    } else if let Some(in_pos) = t.find("(inlined ") {
                        if let Some(close) = t[in_pos..].rfind(')') {
                            let callee = t[in_pos + 9..in_pos + close].trim().to_string();
                            f.inlined_scopes.push(callee);
                        }
                    } else if t.contains("::<") && t.contains('(') {
                        if let Some(call_target) = extract_generic_call(t) {
                            f.generic_calls.insert(call_target);
                        }
                    }
                    i += 1;
                }
                for p in &mut f.params {
                    if let Some(nm) = f.debug_names.get(&p.local_idx) {
                        p.debug_name = Some(nm.clone());
                    }
                }
                module.functions.push(f);
            }
        }
        i += 1;
    }

    module
}

fn parse_mir_fn_header(line: &str) -> Option<MirFunction> {
    let rest = line.strip_prefix("fn ")?.trim_end();
    let rest = rest.strip_suffix('{')?.trim_end();

    let (before_ret, ret_ty) = match find_top_level_arrow(rest) {
        Some(pos) => (rest[..pos].trim(), rest[pos + 2..].trim().to_string()),
        None => (rest, "()".to_string()),
    };

    let close_p = before_ret.rfind(')')?;
    let open_p = find_matching_open_paren(before_ret, close_p)?;
    let raw_path = before_ret[..open_p].trim().to_string();
    let params_raw = &before_ret[open_p + 1..close_p];

    let mut params = Vec::new();
    if !params_raw.trim().is_empty() {
        for item in split_mir_params(params_raw) {
            let item = item.trim();
            if let Some((lhs, ty)) = item.split_once(':') {
                if let Some(idx_s) = lhs.trim().strip_prefix('_') {
                    if let Ok(local_idx) = idx_s.parse::<usize>() {
                        let rust_ty = ty.trim().to_string();
                        let role = classify_rust_type(&rust_ty);
                        params.push(MirParam {
                            local_idx,
                            debug_name: None,
                            rust_ty,
                            role,
                        });
                    }
                }
            }
        }
    }

    let ret_role = classify_rust_type(&ret_ty);
    let (norm_key, leaf_name) = normalize_mir_path(&raw_path);

    Some(MirFunction {
        raw_path,
        norm_key,
        leaf_name,
        params,
        ret_ty,
        ret_role,
        local_types: BTreeMap::new(),
        debug_names: BTreeMap::new(),
        inlined_scopes: Vec::new(),
        generic_calls: BTreeSet::new(),
    })
}

/// Classify a Rust MIR type string into its [`RustBorrowRole`].
pub fn classify_rust_type(ty: &str) -> RustBorrowRole {
    let t = ty.trim();
    if t.starts_with("&mut [") || (t.starts_with("&'") && t.contains(" mut [")) {
        RustBorrowRole::MutSlice
    } else if t.starts_with("&[")
        || (t.starts_with("&'") && t.contains(" [") && !t.contains(" mut "))
    {
        RustBorrowRole::SharedSlice
    } else if t.starts_with("&mut ") || (t.starts_with("&'") && t.contains(" mut ")) {
        RustBorrowRole::MutRef
    } else if t.starts_with('&') {
        RustBorrowRole::SharedRef
    } else if t.starts_with("*mut ") {
        RustBorrowRole::RawMutPtr
    } else if t.starts_with("*const ") {
        RustBorrowRole::RawConstPtr
    } else if t.starts_with("Option<") || t.contains("::Option<") {
        RustBorrowRole::OptionTy
    } else if t.starts_with("Result<") || t.contains("::Result<") {
        RustBorrowRole::ResultTy
    } else if t.starts_with("Vec<") || t.contains("::Vec<") {
        RustBorrowRole::VecTy
    } else {
        RustBorrowRole::OwnedValue
    }
}

fn normalize_mir_path(raw: &str) -> (String, String) {
    let mut cleaned = String::new();
    let mut chars = raw.chars().peekable();
    let mut in_impl = false;
    let mut angle_depth = 0usize;
    while let Some(c) = chars.next() {
        if !in_impl && c == '<' {
            let rem: String = chars.clone().take(7).collect();
            if rem.starts_with("impl at") {
                in_impl = true;
                angle_depth = 1;
                cleaned.push_str("<impl>");
                continue;
            }
        }
        if in_impl {
            if c == '<' {
                angle_depth += 1;
            } else if c == '>' {
                angle_depth -= 1;
                if angle_depth == 0 {
                    in_impl = false;
                }
            }
            continue;
        }
        cleaned.push(c);
    }
    let leaf = cleaned
        .rsplit("::")
        .next()
        .unwrap_or(&cleaned)
        .to_string();
    (cleaned, leaf)
}

fn find_top_level_arrow(s: &str) -> Option<usize> {
    let mut paren = 0i32;
    let mut angle = 0i32;
    let mut bracket = 0i32;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'<' => angle += 1,
            b'>' => {
                if angle > 0 {
                    angle -= 1;
                }
            }
            b'[' => bracket += 1,
            b']' => bracket -= 1,
            b'-' if bytes[i + 1] == b'>' && paren == 0 && angle == 0 && bracket == 0 => {
                return Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_matching_open_paren(s: &str, close_idx: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s[..=close_idx].char_indices().rev() {
        match ch {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_mir_params(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut paren = 0i32;
    let mut angle = 0i32;
    let mut bracket = 0i32;
    let mut start = 0;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => paren += 1,
            ')' => paren -= 1,
            '<' => angle += 1,
            '>' => angle -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            ',' if paren == 0 && angle == 0 && bracket == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

fn extract_generic_call(line: &str) -> Option<String> {
    let rhs = line.split_once(" = ").map(|x| x.1).unwrap_or(line).trim();
    let turbo = rhs.find("::<")?;
    let mut depth = 0i32;
    let mut end_gt = None;
    for (i, ch) in rhs[turbo + 2..].char_indices() {
        match ch {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    end_gt = Some(turbo + 2 + i + 1);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end_gt?;
    let path_head = rhs[..turbo].trim();
    if path_head.is_empty() || path_head.contains(char::is_whitespace) {
        return None;
    }
    Some(rhs[..end].trim().to_string())
}

// ============================================================================
// 3. Pure-Rust Clang `-fdump-record-layouts` & `-fdump-vtable-layouts` Parser
// ============================================================================

/// Single field or base-class entry in a Clang AST record layout dump.
#[derive(Debug, Clone)]
pub struct RecordField {
    pub byte_offset: u64,
    pub bit_range: Option<(u32, u32)>,
    pub depth: usize,
    pub ty: String,
    pub name: String,
    pub is_empty: bool,
    pub is_vtable_ptr: bool,
}

/// Parsed Clang struct/class/union memory layout.
#[derive(Debug, Clone)]
pub struct RecordLayout {
    pub kind: String,
    pub name: String,
    pub sizeof: u64,
    pub align: u64,
    pub fields: Vec<RecordField>,
}

/// Single slot in a Clang Itanium C++ vtable layout dump.
#[derive(Debug, Clone)]
pub struct VtableEntry {
    pub raw_index: usize,
    pub vptr_slot: Option<usize>,
    pub byte_offset_from_vptr: Option<u64>,
    pub description: String,
    pub is_pure: bool,
    pub mangled_symbol: Option<String>,
}

/// Parsed Clang Itanium C++ vtable layout for one class.
#[derive(Debug, Clone)]
pub struct VtableLayout {
    pub class_name: String,
    pub vtable_address_index: Option<usize>,
    pub entries: Vec<VtableEntry>,
    pub matched_ztv_symbol: Option<String>,
}

/// Collection of parsed Clang record layouts and vtable layouts.
#[derive(Debug, Default, Clone)]
pub struct ClangLayouts {
    pub records: BTreeMap<String, RecordLayout>,
    pub vtables: BTreeMap<String, VtableLayout>,
}

/// Parse Clang `-Xclang -fdump-record-layouts` and/or `-Xclang -fdump-vtable-layouts` text.
pub fn parse_clang_layouts(text: &str) -> ClangLayouts {
    let mut out = ClangLayouts::default();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;

    while i < lines.len() {
        let line = lines[i].trim();
        if line == "*** Dumping AST Record Layout" {
            let (rec, next_i) = parse_one_record(&lines, i + 1);
            if let Some(r) = rec {
                out.records
                    .entry(r.name.clone())
                    .and_modify(|cur| {
                        if r.fields.len() > cur.fields.len() {
                            *cur = r.clone();
                        }
                    })
                    .or_insert(r);
            }
            i = next_i;
            continue;
        } else if line.starts_with("Vtable for '") {
            let (vt, next_i) = parse_one_vtable(&lines, i);
            if let Some(v) = vt {
                out.vtables.insert(v.class_name.clone(), v);
            }
            i = next_i;
            continue;
        }
        i += 1;
    }

    out
}

fn parse_one_record(lines: &[&str], start: usize) -> (Option<RecordLayout>, usize) {
    if start >= lines.len() {
        return (None, start);
    }
    let header_line = lines[start];
    let Some((_, rhs)) = header_line.split_once('|') else {
        return (None, start + 1);
    };
    let header_rhs = rhs.trim();
    let (kind, name) = if let Some(n) = header_rhs.strip_prefix("struct ") {
        ("struct".to_string(), n.trim().to_string())
    } else if let Some(n) = header_rhs.strip_prefix("class ") {
        ("class".to_string(), n.trim().to_string())
    } else if let Some(n) = header_rhs.strip_prefix("union ") {
        ("union".to_string(), n.trim().to_string())
    } else {
        return (None, start + 1);
    };
    let name = name.trim_end_matches(" (empty)").trim().to_string();

    let mut fields = Vec::new();
    let mut sizeof = 0u64;
    let mut align = 1u64;
    let mut i = start + 1;

    while i < lines.len() {
        let l = lines[i];
        if l.trim().is_empty() {
            i += 1;
            break;
        }
        let Some((lhs, rhs)) = l.split_once('|') else {
            break;
        };
        let lhs_t = lhs.trim();
        let rhs_trimmed = rhs.trim();
        if rhs_trimmed.starts_with('[') || rhs_trimmed.starts_with("nvsize=") {
            if let Some(sz) = extract_kv_u64(rhs_trimmed, "sizeof=") {
                sizeof = sz;
            }
            if let Some(al) = extract_kv_u64(rhs_trimmed, "align=") {
                align = al;
            }
            i += 1;
            continue;
        }
        if lhs_t.is_empty() {
            i += 1;
            continue;
        }

        let (byte_offset, bit_range) = if let Some((off_s, bits_s)) = lhs_t.split_once(':') {
            let off = off_s.parse::<u64>().unwrap_or(0);
            let br = bits_s
                .split_once('-')
                .and_then(|(a, b)| Some((a.parse::<u32>().ok()?, b.parse::<u32>().ok()?)));
            (off, br)
        } else {
            (lhs_t.parse::<u64>().unwrap_or(0), None)
        };

        let after_bar = rhs.strip_prefix(' ').unwrap_or(rhs);
        let leading_spaces = after_bar.len() - after_bar.trim_start().len();
        let depth = leading_spaces / 2;

        let is_empty = rhs_trimmed.ends_with("(empty)");
        let clean = rhs_trimmed.trim_end_matches("(empty)").trim();
        let is_vtable_ptr = clean.contains("(vtable pointer)");

        let (ty, field_name) = if is_vtable_ptr {
            ("void**".to_string(), "__vptr".to_string())
        } else if clean.contains("(base)") || clean.contains("(primary base)") {
            (clean.to_string(), "<base>".to_string())
        } else {
            split_c_type_and_field(clean)
        };

        fields.push(RecordField {
            byte_offset,
            bit_range,
            depth,
            ty,
            name: field_name,
            is_empty,
            is_vtable_ptr,
        });
        i += 1;
    }

    (
        Some(RecordLayout {
            kind,
            name,
            sizeof,
            align,
            fields,
        }),
        i,
    )
}

fn parse_one_vtable(lines: &[&str], start: usize) -> (Option<VtableLayout>, usize) {
    let header = lines[start].trim();
    let Some(rest) = header.strip_prefix("Vtable for '") else {
        return (None, start + 1);
    };
    let Some(end_q) = rest.find('\'') else {
        return (None, start + 1);
    };
    let class_name = rest[..end_q].to_string();

    let mut entries = Vec::new();
    let mut vtable_address_index: Option<usize> = None;
    let mut i = start + 1;

    while i < lines.len() {
        let l = lines[i];
        let trimmed = l.trim();
        if trimmed.is_empty() {
            i += 1;
            break;
        }
        if trimmed.starts_with("-- (") && trimmed.ends_with("vtable address --") {
            if vtable_address_index.is_none() {
                vtable_address_index = Some(entries.len());
            }
            i += 1;
            continue;
        }
        if let Some((lhs, rhs)) = l.split_once('|') {
            if let Ok(raw_index) = lhs.trim().parse::<usize>() {
                let desc = rhs.trim().to_string();
                let is_pure = desc.contains("[pure]");
                entries.push(VtableEntry {
                    raw_index,
                    vptr_slot: None,
                    byte_offset_from_vptr: None,
                    description: desc,
                    is_pure,
                    mangled_symbol: None,
                });
            }
        }
        i += 1;
    }

    if let Some(addr_idx) = vtable_address_index {
        for e in &mut entries {
            if e.raw_index >= addr_idx {
                let slot = e.raw_index - addr_idx;
                e.vptr_slot = Some(slot);
                e.byte_offset_from_vptr = Some((slot as u64) * 8);
            }
        }
    }

    (
        Some(VtableLayout {
            class_name,
            vtable_address_index,
            entries,
            matched_ztv_symbol: None,
        }),
        i,
    )
}

/// Join Clang vtable layouts with LLVM `.ll` `@_ZTV...` globals so every vtable slot
/// receives its exact Itanium mangled symbol name.
pub fn join_vtables_with_ll(
    layouts: &mut ClangLayouts,
    ll_vtables: &BTreeMap<String, LlVtableGlobal>,
) {
    for (cls, vt) in &mut layouts.vtables {
        let leaf = cls.rsplit("::").next().unwrap_or(cls);
        let needle = format!("{}{}", leaf.len(), leaf);
        for (sym, ll_vt) in ll_vtables {
            if sym.contains(&needle) && ll_vt.entries.len() == vt.entries.len() {
                vt.matched_ztv_symbol = Some(sym.clone());
                for (entry, ll_slot) in vt.entries.iter_mut().zip(ll_vt.entries.iter()) {
                    entry.mangled_symbol = ll_slot.clone();
                }
                break;
            }
        }
    }
}

fn extract_kv_u64(s: &str, key: &str) -> Option<u64> {
    let pos = s.find(key)? + key.len();
    let digits: String = s[pos..].chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn split_c_type_and_field(clean: &str) -> (String, String) {
    if (clean.ends_with(')') && clean.contains("(anonymous at")) || clean.contains("(unnamed at") {
        if let Some(last_sp) = clean.rfind(' ') {
            let tail = &clean[last_sp + 1..];
            if !tail.contains(':') && !tail.ends_with(')') {
                return (clean[..last_sp].trim().to_string(), tail.to_string());
            }
        }
        return (clean.to_string(), "<anon>".to_string());
    }
    if let Some(last_sp) = clean.rfind(' ') {
        let name = clean[last_sp + 1..].trim();
        let ty = clean[..last_sp].trim();
        if !name.is_empty() && !ty.is_empty() {
            return (ty.to_string(), name.to_string());
        }
    }
    (clean.to_string(), "<unnamed>".to_string())
}

// ============================================================================
// 4. Pure-Rust LLVM Optimization Remarks Parser (Clang YAML + `rustc`)
// ============================================================================

/// Per-function summary of passed LLVM optimization remarks.
#[derive(Debug, Clone, Default)]
pub struct FnOptRemarks {
    pub unroll_factors: Vec<u32>,
    pub vectorize_widths: Vec<u32>,
    pub inlined_callees: Vec<String>,
    pub licm_hoists: usize,
    pub licm_sinks: usize,
    pub other_passed: BTreeMap<String, usize>,
}

/// Aggregate optimization remarks parsed from Clang `.opt.yaml` or `rustc -C remark=all`.
#[derive(Debug, Default, Clone)]
pub struct OptRemarksSummary {
    pub by_function: BTreeMap<String, FnOptRemarks>,
    pub total_remarks: usize,
    pub passed_remarks: usize,
    pub missed_remarks: usize,
    pub total_inlines: usize,
    pub total_unrolls: usize,
    pub total_vectorizes: usize,
    pub total_licm_hoists: usize,
    pub unattributed_unrolls: Vec<u32>,
    pub unattributed_licm_hoists: usize,
}

impl OptRemarksSummary {
    pub fn merge(&mut self, other: OptRemarksSummary) {
        self.total_remarks += other.total_remarks;
        self.passed_remarks += other.passed_remarks;
        self.missed_remarks += other.missed_remarks;
        self.total_inlines += other.total_inlines;
        self.total_unrolls += other.total_unrolls;
        self.total_vectorizes += other.total_vectorizes;
        self.total_licm_hoists += other.total_licm_hoists;
        self.unattributed_unrolls.extend(other.unattributed_unrolls);
        self.unattributed_licm_hoists += other.unattributed_licm_hoists;
        for (fn_name, rem) in other.by_function {
            let entry = self.by_function.entry(fn_name).or_default();
            entry.unroll_factors.extend(rem.unroll_factors);
            entry.vectorize_widths.extend(rem.vectorize_widths);
            for c in rem.inlined_callees {
                if !entry.inlined_callees.contains(&c) {
                    entry.inlined_callees.push(c);
                }
            }
            entry.licm_hoists += rem.licm_hoists;
            entry.licm_sinks += rem.licm_sinks;
            for (k, v) in rem.other_passed {
                *entry.other_passed.entry(k).or_insert(0) += v;
            }
        }
    }
}

/// Parse Clang/LLVM `.opt.yaml` streaming line-by-line with zero external YAML crate dependencies.
pub fn parse_opt_yaml(text: &str) -> OptRemarksSummary {
    let mut summary = OptRemarksSummary::default();
    let mut kind = "";
    let mut pass = String::new();
    let mut name = String::new();
    let mut function = String::new();
    let mut callee = Option::<String>::None;
    let mut unroll_count = Option::<u32>::None;
    let mut vec_factor = Option::<u32>::None;
    let mut is_hoist = false;
    let mut is_sink = false;
    let mut in_doc = false;

    let flush = |summary: &mut OptRemarksSummary,
                 kind: &str,
                 pass: &str,
                 name: &str,
                 function: &str,
                 callee: &Option<String>,
                 unroll_count: Option<u32>,
                 vec_factor: Option<u32>,
                 is_hoist: bool,
                 is_sink: bool| {
        if pass.is_empty() {
            return;
        }
        summary.total_remarks += 1;
        match kind {
            "Passed" => summary.passed_remarks += 1,
            "Missed" => summary.missed_remarks += 1,
            _ => {}
        }
        if kind != "Passed" {
            return;
        }
        let fn_key = if function.is_empty() {
            "<unknown>".to_string()
        } else {
            function.to_string()
        };
        let entry = summary.by_function.entry(fn_key).or_default();
        match pass {
            "inline" => {
                summary.total_inlines += 1;
                if let Some(c) = callee {
                    if !entry.inlined_callees.contains(c) {
                        entry.inlined_callees.push(c.clone());
                    }
                }
            }
            "loop-unroll" => {
                summary.total_unrolls += 1;
                if let Some(k) = unroll_count {
                    entry.unroll_factors.push(k);
                }
            }
            "loop-vectorize" => {
                summary.total_vectorizes += 1;
                if let Some(w) = vec_factor {
                    entry.vectorize_widths.push(w);
                }
            }
            "licm" => {
                if name.contains("Hoist") || is_hoist {
                    entry.licm_hoists += 1;
                    summary.total_licm_hoists += 1;
                } else if name.contains("Sink") || is_sink {
                    entry.licm_sinks += 1;
                } else {
                    *entry
                        .other_passed
                        .entry(format!("{}:{}", pass, name))
                        .or_insert(0) += 1;
                }
            }
            _ => {
                *entry.other_passed.entry(pass.to_string()).or_insert(0) += 1;
            }
        }
    };

    for raw in text.lines() {
        let line = raw.trim();
        if let Some(k) = line.strip_prefix("--- !") {
            if in_doc {
                flush(
                    &mut summary,
                    kind,
                    &pass,
                    &name,
                    &function,
                    &callee,
                    unroll_count,
                    vec_factor,
                    is_hoist,
                    is_sink,
                );
            }
            in_doc = true;
            kind = k.trim();
            pass.clear();
            name.clear();
            function.clear();
            callee = None;
            unroll_count = None;
            vec_factor = None;
            is_hoist = false;
            is_sink = false;
        } else if line == "..." {
            if in_doc {
                flush(
                    &mut summary,
                    kind,
                    &pass,
                    &name,
                    &function,
                    &callee,
                    unroll_count,
                    vec_factor,
                    is_hoist,
                    is_sink,
                );
                in_doc = false;
            }
        } else if let Some(v) = line.strip_prefix("Pass:") {
            pass = unquote_yaml(v);
        } else if let Some(v) = line.strip_prefix("Name:") {
            name = unquote_yaml(v);
        } else if let Some(v) = line.strip_prefix("Function:") {
            function = unquote_yaml(v);
        } else if let Some(v) = line.strip_prefix("- Callee:") {
            callee = Some(unquote_yaml(v));
        } else if let Some(v) = line.strip_prefix("- UnrollCount:") {
            unroll_count = unquote_yaml(v).parse().ok();
        } else if let Some(v) = line.strip_prefix("- VectorizationFactor:") {
            vec_factor = unquote_yaml(v).parse().ok();
        } else if let Some(v) = line.strip_prefix("- String:") {
            let s = unquote_yaml(v);
            if s.contains("hoist") {
                is_hoist = true;
            } else if s.contains("sink") {
                is_sink = true;
            }
        }
    }
    if in_doc {
        flush(
            &mut summary,
            kind,
            &pass,
            &name,
            &function,
            &callee,
            unroll_count,
            vec_factor,
            is_hoist,
            is_sink,
        );
    }

    summary
}

/// Parse `rustc -C remark=all` stderr remark output.
pub fn parse_rustc_remarks(text: &str) -> OptRemarksSummary {
    let mut summary = OptRemarksSummary::default();

    for raw in text.lines() {
        let line = raw.trim();
        let Some(rest) = line.strip_prefix("note: ") else {
            continue;
        };
        summary.total_remarks += 1;

        let after_loc = if let Some(r) = rest.strip_prefix("<unknown file>:0:0 ") {
            r
        } else if let Some(sp) = rest.find(' ') {
            rest[sp + 1..].trim_start()
        } else {
            continue;
        };

        let Some((pass, tail)) = after_loc.split_once(' ') else {
            continue;
        };
        let is_passed = tail.starts_with("(success):");
        let is_missed = tail.starts_with("(missed):");
        if is_passed {
            summary.passed_remarks += 1;
        } else if is_missed {
            summary.missed_remarks += 1;
        }
        if !is_passed {
            continue;
        }
        let msg = tail.strip_prefix("(success):").unwrap_or("").trim();

        match pass {
            "inline" => {
                if let Some((callee, caller)) = parse_rustc_inline_msg(msg) {
                    summary.total_inlines += 1;
                    let entry = summary.by_function.entry(caller).or_default();
                    if !entry.inlined_callees.contains(&callee) {
                        entry.inlined_callees.push(callee);
                    }
                }
            }
            "loop-unroll" => {
                summary.total_unrolls += 1;
                if let Some(k) = parse_unroll_factor_text(msg) {
                    summary.unattributed_unrolls.push(k);
                }
            }
            "loop-vectorize" => {
                summary.total_vectorizes += 1;
            }
            "licm" => {
                if msg.starts_with("hoisting") || msg.starts_with("Moving accesses") {
                    summary.total_licm_hoists += 1;
                    summary.unattributed_licm_hoists += 1;
                }
            }
            _ => {}
        }
    }

    summary
}

fn unquote_yaml(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('\'') && t.ends_with('\'')) || (t.starts_with('"') && t.ends_with('"')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn parse_rustc_inline_msg(msg: &str) -> Option<(String, String)> {
    let mid = " inlined into ";
    let pos = msg.find(mid)?;
    let callee = msg[..pos].trim().trim_matches('\'').to_string();
    let after = &msg[pos + mid.len()..];
    let caller = after
        .split_whitespace()
        .next()?
        .trim_matches('\'')
        .to_string();
    Some((callee, caller))
}

fn parse_unroll_factor_text(msg: &str) -> Option<u32> {
    for marker in ["with ", "factor of "] {
        if let Some(pos) = msg.find(marker) {
            let digits: String = msg[pos + marker.len()..]
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            if let Ok(k) = digits.parse::<u32>() {
                return Some(k);
            }
        }
    }
    None
}

// ============================================================================
// 5. Rust v0 Symbol Normalization & `OracleIndex`
// ============================================================================

/// Normalize Rust v0 crate disambiguator hashes `Cs<base62>_` -> `Cs_` for cross-build matching.
pub fn normalize_rust_v0_hash(sym: &str) -> String {
    let bytes = sym.as_bytes();
    let mut out = String::with_capacity(sym.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 2 < bytes.len() && bytes[i] == b'C' && bytes[i + 1] == b's' {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_alphanumeric() {
                j += 1;
            }
            if j > i + 2 && j < bytes.len() && bytes[j] == b'_' {
                out.push_str("Cs_");
                i = j + 1;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

/// Extract candidate Rust function leaf names and generic type argument identifiers from a
/// Rust v0 mangled symbol (including `_RI` generic instantiations).
pub fn extract_rust_v0_fn_candidates(sym: &str) -> (Vec<String>, Vec<String>) {
    if !sym.starts_with("_R") {
        return (Vec::new(), Vec::new());
    }
    let is_generic = sym.starts_with("_RI");
    let b = sym.as_bytes();
    let mut idents: Vec<(usize, String)> = Vec::new();
    let mut i = 2;
    while i < b.len() {
        if i + 2 < b.len() && b[i] == b'C' && b[i + 1] == b's' {
            if let Some(u) = sym[i + 2..].find('_') {
                i = i + 2 + u + 1;
                if i < b.len() && b[i].is_ascii_digit() {
                    let sd = i;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                    if let Ok(len) = sym[sd..i].parse::<usize>() {
                        if i + len <= b.len() {
                            i += len;
                        }
                    }
                }
                continue;
            }
        }
        if b[i] == b'B' && i + 1 < b.len() {
            if let Some(u) = sym[i + 1..].find('_') {
                if u <= 4
                    && sym[i + 1..i + 1 + u]
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric())
                {
                    i = i + 1 + u + 1;
                    continue;
                }
            }
        }
        if b[i] == b's' && i + 1 < b.len() {
            if let Some(u) = sym[i + 1..].find('_') {
                if u <= 4
                    && sym[i + 1..i + 1 + u]
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric())
                {
                    i = i + 1 + u + 1;
                    continue;
                }
            }
        }
        if b[i].is_ascii_digit() {
            let start_d = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            if let Ok(len) = sym[start_d..i].parse::<usize>() {
                if len > 0 && i + len <= b.len() {
                    let cand = &sym[i..i + len];
                    if cand
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    {
                        idents.push((start_d, cand.to_string()));
                        i += len;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    if idents.is_empty() {
        return (Vec::new(), Vec::new());
    }
    if is_generic {
        let mut fn_idx = None;
        for (idx, (_, id)) in idents.iter().enumerate() {
            if id
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase() || c == '_')
            {
                fn_idx = Some(idx);
            }
        }
        if let Some(fi) = fn_idx {
            let fn_name = idents[fi].1.clone();
            let gargs: Vec<String> = idents[fi + 1..].iter().map(|(_, s)| s.clone()).collect();
            let mut cands = vec![fn_name];
            if let Some((_, last)) = idents.last() {
                if !cands.contains(last) {
                    cands.push(last.clone());
                }
            }
            return (cands, gargs);
        }
    }
    let last = idents.last().unwrap().1.clone();
    (vec![last], Vec::new())
}

/// Unified compiler-oracle index loaded from one or more `.ll`, `.mir`, `.opt.yaml`,
/// Clang layout, or `rustc` remark files/directories.
#[derive(Debug, Default, Clone)]
pub struct OracleIndex {
    pub functions: BTreeMap<String, LlFunction>,
    pub aliases: BTreeMap<String, String>,
    pub norm_v0_map: BTreeMap<String, String>,
    pub vtables_ll: BTreeMap<String, LlVtableGlobal>,
    pub layouts: ClangLayouts,
    pub mir_functions: Vec<MirFunction>,
    pub mir_by_leaf: BTreeMap<String, Vec<usize>>,
    pub remarks: OptRemarksSummary,
    pub parse_warnings: Vec<String>,
}

impl OracleIndex {
    /// True if no compiler-oracle metadata has been loaded.
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
            && self.aliases.is_empty()
            && self.layouts.records.is_empty()
            && self.layouts.vtables.is_empty()
            && self.mir_functions.is_empty()
            && self.remarks.total_remarks == 0
    }

    /// Merge a parsed LLVM `.ll` module into this index (definitions take precedence over decls).
    pub fn merge_ll(&mut self, module: LlModule) {
        for f in module.functions {
            let name = f.name.clone();
            let should_insert = match self.functions.get(&name) {
                None => true,
                Some(cur) => !cur.is_definition && f.is_definition,
            };
            if should_insert {
                self.register_v0_norm(&name, f.is_definition);
                self.functions.insert(name, f);
            }
        }
        for (alias_sym, target_sym) in module.aliases {
            self.register_v0_norm(&alias_sym, true);
            self.aliases.insert(alias_sym, target_sym);
        }
        for (sym, vt) in module.vtables {
            self.vtables_ll.insert(sym, vt);
        }
        self.parse_warnings.extend(module.parse_warnings);
        if !self.layouts.vtables.is_empty() && !self.vtables_ll.is_empty() {
            join_vtables_with_ll(&mut self.layouts, &self.vtables_ll);
        }
    }

    /// Merge a parsed `rustc` `.mir` module into this index.
    pub fn merge_mir(&mut self, module: MirModule) {
        for f in module.functions {
            let idx = self.mir_functions.len();
            self.mir_by_leaf
                .entry(f.leaf_name.clone())
                .or_default()
                .push(idx);
            self.mir_functions.push(f);
        }
    }

    /// Merge parsed Clang record/vtable layouts into this index and join vtables against `.ll`.
    pub fn merge_clang_layouts(&mut self, layouts: ClangLayouts) {
        for (name, rec) in layouts.records {
            self.layouts
                .records
                .entry(name)
                .and_modify(|cur| {
                    if rec.fields.len() > cur.fields.len() {
                        *cur = rec.clone();
                    }
                })
                .or_insert(rec);
        }
        for (cls, vt) in layouts.vtables {
            self.layouts.vtables.insert(cls, vt);
        }
        if !self.layouts.vtables.is_empty() && !self.vtables_ll.is_empty() {
            join_vtables_with_ll(&mut self.layouts, &self.vtables_ll);
        }
    }

    /// Merge parsed optimization remarks into this index.
    pub fn merge_remarks(&mut self, remarks: OptRemarksSummary) {
        self.remarks.merge(remarks);
    }

    fn register_v0_norm(&mut self, sym: &str, is_preferred: bool) {
        if !sym.starts_with("_R") {
            return;
        }
        let norm = normalize_rust_v0_hash(sym);
        if norm == sym {
            return;
        }
        self.norm_v0_map
            .entry(norm)
            .and_modify(|cur| {
                if is_preferred
                    && self
                        .functions
                        .get(cur.as_str())
                        .is_some_and(|f| !f.is_definition)
                {
                    *cur = sym.to_string();
                }
            })
            .or_insert_with(|| sym.to_string());
    }

    /// Load one or more oracle files or directories into a single [`OracleIndex`].
    pub fn load_paths(paths: &[PathBuf]) -> Result<Self> {
        let mut idx = Self::default();
        for p in paths {
            idx.load_path(p)?;
        }
        if !idx.layouts.vtables.is_empty() && !idx.vtables_ll.is_empty() {
            join_vtables_with_ll(&mut idx.layouts, &idx.vtables_ll);
        }
        Ok(idx)
    }

    /// Load a single oracle artifact file or walk a directory containing oracle artifacts.
    pub fn load_path(&mut self, path: &Path) -> Result<()> {
        if path.is_dir() {
            let mut entries: Vec<PathBuf> = fs::read_dir(path)
                .with_context(|| format!("failed to read oracle directory `{}`", path.display()))?
                .filter_map(|e| e.ok().map(|ent| ent.path()))
                .collect();
            entries.sort();
            for ent in entries {
                if ent.is_dir() {
                    self.load_path(&ent)?;
                } else if ent.is_file() {
                    // Ignore binary artifacts (`.o`, `.elf`, `.a`, etc.) inside directories.
                    if let Ok(text) = fs::read_to_string(&ent) {
                        self.ingest_file(&ent, &text);
                    }
                }
            }
            return Ok(());
        }
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read oracle file `{}`", path.display()))?;
        self.ingest_file(path, &text);
        Ok(())
    }

    fn ingest_file(&mut self, path: &Path, text: &str) {
        let ext = path
            .extension()
            .and_then(|e| e.to_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        match ext.as_str() {
            "ll" => self.merge_ll(parse_ll(text)),
            "mir" => self.merge_mir(parse_mir(text)),
            "yaml" | "yml" => self.merge_remarks(parse_opt_yaml(text)),
            _ => {
                // Content-sniff layout dumps, rustc remark logs, and custom-named sidecars.
                if text.contains("*** Dumping AST Record Layout") || text.contains("Vtable for '") {
                    self.merge_clang_layouts(parse_clang_layouts(text));
                } else if text.contains("--- !Passed")
                    || text.contains("--- !Missed")
                    || text.contains("--- !Analysis")
                {
                    self.merge_remarks(parse_opt_yaml(text));
                } else if text.contains("note: ")
                    && (text.contains("(success):") || text.contains("(missed):"))
                {
                    self.merge_remarks(parse_rustc_remarks(text));
                } else if text.starts_with("; ModuleID =")
                    || text.contains("\ndefine ")
                    || text.contains("\ndeclare ")
                {
                    self.merge_ll(parse_ll(text));
                } else if text.contains("\nfn ") && text.contains("bb0:") {
                    self.merge_mir(parse_mir(text));
                }
            }
        }
    }

    /// Resolve a C++/LLVM `@alias` chain to its target symbol (bounded against cycles).
    pub fn resolve_alias<'a>(&'a self, sym: &'a str) -> &'a str {
        let mut cur = sym;
        for _ in 0..8 {
            match self.aliases.get(cur) {
                Some(next) if next != cur => cur = next.as_str(),
                _ => break,
            }
        }
        cur
    }

    /// Look up an [`LlFunction`] by candidate symbol names.
    ///
    /// Lookup priority:
    /// 1. Exact match in `functions` (or via `aliases`), preferring definitions over declarations.
    /// 2. Rust v0 `Cs<base62>_` hash-normalized fallback.
    pub fn lookup_fn(&self, candidates: &[&str]) -> Option<&LlFunction> {
        if self.functions.is_empty() {
            return None;
        }
        let mut decl_fallback: Option<&LlFunction> = None;

        // Pass 1: exact + alias lookup.
        for &cand in candidates {
            if let Some(f) = self.lookup_exact_or_alias(cand) {
                if f.is_definition {
                    return Some(f);
                }
                if decl_fallback.is_none() {
                    decl_fallback = Some(f);
                }
            }
        }
        if decl_fallback.is_some() {
            return decl_fallback;
        }

        // Pass 2: Rust v0 disambiguator-normalized fallback.
        for &cand in candidates {
            if !cand.starts_with("_R") {
                continue;
            }
            let norm = normalize_rust_v0_hash(cand);
            if let Some(mapped) = self.norm_v0_map.get(&norm) {
                if let Some(f) = self.lookup_exact_or_alias(mapped) {
                    if f.is_definition {
                        return Some(f);
                    }
                    if decl_fallback.is_none() {
                        decl_fallback = Some(f);
                    }
                }
            }
        }
        decl_fallback
    }

    fn lookup_exact_or_alias(&self, sym: &str) -> Option<&LlFunction> {
        if let Some(f) = self.functions.get(sym) {
            return Some(f);
        }
        let target = self.resolve_alias(sym);
        if target != sym {
            return self.functions.get(target);
        }
        None
    }

    /// Look up a matching [`MirFunction`] for a Rust mangled symbol or leaf name.
    pub fn lookup_mir(&self, sym: &str) -> Option<&MirFunction> {
        if self.mir_functions.is_empty() {
            return None;
        }
        if let Some(idxs) = self.mir_by_leaf.get(sym) {
            if let Some(&idx) = idxs.first() {
                return self.mir_functions.get(idx);
            }
        }
        let (cands, _) = extract_rust_v0_fn_candidates(sym);
        for c in cands {
            if let Some(idxs) = self.mir_by_leaf.get(&c) {
                if let Some(&idx) = idxs.first() {
                    return self.mir_functions.get(idx);
                }
            }
        }
        None
    }

    /// Return all vtable methods mapped at vptr-relative `slot` across loaded C++ vtables.
    pub fn vtable_methods_at_slot(&self, slot: usize) -> Vec<(&str, &str, Option<&LlFunction>)> {
        let mut out = Vec::new();
        for (cls, vt) in &self.layouts.vtables {
            for e in &vt.entries {
                if e.vptr_slot == Some(slot) {
                    if let Some(sym) = &e.mangled_symbol {
                        let resolved = self.lookup_exact_or_alias(sym);
                        out.push((cls.as_str(), sym.as_str(), resolved));
                    }
                }
            }
        }
        out
    }

    /// Resolve the `(arg_count, ret_count, uses_sret)` ABI hint for an LLVM indirect call site,
    /// cross-checking against joined vtable method signatures when a unique slot target exists.
    pub fn resolve_indirect_call_sig_with_sret(
        &self,
        site: &IndirectCallSite,
    ) -> (usize, usize, bool) {
        if let Some(slot) = site.vtable_slot {
            let methods = self.vtable_methods_at_slot(slot);
            let known: Vec<&LlFunction> = methods.iter().filter_map(|(_, _, f)| *f).collect();
            if !known.is_empty() {
                let first = (
                    known[0].positional_arg_count(),
                    known[0].ret_regs.len(),
                    known[0].uses_sret,
                );
                if known.iter().all(|f| {
                    (f.positional_arg_count(), f.ret_regs.len(), f.uses_sret) == first
                }) {
                    return (first.0.min(8), first.1.min(2), first.2);
                }
            }
        }
        (site.arg_count.min(8), site.ret_count.min(2), site.uses_sret)
    }

    /// Resolve the `(arg_count, ret_count)` ABI hint for an LLVM indirect call site,
    /// cross-checking against joined vtable method signatures when a unique slot target exists.
    pub fn resolve_indirect_call_sig(&self, site: &IndirectCallSite) -> (usize, usize) {
        let (a, r, _) = self.resolve_indirect_call_sig_with_sret(site);
        (a, r)
    }
}

// ============================================================================
// Low-level balanced-delimiter helpers
// ============================================================================

fn find_top_level_at(s: &str) -> Option<usize> {
    let mut paren = 0i32;
    let mut brace = 0i32;
    let mut bracket = 0i32;
    let mut in_quotes = false;
    for (i, ch) in s.char_indices() {
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if in_quotes {
            continue;
        }
        match ch {
            '(' => paren += 1,
            ')' => paren -= 1,
            '{' => brace += 1,
            '}' => brace -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            '@' if paren == 0 && brace == 0 && bracket == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut in_quotes = false;
    for (i, ch) in s[open_idx..].char_indices() {
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if in_quotes {
            continue;
        }
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open_idx + i);
                }
            }
            _ => {}
        }
    }
    None
}

pub fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut paren = 0i32;
    let mut brace = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut in_quotes = false;
    let mut start = 0;
    for (i, ch) in s.char_indices() {
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if in_quotes {
            continue;
        }
        match ch {
            '(' => paren += 1,
            ')' => paren -= 1,
            '{' => brace += 1,
            '}' => brace -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            '<' => angle += 1,
            '>' => angle -= 1,
            ',' if paren == 0 && brace == 0 && bracket == 0 && angle == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        let tail = &s[start..];
        if !tail.trim().is_empty() {
            out.push(tail);
        }
    }
    out
}

pub fn split_top_level_whitespace(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut paren = 0i32;
    let mut brace = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut in_quotes = false;
    let mut tok_start: Option<usize> = None;

    for (i, ch) in s.char_indices() {
        if ch == '"' {
            in_quotes = !in_quotes;
            if tok_start.is_none() {
                tok_start = Some(i);
            }
            continue;
        }
        if !in_quotes {
            let at_top = paren == 0 && brace == 0 && bracket == 0 && angle == 0;
            if ch.is_whitespace() && at_top {
                if let Some(st) = tok_start.take() {
                    out.push(&s[st..i]);
                }
                continue;
            }
            if tok_start.is_none() {
                tok_start = Some(i);
            }
            match ch {
                '(' => paren += 1,
                ')' => paren -= 1,
                '{' => brace += 1,
                '}' => brace -= 1,
                '[' => bracket += 1,
                ']' => bracket -= 1,
                '<' => angle += 1,
                '>' => angle -= 1,
                _ => {}
            }
        } else if tok_start.is_none() {
            tok_start = Some(i);
        }
    }
    if let Some(st) = tok_start {
        out.push(&s[st..]);
    }
    out
}

// ============================================================================
// Unit Tests
// ============================================================================

/// Auto-discover compiler-oracle sidecar directories adjacent to `atoms_path` (`<atoms_dir>/.oracle`
/// and `<atoms_dir>/../.oracle`), returning existing directories that contain at least one file.
pub fn discover_oracle_sources(atoms_path: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let Some(gen_dir) = atoms_path.parent() else {
        return found;
    };
    let mut candidates = vec![gen_dir.join(".oracle")];
    if let Some(pkg_dir) = gen_dir.parent() {
        candidates.push(pkg_dir.join(".oracle"));
    }
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for dir in candidates {
        if !dir.is_dir() || !seen.insert(dir.clone()) {
            continue;
        }
        let has_file = fs::read_dir(&dir)
            .ok()
            .into_iter()
            .flatten()
            .filter_map(|e| e.ok())
            .any(|e| e.path().is_file());
        if has_file {
            found.push(dir);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_LL: &str = r#"; ModuleID = 'my_lib.cpp'
target triple = "aarch64-unknown-linux-gnu"

@_ZTV6Widget = constant { [5 x ptr] } { [5 x ptr] [ptr null, ptr @_ZTI6Widget, ptr @_ZN6WidgetD1Ev, ptr @_ZN6Widget4stepEm, ptr @_ZNK6Widget5valueEv] }

@_ZN6WidgetD2Ev = unnamed_addr alias void (ptr), ptr @_ZN6WidgetD1Ev

define dso_local void @fill_sret(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %out, ptr noalias readonly captures(none) dereferenceable(16) %src, i64 noundef %len) local_unnamed_addr #0 {
entry:
  br label %loop

loop:
  %iv = phi i64 [ 0, %entry ], [ %next, %loop ]
  %gep = getelementptr inbounds nuw i8, ptr %src, i64 %iv
  %v = load i8, ptr %gep, align 1, !tbaa !4
  %next = add nuw nsw i64 %iv, 1
  %cmp = icmp ult i64 %next, %len
  br i1 %cmp, label %loop, label %done

done:
  tail call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %src, i64 %len, i1 false)
  ret void
}

define dso_local i64 @dispatch_widget(ptr noundef %obj, i64 noundef %delta) local_unnamed_addr #0 {
entry:
  %vptr = load ptr, ptr %obj, align 8, !tbaa !6
  %slot_ptr = getelementptr inbounds nuw i8, ptr %vptr, i64 8
  %fn_ptr = load ptr, ptr %slot_ptr, align 8
  %res = tail call noundef i64 %fn_ptr(ptr noundef nonnull align 8 dereferenceable(16) %obj, i64 noundef %delta)
  ret i64 %res
}

define dso_local void @_ZN6WidgetD1Ev(ptr noundef %this) #0 {
entry:
  ret void
}

define dso_local i64 @_ZN6Widget4stepEm(ptr noundef %this, i64 noundef %delta) #0 {
entry:
  ret i64 %delta
}

define dso_local i64 @_ZNK6Widget5valueEv(ptr readonly %this) #0 {
entry:
  ret i64 0
}

declare void @panic_abort() #1
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

attributes #0 = { nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { cold noreturn nounwind }

!1 = !{!"Simple C++ TBAA"}
!2 = !{!"omnipotent char", !1, i64 0}
!3 = !{!"struct.Buffer", !2, i64 0}
!4 = !{!3, !2, i64 0}
!5 = !{!"vtable pointer", !1, i64 0}
!6 = !{!5, !5, i64 0}
"#;

    const SAMPLE_LAYOUTS: &str = r#"*** Dumping AST Record Layout
         0 | struct WidgetHeader
         0 |   void** (vtable pointer)
       8:0-7 |   unsigned int tag
      8:8-31 |   unsigned int flags
        16 |   unsigned long count
           | [sizeof=24, dsize=24, align=8,
           |  nvsize=24, nvalign=8]

Vtable for 'Widget' (5 entries).
   0 | offset_to_top (0)
   1 | Widget RTTI
       -- (Widget, 0) vtable address --
   2 | Widget::~Widget() [complete]
   3 | unsigned long Widget::step(unsigned long)
   4 | unsigned long Widget::value() const
"#;

    const SAMPLE_MIR: &str = r#"fn my_lib::<impl at src/lib.rs:10:1: 10:19>::process(_1: &mut [u8], _2: &[u8], _3: usize) -> core::result::Result<usize, Error> {
    debug dst => _1;
    debug src => _2;
    debug limit => _3;
    let mut _4: Option<u8>;
    scope 1 (inlined core::slice::<impl [u8]>::len) {
    }
    bb0: {
        _4 = helper_encode::<u8, u64>(_1, _2) -> [return: bb1, unwind unreachable];
    }
}
"#;

    const SAMPLE_OPT_YAML: &str = r#"--- !Passed
Pass:            inline
Name:            Inlined
Function:        dispatch_widget
Args:
  - Callee:          helper_add
  - String:          ' inlined into '
...
--- !Passed
Pass:            loop-unroll
Name:            FullyUnrolled
Function:        fill_sret
Args:
  - UnrollCount:     4
...
--- !Passed
Pass:            loop-vectorize
Name:            Vectorized
Function:        fill_sret
Args:
  - VectorizationFactor: 8
...
--- !Passed
Pass:            licm
Name:            Hoisted
Function:        fill_sret
Args:
  - String:          'hoisting load'
...
--- !Missed
Pass:            loop-vectorize
Name:            MissedDetails
Function:        dispatch_widget
Args:
  - String:          'not vectorizable'
...
"#;

    const SAMPLE_RUSTC_REMARKS: &str = r#"note: <unknown file>:0:0 inline (success): 'my_lib::inner' inlined into 'my_lib::outer' with (cost=-15)
note: src/lib.rs:42:5 loop-unroll (success): unrolled loop by a factor of 4
note: src/lib.rs:50:9 licm (success): hoisting load
note: src/lib.rs:60:1 loop-vectorize (missed): cannot vectorize
"#;

    #[test]
    fn parses_ll_sret_noreturn_ptr_vs_int_tbaa_iv_memop_and_vtable_indirect_call() {
        let m = parse_ll(SAMPLE_LL);
        assert!(m.parse_warnings.is_empty(), "warnings: {:?}", m.parse_warnings);

        let by = m.by_name();
        let fill = by["fill_sret"];
        assert!(fill.uses_sret);
        assert_eq!(fill.arg_regs, vec![8, 0, 1]);
        assert_eq!(fill.ordered_entry_args(), vec![8, 0, 1]);
        assert_eq!(fill.positional_arg_count(), 2);
        assert!(fill.ret_regs.is_empty());
        assert!(!fill.noreturn);
        assert_eq!(
            fill.memory_effect.as_deref(),
            Some("memory(argmem: readwrite)")
        );

        // Parameter classification: x8 = sret ptr, x0 = RO noalias ptr, x1 = i64 int.
        assert_eq!(fill.param_kind_for_reg(8), Some(&ParamKind::Pointer));
        assert_eq!(fill.param_kind_for_reg(0), Some(&ParamKind::Pointer));
        assert_eq!(fill.param_kind_for_reg(1), Some(&ParamKind::Integer(64)));
        let p_src = fill.param_for_reg(0).unwrap();
        assert_eq!(p_src.access_role(), Some(AccessRole::ReadOnly));
        assert!(p_src.noalias);
        assert_eq!(p_src.dereferenceable, Some(16));
        assert_eq!(p_src.captures.as_deref(), Some("captures(none)"));

        // Pointer alias pairs never include the `i64 %len` parameter!
        let (disj, may) = fill.pointer_alias_pairs();
        assert!(disj.is_empty());
        assert!(may.is_empty());

        // TBAA, nuw/nsw loop IV, and memcpy extraction.
        assert!(fill.tbaa_tags_used.contains(&4));
        assert!(
            fill.tbaa_struct_accesses
                .contains(&("struct.Buffer".to_string(), 0))
        );
        assert!(fill.nuw_nsw_ivs.iter().any(|iv| iv.phi_var == "iv" && iv.nuw && iv.nsw));
        assert_eq!(fill.mem_ops.len(), 1);
        assert_eq!(fill.mem_ops[0].kind, "memcpy");

        // Noreturn declaration recovery.
        let panic_fn = by["panic_abort"];
        assert!(!panic_fn.is_definition);
        assert!(panic_fn.noreturn);

        // Indirect call with vtable slot recovery (`+8` bytes -> slot 1).
        let disp = by["dispatch_widget"];
        assert_eq!(disp.arg_regs, vec![0, 1]);
        assert_eq!(disp.ret_regs, vec![0]);
        assert_eq!(disp.indirect_calls.len(), 1);
        let ic = &disp.indirect_calls[0];
        assert_eq!(ic.arg_count, 2);
        assert_eq!(ic.ret_count, 1);
        assert_eq!(ic.vtable_byte_offset, Some(8));
        assert_eq!(ic.vtable_slot, Some(1));

        // Vtable global parsing.
        let ztv = &m.vtables["_ZTV6Widget"];
        assert_eq!(ztv.entries.len(), 5);
        assert_eq!(ztv.entries[0], None);
        assert_eq!(ztv.entries[3].as_deref(), Some("_ZN6Widget4stepEm"));
    }

    #[test]
    fn resolves_cpp_aliases_and_joins_clang_vtable_layouts() {
        let mut idx = OracleIndex::default();
        idx.merge_ll(parse_ll(SAMPLE_LL));
        idx.merge_clang_layouts(parse_clang_layouts(SAMPLE_LAYOUTS));

        // C++ alias `@_ZN6WidgetD2Ev` -> `@_ZN6WidgetD1Ev`.
        let dtor = idx.lookup_fn(&["_ZN6WidgetD2Ev"]).expect("alias lookup");
        assert_eq!(dtor.name, "_ZN6WidgetD1Ev");
        assert_eq!(dtor.arg_regs, vec![0]);
        assert!(dtor.ret_regs.is_empty());

        // Clang record layout with bitfields and vtable pointer.
        let hdr = &idx.layouts.records["WidgetHeader"];
        assert_eq!(hdr.sizeof, 24);
        assert_eq!(hdr.align, 8);
        assert!(hdr.fields[0].is_vtable_ptr);
        assert_eq!(hdr.fields[1].byte_offset, 8);
        assert_eq!(hdr.fields[1].bit_range, Some((0, 7)));
        assert_eq!(hdr.fields[2].bit_range, Some((8, 31)));

        // Joined vtable slot 1 -> `_ZN6Widget4stepEm` (2 args, 1 ret).
        let methods = idx.vtable_methods_at_slot(1);
        assert_eq!(methods.len(), 1);
        assert_eq!(methods[0].0, "Widget");
        assert_eq!(methods[0].1, "_ZN6Widget4stepEm");
        let step_fn = methods[0].2.expect("matched LlFunction");
        assert_eq!(step_fn.positional_arg_count(), 2);
        assert_eq!(step_fn.ret_regs.len(), 1);

        // Indirect-call signature resolution cross-checks against vtable slot.
        let disp = idx.lookup_fn(&["dispatch_widget"]).unwrap();
        assert_eq!(idx.resolve_indirect_call_sig(&disp.indirect_calls[0]), (2, 1));
    }

    #[test]
    fn normalizes_rust_v0_hashes_and_parses_mir() {
        let ll_rust = r#"
define void @_RINvCsAbC123456_6my_lib7processNtB2_6WidgetEB2_(ptr noalias %dst, i64 %dst_len, ptr noalias readonly %src, i64 %src_len) {
entry:
  ret void
}
"#;
        let mut idx = OracleIndex::default();
        idx.merge_ll(parse_ll(ll_rust));
        idx.merge_mir(parse_mir(SAMPLE_MIR));

        // Different crate disambiguator hash still matches via v0 normalization.
        let query = "_RINvCsZzY987654_6my_lib7processNtB2_6WidgetEB2_";
        assert_eq!(
            normalize_rust_v0_hash(query),
            "_RINvCs_6my_lib7processNtB2_6WidgetEB2_"
        );
        let f = idx.lookup_fn(&[query]).expect("v0 normalized lookup");
        assert_eq!(f.arg_regs, vec![0, 1, 2, 3]);
        assert_eq!(f.param_kind_for_reg(0), Some(&ParamKind::Pointer));
        assert_eq!(f.param_kind_for_reg(1), Some(&ParamKind::Integer(64)));
        assert_eq!(f.param_kind_for_reg(2), Some(&ParamKind::Pointer));
        assert_eq!(f.param_kind_for_reg(3), Some(&ParamKind::Integer(64)));

        // Pointer alias pairs only pair `(0, 2)` (ptr, ptr), never `dst_len`/`src_len`!
        let (disj, may) = f.pointer_alias_pairs();
        assert_eq!(disj, vec![(0, 2)]);
        assert!(may.is_empty());

        // MIR join recovers Rust slice/borrow/Result types and generic calls.
        let (cands, gargs) = extract_rust_v0_fn_candidates(query);
        assert_eq!(cands[0], "process");
        assert_eq!(gargs, vec!["Widget"]);
        let mf = idx.lookup_mir(query).expect("mir lookup");
        assert_eq!(mf.leaf_name, "process");
        assert_eq!(mf.params.len(), 3);
        assert_eq!(mf.params[0].debug_name.as_deref(), Some("dst"));
        assert_eq!(mf.params[0].role, RustBorrowRole::MutSlice);
        assert_eq!(mf.params[1].role, RustBorrowRole::SharedSlice);
        assert_eq!(mf.params[2].role, RustBorrowRole::OwnedValue);
        assert_eq!(mf.ret_role, RustBorrowRole::ResultTy);
        assert_eq!(mf.inlined_scopes.len(), 1);
        assert!(mf.generic_calls.contains("helper_encode::<u8, u64>"));
    }

    #[test]
    fn parses_clang_yaml_and_rustc_remarks_and_loads_directory() {
        let yaml_rem = parse_opt_yaml(SAMPLE_OPT_YAML);
        assert_eq!(yaml_rem.total_remarks, 5);
        assert_eq!(yaml_rem.passed_remarks, 4);
        assert_eq!(yaml_rem.missed_remarks, 1);
        assert_eq!(yaml_rem.total_inlines, 1);
        assert_eq!(yaml_rem.total_unrolls, 1);
        assert_eq!(yaml_rem.total_vectorizes, 1);
        assert_eq!(yaml_rem.total_licm_hoists, 1);
        assert_eq!(yaml_rem.by_function["fill_sret"].unroll_factors, vec![4]);
        assert_eq!(yaml_rem.by_function["fill_sret"].vectorize_widths, vec![8]);
        assert_eq!(
            yaml_rem.by_function["dispatch_widget"].inlined_callees,
            vec!["helper_add"]
        );

        let rust_rem = parse_rustc_remarks(SAMPLE_RUSTC_REMARKS);
        assert_eq!(rust_rem.total_remarks, 4);
        assert_eq!(rust_rem.passed_remarks, 3);
        assert_eq!(rust_rem.missed_remarks, 1);
        assert_eq!(
            rust_rem.by_function["my_lib::outer"].inlined_callees,
            vec!["my_lib::inner"]
        );
        assert_eq!(rust_rem.unattributed_unrolls, vec![4]);
        assert_eq!(rust_rem.unattributed_licm_hoists, 1);

        // End-to-end directory load via `OracleIndex::load_paths`.
        let dir = std::env::temp_dir().join(format!(
            "arm64_decompile_oracle_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("unit.ll"), SAMPLE_LL).unwrap();
        fs::write(dir.join("unit.mir"), SAMPLE_MIR).unwrap();
        fs::write(dir.join("unit.layouts.txt"), SAMPLE_LAYOUTS).unwrap();
        fs::write(dir.join("unit.opt.yaml"), SAMPLE_OPT_YAML).unwrap();
        fs::write(dir.join("rustc.remarks.txt"), SAMPLE_RUSTC_REMARKS).unwrap();

        let idx = OracleIndex::load_paths(&[dir.clone()]).unwrap();
        assert!(!idx.is_empty());
        assert!(idx.lookup_fn(&["fill_sret"]).is_some());
        assert!(idx.lookup_fn(&["_ZN6WidgetD2Ev"]).is_some());
        assert!(idx.lookup_mir("process").is_some());
        assert_eq!(idx.layouts.records.len(), 1);
        assert_eq!(idx.vtable_methods_at_slot(1).len(), 1);
        assert_eq!(idx.remarks.total_remarks, 9);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn aapcs64_enforces_i128_alignment_non_splitting_and_simd_zero_gpr_slots() {
        let ll = r#"
define i64 @align_i128(i64 %a, i128 %b, ptr %p) {
entry:
  ret i64 %a
}

define void @spill_i128_at_x7(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i128 %spilled, ptr %after_spill) {
entry:
  ret void
}

define void @spill_pair_struct_at_x7(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, { i64, i64 } %spilled, ptr %after_spill) {
entry:
  ret void
}

define <4 x i32> @simd_vec_args(ptr %p, <4 x i32> %v, <vscale x 4 x i32> %sv, i64 %n, <{ i64, i64 }> %packed) {
entry:
  ret <4 x i32> %v
}
"#;
        let m = parse_ll(ll);
        let by_name = |name: &str| {
            m.functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing function {name}"))
        };

        // AAPCS64 C.3: `i128` skips odd `x1`, occupying `[x2, x3]`; `%p` gets `x4`.
        let f_align = by_name("align_i128");
        assert_eq!(f_align.params[0].reg_slots, vec![0]);
        assert_eq!(f_align.params[1].reg_slots, vec![2, 3]);
        assert_eq!(f_align.params[2].reg_slots, vec![4]);
        assert_eq!(f_align.arg_regs, vec![0, 2, 3, 4]);
        assert_eq!(f_align.param_kind_for_reg(1), None);
        assert_eq!(f_align.param_kind_for_reg(4), Some(&ParamKind::Pointer));

        // AAPCS64 C.11: 2-register `i128` or `{ i64, i64 }` at `next_gpr == 7` spills instead of splitting.
        for name in ["spill_i128_at_x7", "spill_pair_struct_at_x7"] {
            let f = by_name(name);
            assert_eq!(f.params[6].reg_slots, vec![6]);
            assert!(f.params[7].reg_slots.is_empty(), "{name}: param 7 must spill");
            assert!(f.params[8].reg_slots.is_empty(), "{name}: param 8 must spill");
            assert_eq!(f.arg_regs, vec![0, 1, 2, 3, 4, 5, 6]);
        }

        // SIMD `<4 x i32>` and `<vscale x 4 x i32>` consume 0 GPR slots (both param & ret),
        // while packed literal structs `<{ i64, i64 }>` still consume 2 GPR slots.
        let f_vec = by_name("simd_vec_args");
        assert_eq!(f_vec.params[0].reg_slots, vec![0]);
        assert!(f_vec.params[1].reg_slots.is_empty());
        assert!(f_vec.params[2].reg_slots.is_empty());
        assert_eq!(f_vec.params[3].reg_slots, vec![1]);
        assert_eq!(f_vec.params[4].reg_slots, vec![2, 3]);
        assert_eq!(f_vec.arg_regs, vec![0, 1, 2, 3]);
        assert!(f_vec.ret_regs.is_empty());
    }

    #[test]
    fn discovers_adjacent_dot_oracle_sidecar_directory() {
        let dir = std::env::temp_dir().join(format!(
            "arm64_decompile_discover_oracle_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let gen_dir = dir.join("Generated");
        let oracle_dir = gen_dir.join(".oracle");
        fs::create_dir_all(&oracle_dir).unwrap();
        let atoms_path = gen_dir.join("AlphaAtoms.lean");
        fs::write(&atoms_path, "-- dummy\n").unwrap();

        // Empty `.oracle/` directory is ignored.
        assert!(discover_oracle_sources(&atoms_path).is_empty());

        // Populated `.oracle/` directory is discovered and loads cleanly.
        fs::write(
            oracle_dir.join("alpha.ll"),
            "define dso_local i64 @alpha_add(i64 %a, i64 %b) {\n  ret i64 %a\n}\n",
        )
        .unwrap();
        let found = discover_oracle_sources(&atoms_path);
        assert_eq!(found, vec![oracle_dir.clone()]);
        let idx = OracleIndex::load_paths(&found).unwrap();
        let ll = idx.lookup_fn(&["alpha_add"]).unwrap();
        assert_eq!(ll.arg_regs, vec![0, 1]);
        assert_eq!(ll.ret_regs, vec![0]);

        let _ = fs::remove_dir_all(&dir);
    }
}
