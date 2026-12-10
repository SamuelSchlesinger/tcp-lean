// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Verified struct, `FieldLens`, `ArrayFieldLens`, `EnumCodec`, `O(F)` `StructSchema`, and
//! `StructCodec` Lean 4 emitter (`--emit-lenses`) targeting `ProofLib.VDec.High.Lens` (and
//! `ProofLib.VDec.High.EnumLens` when enums or fixed `[T; N]` array fields are emitted).

use crate::decode::MemWidth;
use crate::dwarf_enum::{
    ArrayFieldHint, EnumHint, emit_array_field_lens_lean, emit_enum_codec_lean,
    sanitize_enum_type_name,
};
use crate::dwarf_hints::{
    DwarfHints, FieldHint, StructHint, sanitize_lean_ident, sanitize_lean_type_ident,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Maximum number of scalar fields for which thin pairwise `<Struct>.<f1>_<f2>_disjoint`
/// compatibility aliases are emitted alongside `<Struct>.schema` / `<Struct>.schema_ok`.
/// Above this threshold, callers use `StructSchema.disjoint_of_ne` and
/// `readFieldRW_writeFieldRW_of_schema_ne` directly so emission stays strictly `O(F)`.
const MAX_PAIRWISE_DISJOINT_FIELDS: usize = 6;

/// Result of resolving a `(struct_name, byte_offset, width)` memory access against known layouts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldMatch {
    pub struct_name: String,
    pub field_name: String,
    pub offset: usize,
    pub bits: u8,
}

impl FieldMatch {
    /// Fully qualified Lean expression for the generated `FieldLens` declaration.
    pub fn lens_expr(&self) -> String {
        format!("{}.{}Lens", self.struct_name, self.field_name)
    }
}

/// Convert `MemWidth` to byte size.
pub fn mem_width_bytes(w: MemWidth) -> usize {
    match w {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

fn scalar_bits(size: usize) -> Option<u8> {
    match size {
        1 => Some(8),
        2 => Some(16),
        4 => Some(32),
        8 => Some(64),
        _ => None,
    }
}

/// Look up a scalar `FieldLens` matching `(struct_name, offset, width)` in `hints`.
pub fn lookup_field(
    hints: &DwarfHints,
    struct_name: &str,
    offset: usize,
    width: MemWidth,
) -> Option<FieldMatch> {
    let sh = hints.find_struct(struct_name)?;
    let want_bytes = mem_width_bytes(width);
    let field = sh
        .fields
        .iter()
        .find(|f| f.offset == offset && f.size == want_bytes)?;
    let bits = scalar_bits(field.size)?;
    Some(FieldMatch {
        struct_name: sh.name.clone(),
        field_name: field.name.clone(),
        offset: field.offset,
        bits,
    })
}

fn fields_disjoint(a: &FieldHint, b: &FieldHint) -> bool {
    a.offset + a.size <= b.offset || b.offset + b.size <= a.offset
}

fn all_fields_clean_for_codec(sh: &StructHint) -> bool {
    if sh.fields.is_empty() || sh.size == 0 {
        return false;
    }
    for (i, f) in sh.fields.iter().enumerate() {
        if scalar_bits(f.size).is_none() || f.offset + f.size > sh.size {
            return false;
        }
        for other in &sh.fields[i + 1..] {
            if !fields_disjoint(f, other) {
                return false;
            }
        }
    }
    true
}

fn is_sorted_non_overlapping(sorted_fields: &[(usize, &FieldHint, u8)], total_size: usize) -> bool {
    if sorted_fields.is_empty() || total_size == 0 {
        return false;
    }
    let mut min_off = 0usize;
    for &(_, f, _) in sorted_fields {
        if f.size == 0 || f.offset < min_off {
            return false;
        }
        let Some(end) = f.offset.checked_add(f.size) else {
            return false;
        };
        if end > total_size {
            return false;
        }
        min_off = end;
    }
    true
}

fn emit_struct_array_lenses(
    sname: &str,
    array_fields: &[ArrayFieldHint],
    scalar_field_names: &BTreeSet<String>,
) -> String {
    let mut s = String::new();
    let mut seen_fields: BTreeSet<String> = BTreeSet::new();
    for af in array_fields {
        let fname = sanitize_lean_ident(&af.name, "arr");
        if !seen_fields.insert(fname.clone()) {
            continue;
        }
        let emitted = emit_array_field_lens_lean(sname, af);
        if scalar_field_names.contains(&fname) {
            // Avoid colliding with an already-emitted scalar `<Struct>.<field>Lens` (which can
            // happen for 1/2/4/8-byte fixed arrays such as `[u8; 4]`): keep `<field>ArrayLens`
            // and drop the colliding `<field>Lens` alias.
            let san_sname = sanitize_enum_type_name(sname);
            let alias_marker = format!("\n@[expose] def {san_sname}.{fname}Lens :");
            if let Some(pos) = emitted.find(&alias_marker) {
                s.push_str(emitted[..pos].trim_end());
                s.push_str("\n\n");
                continue;
            }
        }
        s.push_str(&emitted);
        if !s.ends_with("\n\n") {
            s.push('\n');
        }
    }
    s
}

/// Emit Lean 4 `structure`, `FieldLens`, `O(F)` `StructSchema` (plus thin pairwise disjointness
/// aliases for small structs `≤ 6` fields), and linear-time `StructCodec` for a single
/// [`StructHint`].
#[allow(dead_code)]
pub fn emit_struct_lenses(sh: &StructHint) -> String {
    emit_struct_lenses_with_arrays(sh, &[])
}

/// Emit Lean 4 struct lenses together with any fixed `[T; N]` `ArrayFieldLens` / `ArrayLens`
/// declarations right after the struct's scalar `FieldLens`es.
pub fn emit_struct_lenses_with_arrays(sh: &StructHint, array_fields: &[ArrayFieldHint]) -> String {
    let scalar_fields: Vec<(&FieldHint, u8)> = sh
        .fields
        .iter()
        .filter_map(|f| scalar_bits(f.size).map(|bits| (f, bits)))
        .collect();
    if scalar_fields.is_empty() {
        if array_fields.is_empty() {
            return String::new();
        }
        return emit_struct_array_lenses(&sh.name, array_fields, &BTreeSet::new());
    }

    let mut sorted_fields: Vec<(usize, &FieldHint, u8)> = scalar_fields
        .iter()
        .enumerate()
        .map(|(idx, &(f, bits))| (idx, f, bits))
        .collect();
    sorted_fields.sort_by_key(|&(_, f, _)| (f.offset, f.size));

    let schema_valid = is_sorted_non_overlapping(&sorted_fields, sh.size);

    // Map original scalar_fields index -> sorted index in `schema.spans`.
    let mut sorted_idx_of = vec![0usize; scalar_fields.len()];
    for (s_idx, &(orig_idx, _, _)) in sorted_fields.iter().enumerate() {
        sorted_idx_of[orig_idx] = s_idx;
    }

    let mut s = String::new();
    let sname = &sh.name;

    // 1. Typed Lean 4 structure definition.
    writeln!(s, "/-- Typed high-level layout for `{}` ({} bytes). -/", sname, sh.size).unwrap();
    writeln!(s, "structure {} where", sname).unwrap();
    for (f, bits) in &scalar_fields {
        writeln!(s, "  {} : BitVec {}", f.name, bits).unwrap();
    }
    writeln!(s, "  deriving DecidableEq, Repr, Inhabited\n").unwrap();

    // 2. Per-field `FieldLens` declarations.
    let mut scalar_field_names: BTreeSet<String> = BTreeSet::new();
    for (f, bits) in &scalar_fields {
        scalar_field_names.insert(f.name.clone());
        writeln!(
            s,
            "@[expose] def {}.{f_name}Lens : VDec.High.FieldLens (BitVec {bits}) :=\n  VDec.High.FieldLens.u{bits} {off}",
            sname,
            f_name = f.name,
            bits = bits,
            off = f.offset
        )
        .unwrap();
    }
    writeln!(s).unwrap();

    // 2b. Per-field fixed `[T; N]` `ArrayFieldLens` / `ArrayLens` declarations.
    if !array_fields.is_empty() {
        s.push_str(&emit_struct_array_lenses(
            sname,
            array_fields,
            &scalar_field_names,
        ));
    }

    // 3. `O(F)` sorted `StructSchema` + single `decide +kernel` validity theorem.
    if schema_valid {
        writeln!(
            s,
            "@[expose] def {sname}.schema : VDec.High.StructSchema where",
            sname = sname
        )
        .unwrap();
        writeln!(s, "  size := {}", sh.size).unwrap();
        writeln!(s, "  spans := [").unwrap();
        for (i, &(_, f, _)) in sorted_fields.iter().enumerate() {
            let comma = if i + 1 < sorted_fields.len() { "," } else { "" };
            writeln!(s, "    {sname}.{f_name}Lens.span{comma}", sname = sname, f_name = f.name)
                .unwrap();
        }
        writeln!(s, "  ]\n").unwrap();
        writeln!(
            s,
            "theorem {sname}.schema_ok : {sname}.schema.isSortedNonOverlapping = true := by\n  decide +kernel\n",
            sname = sname
        )
        .unwrap();

        // For small structs (≤ 6 fields), emit thin 1-line pairwise disjointness aliases backed
        // by `StructSchema.disjoint_of_ne` so existing callers keep working without extra `decide`
        // proofs. Larger structs use `StructSchema.disjoint_of_ne` /
        // `readFieldRW_writeFieldRW_of_schema_ne` directly to stay strictly `O(F)`.
        if scalar_fields.len() <= MAX_PAIRWISE_DISJOINT_FIELDS {
            let mut emitted_disj = false;
            for i in 0..scalar_fields.len() {
                for j in (i + 1)..scalar_fields.len() {
                    let (f1, _) = scalar_fields[i];
                    let (f2, _) = scalar_fields[j];
                    let si1 = sorted_idx_of[i];
                    let si2 = sorted_idx_of[j];
                    emitted_disj = true;
                    writeln!(
                        s,
                        "theorem {sname}.{f1}_{f2}_disjoint :\n    {sname}.{f1}Lens.span.disjoint {sname}.{f2}Lens.span = true :=\n  VDec.High.StructSchema.disjoint_of_ne {sname}.schema {sname}.schema_ok (i := {si1}) (j := {si2}) (by decide) (by decide) (by decide)",
                        sname = sname,
                        f1 = f1.name,
                        f2 = f2.name,
                        si1 = si1,
                        si2 = si2
                    )
                    .unwrap();
                }
            }
            if emitted_disj {
                writeln!(s).unwrap();
            }
        }
    } else if scalar_fields.len() <= MAX_PAIRWISE_DISJOINT_FIELDS {
        // Overlapping/unbounded fallback for small structs only.
        let mut emitted_disj = false;
        for i in 0..scalar_fields.len() {
            for j in (i + 1)..scalar_fields.len() {
                let (f1, _) = scalar_fields[i];
                let (f2, _) = scalar_fields[j];
                if fields_disjoint(f1, f2) {
                    emitted_disj = true;
                    writeln!(
                        s,
                        "theorem {sname}.{f1}_{f2}_disjoint :\n    {sname}.{f1}Lens.span.disjoint {sname}.{f2}Lens.span = true := by\n  decide",
                        sname = sname,
                        f1 = f1.name,
                        f2 = f2.name
                    )
                    .unwrap();
                }
            }
        }
        if emitted_disj {
            writeln!(s).unwrap();
        }
    }

    // 4. Verified `O(F)` `VDec.High.StructCodec` when all fields are non-overlapping scalars inside `size`.
    if all_fields_clean_for_codec(sh) && schema_valid {
        let k = sorted_fields.len();
        writeln!(
            s,
            "@[expose] def {sname}.codec : VDec.High.StructCodec {sname} where",
            sname = sname
        )
        .unwrap();
        writeln!(s, "  size := {}", sh.size).unwrap();

        // decode
        writeln!(s, "  decode := fun obs => do").unwrap();
        for (f, _) in &scalar_fields {
            writeln!(
                s,
                "    let {f_name} ← VDec.High.readOptField {sname}.{f_name}Lens obs",
                sname = sname,
                f_name = f.name
            )
            .unwrap();
        }
        let ctor_fields: Vec<String> = scalar_fields
            .iter()
            .map(|(f, _)| format!("{} := {}", f.name, f.name))
            .collect();
        writeln!(s, "    some {{ {} }}", ctor_fields.join(", ")).unwrap();

        // encode (preserves padding bytes as `none`, patches in sorted schema order)
        writeln!(s, "  encode := fun s =>").unwrap();
        writeln!(
            s,
            "    VDec.High.writeOptPatches (List.replicate {} (none : Option (BitVec 8))) [",
            sh.size
        )
        .unwrap();
        for (i, &(_, f, _)) in sorted_fields.iter().enumerate() {
            let comma = if i + 1 < k { "," } else { "" };
            writeln!(
                s,
                "      VDec.High.FieldPatch.ofLens {sname}.{f_name}Lens s.{f_name}{comma}",
                sname = sname,
                f_name = f.name
            )
            .unwrap();
        }
        writeln!(s, "    ]").unwrap();

        // encode_len (`O(1)` proof term via `writeOptPatches_length`)
        writeln!(s, "  encode_len := fun _ =>").unwrap();
        writeln!(
            s,
            "    (VDec.High.writeOptPatches_length _ _ {sname}.schema {sname}.schema_ok rfl (by rw [List.length_replicate]; exact Nat.le_refl _)).trans List.length_replicate",
            sname = sname
        )
        .unwrap();

        // decode_encode (`O(F)` steps via `readOptField_writeOptPatches_at`)
        writeln!(s, "  decode_encode := fun s => by").unwrap();
        writeln!(
            s,
            "    let obs0 : List (Option (BitVec 8)) := List.replicate {} none",
            sh.size
        )
        .unwrap();
        writeln!(s, "    let ps : List VDec.High.FieldPatch := [").unwrap();
        for (i, &(_, f, _)) in sorted_fields.iter().enumerate() {
            let comma = if i + 1 < k { "," } else { "" };
            writeln!(
                s,
                "      VDec.High.FieldPatch.ofLens {sname}.{f_name}Lens s.{f_name}{comma}",
                sname = sname,
                f_name = f.name
            )
            .unwrap();
        }
        writeln!(s, "    ]").unwrap();
        writeln!(
            s,
            "    have hlen0 : {sname}.schema.size ≤ obs0.length := by\n      rw [List.length_replicate]; exact Nat.le_refl _",
            sname = sname
        )
        .unwrap();
        writeln!(s, "    have hps_len : ps.length = {} := rfl", k).unwrap();
        for (si, &(_, f, _)) in sorted_fields.iter().enumerate() {
            writeln!(
                s,
                "    have hr{si} : VDec.High.readOptField {sname}.{f_name}Lens (VDec.High.writeOptPatches obs0 ps) = some s.{f_name} :=\n      VDec.High.readOptField_writeOptPatches_at obs0 ps {sname}.schema {sname}.schema_ok rfl hlen0 {sname}.{f_name}Lens s.{f_name} {si} (by rw [hps_len]; decide) rfl",
                si = si,
                sname = sname,
                f_name = f.name
            )
            .unwrap();
        }
        let hr_list: Vec<String> = (0..k).map(|i| format!("hr{}", i)).collect();
        writeln!(
            s,
            "    change (do\n{}) = some s",
            scalar_fields
                .iter()
                .map(|(f, _)| format!(
                    "      let {} ← VDec.High.readOptField {}.{}Lens (VDec.High.writeOptPatches obs0 ps)",
                    f.name, sname, f.name
                ))
                .chain(std::iter::once(format!(
                    "      some {{ {} }}",
                    ctor_fields.join(", ")
                )))
                .collect::<Vec<_>>()
                .join("\n")
        )
        .unwrap();
        writeln!(s, "    rw [{}]", hr_list.join(", ")).unwrap();
        writeln!(s, "    rfl").unwrap();
        writeln!(s).unwrap();
    }

    s
}

fn enum_richness(eh: &EnumHint) -> (u8, usize, usize, u64) {
    let has_size = u8::from(eh.size > 0);
    let field_count: usize = eh.variants.iter().map(|v| v.fields.len()).sum();
    (has_size, eh.variants.len(), field_count, eh.size)
}

fn strip_type_qualifiers(raw: &str) -> &str {
    let mut s = raw.trim();
    loop {
        let prev = s;
        for prefix in [
            "const ",
            "volatile ",
            "restrict ",
            "enum ",
            "struct ",
            "union ",
            "class ",
            "*const ",
            "*mut ",
            "&mut ",
            "&",
            "*",
        ] {
            if let Some(rest) = s.strip_prefix(prefix) {
                s = rest.trim_start();
            }
        }
        for suffix in [" const", " volatile", " restrict", "*"] {
            if let Some(rest) = s.strip_suffix(suffix) {
                s = rest.trim_end();
            }
        }
        if s == prev {
            break;
        }
    }
    s
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_type_token(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    let check_after = nb.last().is_some_and(|&b| is_ident_byte(b));
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(needle) {
        let idx = start + rel;
        let end = idx + needle.len();
        let before_ok = idx == 0 || !is_ident_byte(hb[idx - 1]);
        let after_ok = !check_after || end == hb.len() || !is_ident_byte(hb[end]);
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

fn enum_referenced_by_types(key: &str, eh: &EnumHint, type_strs: &[String]) -> bool {
    let eh_stripped = strip_type_qualifiers(&eh.name);
    let key_stripped = strip_type_qualifiers(key);
    let eh_san = sanitize_enum_type_name(&eh.name);
    let is_generic = eh_stripped.contains('<');
    let short_name = if !is_generic {
        Some(eh_stripped.rsplit("::").next().unwrap_or(eh_stripped))
    } else {
        None
    };

    for raw_ty in type_strs {
        let ty = raw_ty.trim();
        if ty.is_empty() {
            continue;
        }
        let ty_stripped = strip_type_qualifiers(ty);
        if ty_stripped == eh_stripped
            || ty_stripped == key_stripped
            || sanitize_enum_type_name(ty_stripped) == eh_san
        {
            return true;
        }
        if contains_type_token(ty, eh_stripped) || contains_type_token(ty, key_stripped) {
            return true;
        }
        if let Some(short) = short_name
            && contains_type_token(ty, short)
        {
            return true;
        }
    }
    false
}

fn select_enums_to_emit<'a>(
    hints: &'a DwarfHints,
    extra_type_refs: &[String],
    reserved_type_names: &BTreeSet<String>,
) -> Vec<(String, &'a EnumHint)> {
    let filter_by_refs = !hints.param_types.is_empty();
    let mut dedup: BTreeMap<String, &'a EnumHint> = BTreeMap::new();
    for (key, eh) in &hints.enums {
        if eh.variants.is_empty() {
            continue;
        }
        if filter_by_refs
            && !enum_referenced_by_types(key, eh, &hints.param_types)
            && !enum_referenced_by_types(key, eh, extra_type_refs)
        {
            continue;
        }
        let ename = sanitize_enum_type_name(&eh.name);
        if reserved_type_names.contains(&ename) {
            continue;
        }
        match dedup.get(&ename) {
            Some(existing) if enum_richness(existing) >= enum_richness(eh) => {}
            _ => {
                dedup.insert(ename, eh);
            }
        }
    }
    dedup.into_iter().collect()
}

/// True iff [`emit_lenses_section`] emits at least one `ArrayFieldLens` or `EnumCodec`
/// requiring `ProofLib.VDec.High.EnumLens`.
pub fn needs_enum_lens_import(hints: &DwarfHints) -> bool {
    let mut emitted_struct_names: BTreeSet<String> = BTreeSet::new();
    for sh in hints.structs.values() {
        if sh.has_scalar_lens_field() {
            emitted_struct_names.insert(sh.name.clone());
        }
        if let Some(arrs) = hints.find_struct_arrays(&sh.name)
            && !arrs.is_empty()
        {
            return true;
        }
    }
    if hints.param_types.is_empty()
        && hints.struct_arrays.values().any(|arrs| !arrs.is_empty())
    {
        return true;
    }
    !select_enums_to_emit(hints, &[], &emitted_struct_names).is_empty()
}

/// Emit the full `--emit-lenses` section for all struct layouts, fixed `[T; N]` array field
/// lenses, and relevant enum codecs present in `hints`.
pub fn emit_lenses_section(hints: &DwarfHints) -> String {
    if hints.structs.is_empty() && hints.struct_arrays.is_empty() && hints.enums.is_empty() {
        return String::new();
    }
    let mut body = String::new();
    let mut emitted_struct_names: BTreeSet<String> = BTreeSet::new();
    let mut emitted_array_structs: BTreeSet<String> = BTreeSet::new();
    let mut extra_type_refs: Vec<String> = Vec::new();

    for sh in hints.structs.values() {
        let arrs = hints.find_struct_arrays(&sh.name).unwrap_or(&[]);
        let chunk = emit_struct_lenses_with_arrays(sh, arrs);
        if !chunk.is_empty() {
            body.push_str(&chunk);
            if sh.has_scalar_lens_field() {
                emitted_struct_names.insert(sh.name.clone());
            }
            if !arrs.is_empty() {
                emitted_array_structs.insert(sh.name.clone());
                for af in arrs {
                    if let Some(et) = &af.elem_type_name {
                        extra_type_refs.push(et.clone());
                    }
                }
            }
        }
    }

    // In crate-wide or synthetic mode (no function param type filter), also emit any
    // `struct_arrays` whose owning struct had no `StructHint` entry in `hints.structs`.
    if hints.param_types.is_empty() && !hints.struct_arrays.is_empty() {
        let mut extra_arrays: BTreeMap<String, &[ArrayFieldHint]> = BTreeMap::new();
        for (raw_name, arrs) in &hints.struct_arrays {
            if arrs.is_empty() {
                continue;
            }
            let sname = sanitize_lean_type_ident(raw_name, "Struct");
            if emitted_array_structs.contains(&sname) {
                continue;
            }
            match extra_arrays.get(&sname) {
                Some(existing) if existing.len() >= arrs.len() => {}
                _ => {
                    extra_arrays.insert(sname, arrs.as_slice());
                }
            }
        }
        for (sname, arrs) in extra_arrays {
            body.push_str(&emit_struct_array_lenses(&sname, arrs, &BTreeSet::new()));
            for af in arrs {
                if let Some(et) = &af.elem_type_name {
                    extra_type_refs.push(et.clone());
                }
            }
        }
    }

    for (_ename, eh) in select_enums_to_emit(hints, &extra_type_refs, &emitted_struct_names) {
        body.push_str(&emit_enum_codec_lean(eh));
        if !body.ends_with("\n\n") {
            body.push('\n');
        }
    }

    if body.is_empty() {
        return String::new();
    }
    let mut s = String::new();
    writeln!(s, "/-! ## Verified Struct Layouts & Field Lenses (`--emit-lenses`) -/\n").unwrap();
    s.push_str(&body);
    s
}

/// Configuration for emitting a standalone crate-level shared struct lenses module.
#[derive(Debug, Clone)]
pub struct SharedLensesConfig<'a> {
    pub namespace: &'a str,
    pub crate_label: &'a str,
    pub extra_imports: &'a [String],
}

/// Emit a standalone, zero-TCB, zero-`sorry` Lean 4 `module` file containing all deduplicated
/// struct definitions, `FieldLens`es, `ArrayFieldLens`es, `EnumCodec`s, `O(F)` sorted
/// `StructSchema`s, linear disjointness lemmas, and `StructCodec`s for an entire crate.
pub fn emit_shared_lenses_module(cfg: &SharedLensesConfig<'_>, hints: &DwarfHints) -> String {
    // Deduplicate structs, array field groups, and enums by sanitized Lean name in sorted order
    // before emitting imports or declarations, ensuring zero duplicate declarations across the
    // crate and emitting `ProofLib.VDec.High.EnumLens` only when needed.
    let mut dedup_hints = DwarfHints::default();
    for sh in hints.structs.values() {
        dedup_hints
            .structs
            .entry(sh.name.clone())
            .or_insert_with(|| sh.clone());
    }
    for (raw_name, arrs) in &hints.struct_arrays {
        if arrs.is_empty() {
            continue;
        }
        let key = sanitize_lean_type_ident(raw_name, "Struct");
        match dedup_hints.struct_arrays.get(&key) {
            Some(existing) if existing.len() >= arrs.len() => {}
            _ => {
                dedup_hints.struct_arrays.insert(key, arrs.clone());
            }
        }
    }
    for eh in hints.enums.values() {
        if eh.variants.is_empty() {
            continue;
        }
        let key = sanitize_enum_type_name(&eh.name);
        match dedup_hints.enums.get(&key) {
            Some(existing) if enum_richness(existing) >= enum_richness(eh) => {}
            _ => {
                dedup_hints.enums.insert(key, eh.clone());
            }
        }
    }
    dedup_hints.unwrapped_maybe_uninit = hints.unwrapped_maybe_uninit.clone();

    let need_enum_lens = needs_enum_lens_import(&dedup_hints);

    let mut s = String::new();
    writeln!(
        s,
        r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.High.Lens"#
    )
    .unwrap();

    let mut seen_imports: BTreeSet<&str> = BTreeSet::new();
    seen_imports.insert("ProofLib.VDec.High.Lens");
    if need_enum_lens {
        writeln!(s, "public import ProofLib.VDec.High.EnumLens").unwrap();
        seen_imports.insert("ProofLib.VDec.High.EnumLens");
    }
    for imp in cfg.extra_imports {
        let trimmed = imp.trim();
        if !trimmed.is_empty() && seen_imports.insert(trimmed) {
            writeln!(s, "public import {}", trimmed).unwrap();
        }
    }

    writeln!(
        s,
        r#"
/-!
# Shared Crate-Wide Struct Layouts & Field Lenses (`{label}`)

Auto-generated out-of-source by `tools/arm64-decompile` (`shared_lenses`).
Defines each crate struct `structure`, `FieldLens`, `O(F)` `StructSchema`, and `StructCodec`
once for shared import across all decompiled modules and proof skeletons.
-/

public section

set_option autoImplicit false

namespace {ns}

open VDec.High
"#,
        label = cfg.crate_label,
        ns = cfg.namespace,
    )
    .unwrap();

    let body = emit_lenses_section(&dedup_hints);
    if body.is_empty() {
        writeln!(s, "-- No scalar struct layouts discovered for this crate.\n").unwrap();
    } else {
        s.push_str(&body);
    }

    writeln!(s, "end {}", cfg.namespace).unwrap();
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dwarf_hints::{DwarfHints, parse_struct_spec};

    #[test]
    fn emits_structure_lenses_disjointness_and_struct_codec() {
        let mut hints = DwarfHints::default();
        let sh = parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap();
        hints.structs.insert(sh.name.clone(), sh);

        let code = emit_lenses_section(&hints);
        assert!(code.contains("structure Counter where"));
        assert!(code.contains("  tag : BitVec 32"));
        assert!(code.contains("  flags : BitVec 32"));
        assert!(code.contains("  total : BitVec 64"));
        assert!(code.contains("def Counter.tagLens : VDec.High.FieldLens (BitVec 32) :="));
        assert!(code.contains("VDec.High.FieldLens.u32 0"));
        assert!(code.contains("VDec.High.FieldLens.u32 4"));
        assert!(code.contains("VDec.High.FieldLens.u64 8"));
        assert!(code.contains("@[expose] def Counter.schema : VDec.High.StructSchema where"));
        assert!(code.contains("theorem Counter.schema_ok : Counter.schema.isSortedNonOverlapping = true := by"));
        assert!(code.contains("decide +kernel"));
        assert!(code.contains("theorem Counter.tag_flags_disjoint :"));
        assert!(code.contains("theorem Counter.tag_total_disjoint :"));
        assert!(code.contains("theorem Counter.flags_total_disjoint :"));
        assert!(code.contains("VDec.High.StructSchema.disjoint_of_ne Counter.schema Counter.schema_ok"));
        assert!(code.contains("@[expose] def Counter.codec : VDec.High.StructCodec Counter where"));
        assert!(code.contains("size := 16"));
        assert!(code.contains("VDec.High.writeOptPatches"));
        assert!(code.contains("VDec.High.writeOptPatches_length"));
        assert!(code.contains("VDec.High.readOptField_writeOptPatches_at"));
    }

    #[test]
    fn emits_50_field_struct_linear_without_quadratic_disjointness() {
        let mut fields = Vec::with_capacity(50);
        for i in 0..50usize {
            fields.push(FieldHint {
                name: format!("f{}", i),
                offset: i * 8,
                size: 8,
            });
        }
        let sh = StructHint {
            name: "Big50".to_string(),
            size: 50 * 8,
            fields,
        };

        let code = emit_struct_lenses(&sh);
        let line_count = code.lines().count();

        assert!(code.contains("structure Big50 where"));
        assert!(code.contains("@[expose] def Big50.f0Lens : VDec.High.FieldLens (BitVec 64) :="));
        assert!(code.contains("@[expose] def Big50.f49Lens : VDec.High.FieldLens (BitVec 64) :="));
        assert!(code.contains("@[expose] def Big50.schema : VDec.High.StructSchema where"));
        assert!(code.contains("theorem Big50.schema_ok : Big50.schema.isSortedNonOverlapping = true := by"));
        assert!(code.contains("decide +kernel"));
        assert!(code.contains("@[expose] def Big50.codec : VDec.High.StructCodec Big50 where"));
        assert!(code.contains("VDec.High.writeOptPatches_length"));
        assert!(code.contains("VDec.High.readOptField_writeOptPatches_at"));

        // Strictly O(F): no F*(F-1)/2 = 1225 pairwise disjointness theorems or quadratic rewrites.
        assert!(!code.contains("_disjoint :"), "unexpected pairwise disjoint theorem in 50-field struct");
        assert!(
            !code.contains("readOptField_writeOptField_disjoint"),
            "unexpected quadratic rewrite in 50-field StructCodec"
        );
        // O(F) line budget (~9*F + 30 ≈ 480 lines for F=50; quadratic would be > 5,000 lines).
        assert!(
            line_count < 700,
            "expected O(F) lines (< 700) for 50-field struct, got {line_count}"
        );
    }

    #[test]
    fn emits_unsorted_fields_sorted_in_schema() {
        let sh = StructHint {
            name: "Reordered".to_string(),
            size: 16,
            fields: vec![
                FieldHint { name: "hi".to_string(), offset: 8, size: 8 },
                FieldHint { name: "lo".to_string(), offset: 0, size: 4 },
                FieldHint { name: "mid".to_string(), offset: 4, size: 4 },
            ],
        };

        let code = emit_struct_lenses(&sh);
        let schema_pos = code.find("def Reordered.schema").unwrap();
        let lo_pos = code[schema_pos..].find("Reordered.loLens.span").unwrap();
        let mid_pos = code[schema_pos..].find("Reordered.midLens.span").unwrap();
        let hi_pos = code[schema_pos..].find("Reordered.hiLens.span").unwrap();
        assert!(lo_pos < mid_pos && mid_pos < hi_pos, "schema spans must be sorted by offset");
        assert!(code.contains("theorem Reordered.schema_ok : Reordered.schema.isSortedNonOverlapping = true := by"));
    }

    #[test]
    fn lookup_field_matches_exact_offset_and_width() {
        let mut hints = DwarfHints::default();
        let sh = parse_struct_spec("Hdr:ver@0:u8,len@2:u16,id@4:u32,ptr@8:u64").unwrap();
        hints.structs.insert(sh.name.clone(), sh);

        let m = lookup_field(&hints, "Hdr", 4, MemWidth::W32).unwrap();
        assert_eq!(m.lens_expr(), "Hdr.idLens");
        assert_eq!(m.bits, 32);

        assert!(lookup_field(&hints, "Hdr", 4, MemWidth::X64).is_none());
        assert!(lookup_field(&hints, "Hdr", 1, MemWidth::B8).is_none());
    }

    #[test]
    fn emits_shared_crate_lenses_module_without_duplicates() {
        let mut hints = DwarfHints::default();
        let sh_b = parse_struct_spec("Packet(16):id@0:u32,len@4:u32,ptr@8:u64").unwrap();
        let sh_a = parse_struct_spec("Config(8):mode@0:u16,flags@2:u16,limit@4:u32").unwrap();
        // Insert out of alphabetical order plus a duplicate under an alias key to verify
        // sorted, zero-duplicate emission.
        hints.structs.insert("Packet".into(), sh_b.clone());
        hints.structs.insert("Config".into(), sh_a);
        hints.structs.insert("pkg::Packet".into(), sh_b);

        let extra = vec![
            "ProofLib.VDec.High.Lens".to_string(),
            "MyPkg.Common".to_string(),
            "MyPkg.Common".to_string(),
            "  ".to_string(),
        ];
        let cfg = SharedLensesConfig {
            namespace: "MyPkg.Generated.CrateLenses",
            crate_label: "my_crate",
            extra_imports: &extra,
        };
        let code = emit_shared_lenses_module(&cfg, &hints);

        assert!(code.starts_with("/-\nCopyright 2026 Google LLC"));
        assert!(code.contains("\nmodule\n"));
        assert_eq!(
            code.matches("public import ProofLib.VDec.High.Lens").count(),
            1
        );
        assert_eq!(code.matches("public import MyPkg.Common").count(), 1);
        assert!(code.contains("public section"));
        assert!(code.contains("set_option autoImplicit false"));
        assert!(code.contains("namespace MyPkg.Generated.CrateLenses"));
        assert!(code.contains("open VDec.High"));
        assert!(code.contains("end MyPkg.Generated.CrateLenses"));

        // Verify both structs emitted once each, sorted alphabetically (`Config` before `Packet`).
        assert_eq!(code.matches("structure Config where").count(), 1);
        assert_eq!(code.matches("structure Packet where").count(), 1);
        assert!(code.find("structure Config where").unwrap() < code.find("structure Packet where").unwrap());
        assert_eq!(code.matches("def Config.schema : VDec.High.StructSchema").count(), 1);
        assert_eq!(code.matches("def Packet.schema : VDec.High.StructSchema").count(), 1);
        assert_eq!(code.matches("def Config.modeLens : VDec.High.FieldLens").count(), 1);
        assert_eq!(code.matches("def Packet.ptrLens : VDec.High.FieldLens").count(), 1);
        assert_eq!(code.matches("def Config.codec : VDec.High.StructCodec Config").count(), 1);
        assert_eq!(code.matches("def Packet.codec : VDec.High.StructCodec Packet").count(), 1);

        // Zero sorry / bv_decide / bv_oracle in generated shared lenses module.
        assert!(!code.contains("sorry"));
        assert!(!code.contains("bv_decide"));
        assert!(!code.contains("bv_oracle"));

        // Empty hints still produces a valid Lean 4 module without `EnumLens`.
        let empty = emit_shared_lenses_module(&cfg, &DwarfHints::default());
        assert!(empty.contains("\nmodule\n"));
        assert!(!empty.contains("ProofLib.VDec.High.EnumLens"));
        assert!(empty.contains("namespace MyPkg.Generated.CrateLenses"));
        assert!(empty.contains("end MyPkg.Generated.CrateLenses"));
    }

    #[test]
    fn emits_array_field_lenses_and_enum_codecs_with_conditional_enum_lens_import() {
        use crate::dwarf_enum::{
            ArrayFieldHint, EnumHint, EnumReprKind, EnumVariantField, EnumVariantHint,
        };

        let mut hints = DwarfHints::default();
        let counter = parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap();
        hints.structs.insert(counter.name.clone(), counter);

        // Struct with both scalar and fixed `[u32; 4]` array field.
        let holder = StructHint {
            name: "Holder".to_string(),
            size: 20,
            fields: vec![
                FieldHint {
                    name: "len".to_string(),
                    offset: 0,
                    size: 4,
                },
                FieldHint {
                    name: "slots".to_string(),
                    offset: 4,
                    size: 16,
                },
            ],
        };
        hints.structs.insert(holder.name.clone(), holder);
        hints.struct_arrays.insert(
            "my_mod::Holder".to_string(),
            vec![ArrayFieldHint {
                name: "slots".to_string(),
                offset: 4,
                elem_size: 4,
                elem_count: 4,
                elem_type_name: Some("u32".to_string()),
                is_elem_struct: false,
            }],
        );

        // Struct with a 4-byte `[u8; 4]` field whose name matches a scalar `FieldLens`:
        // must keep `Tiny.bytesArrayLens` without emitting a duplicate `Tiny.bytesLens`.
        let tiny = parse_struct_spec("Tiny(8):tag@0:u32,bytes@4:u32").unwrap();
        hints.structs.insert(tiny.name.clone(), tiny);
        hints.struct_arrays.insert(
            "Tiny".to_string(),
            vec![ArrayFieldHint {
                name: "bytes".to_string(),
                offset: 4,
                elem_size: 1,
                elem_count: 4,
                elem_type_name: Some("u8".to_string()),
                is_elem_struct: false,
            }],
        );

        let color_enum = EnumHint {
            name: "my_mod::Color".to_string(),
            size: 1,
            repr: EnumReprKind::CEnum {
                tag_offset: 0,
                tag_size: 1,
            },
            variants: vec![
                EnumVariantHint {
                    name: "Red".into(),
                    discr_value: Some(0),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "Green".into(),
                    discr_value: Some(1),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "Blue".into(),
                    discr_value: Some(2),
                    is_default_variant: false,
                    fields: vec![],
                },
            ],
        };
        let switch_enum = EnumHint {
            name: "Switch".to_string(),
            size: 1,
            repr: EnumReprKind::FlagEnum {
                tag_offset: 0,
                tag_size: 1,
            },
            variants: vec![
                EnumVariantHint {
                    name: "Off".into(),
                    discr_value: Some(0),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "On".into(),
                    discr_value: Some(1),
                    is_default_variant: false,
                    fields: vec![],
                },
            ],
        };
        let opt_nz_enum = EnumHint {
            name: "core::option::Option<core::num::nonzero::NonZero<u64>>".to_string(),
            size: 8,
            repr: EnumReprKind::SingleWordNiche {
                tag_offset: 0,
                tag_size: 8,
                niche_value: 0,
                payload_variant: "Some".into(),
                niche_variant: "None".into(),
            },
            variants: vec![
                EnumVariantHint {
                    name: "None".into(),
                    discr_value: Some(0),
                    is_default_variant: false,
                    fields: vec![],
                },
                EnumVariantHint {
                    name: "Some".into(),
                    discr_value: None,
                    is_default_variant: true,
                    fields: vec![EnumVariantField {
                        name: "__0".into(),
                        offset: 0,
                        size: 8,
                        type_name: Some("core::num::nonzero::NonZero<u64>".into()),
                    }],
                },
            ],
        };
        hints.enums.insert("my_mod::Color".into(), color_enum.clone());
        // Duplicate alias key for Color to verify zero duplicate declarations.
        hints.enums.insert("Color".into(), color_enum);
        hints.enums.insert("Switch".into(), switch_enum);
        hints
            .enums
            .insert("core::option::Option<core::num::nonzero::NonZero<u64>>".into(), opt_nz_enum);

        assert!(needs_enum_lens_import(&hints));

        let section = emit_lenses_section(&hints);
        // Existing StructCodec preserved.
        assert!(section.contains("def Counter.codec : VDec.High.StructCodec Counter where"));
        // ArrayFieldLens / ArrayLens placed right after scalar FieldLens and before StructSchema.
        let len_lens_pos = section
            .find("def Holder.lenLens : VDec.High.FieldLens (BitVec 32)")
            .expect("Holder.lenLens");
        let slots_arr_pos = section
            .find("def Holder.slotsArrayLens : VDec.High.ArrayFieldLens where")
            .expect("Holder.slotsArrayLens");
        let slots_lens_pos = section
            .find("def Holder.slotsLens : VDec.High.ArrayLens (BitVec 32)")
            .expect("Holder.slotsLens");
        let schema_pos = section
            .find("def Holder.schema : VDec.High.StructSchema where")
            .expect("Holder.schema");
        assert!(len_lens_pos < slots_arr_pos && slots_arr_pos < slots_lens_pos && slots_lens_pos < schema_pos);

        // Colliding 4-byte `[u8; 4]` keeps `ArrayFieldLens` without duplicating `Tiny.bytesLens`.
        assert!(section.contains("def Tiny.bytesArrayLens : VDec.High.ArrayFieldLens where"));
        assert_eq!(section.matches("def Tiny.bytesLens :").count(), 1);

        // Enums deduplicated and emitted cleanly.
        assert_eq!(section.matches("inductive Color where").count(), 1);
        assert_eq!(
            section.matches("def Color.codec : VDec.High.CEnumCodec Color 8 where").count(),
            1
        );
        assert_eq!(section.matches("inductive Switch where").count(), 1);
        assert_eq!(
            section.matches("def Switch.codec : VDec.High.FlagEnumCodec Switch 8 where").count(),
            1
        );
        assert_eq!(section.matches("def OptionNonZeroU64.codec : VDec.High.SingleWordNicheCodec").count(), 1);

        // Shared lenses module imports `ProofLib.VDec.High.EnumLens` once when needed.
        let extra = vec!["ProofLib.VDec.High.EnumLens".to_string()];
        let cfg = SharedLensesConfig {
            namespace: "MyPkg.Generated.CrateLenses",
            crate_label: "my_crate",
            extra_imports: &extra,
        };
        let shared = emit_shared_lenses_module(&cfg, &hints);
        assert_eq!(
            shared.matches("public import ProofLib.VDec.High.Lens").count(),
            1
        );
        assert_eq!(
            shared.matches("public import ProofLib.VDec.High.EnumLens").count(),
            1
        );
        assert_eq!(shared.matches("inductive Color where").count(), 1);
        assert_eq!(
            shared.matches("def Holder.slotsArrayLens : VDec.High.ArrayFieldLens where").count(),
            1
        );
        assert!(!shared.contains("sorry"));
        assert!(!shared.contains("bv_decide"));
        assert!(!shared.contains("bv_oracle"));

        // Scalar-only hints omit `ProofLib.VDec.High.EnumLens`.
        let mut scalar_only = DwarfHints::default();
        scalar_only.structs.insert(
            "Counter".into(),
            parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap(),
        );
        assert!(!needs_enum_lens_import(&scalar_only));
        let cfg_plain = SharedLensesConfig {
            namespace: "MyPkg.Generated.CrateLenses",
            crate_label: "my_crate",
            extra_imports: &[],
        };
        let shared_plain = emit_shared_lenses_module(&cfg_plain, &scalar_only);
        assert!(!shared_plain.contains("ProofLib.VDec.High.EnumLens"));

        // Function-scoped `param_types` filters enums to only those referenced.
        let mut fn_scoped = hints.clone();
        fn_scoped.param_types = vec!["struct Counter *".to_string(), "enum Color".to_string()];
        let scoped_section = emit_lenses_section(&fn_scoped);
        assert!(scoped_section.contains("inductive Color where"));
        assert!(!scoped_section.contains("inductive Switch where"));
        assert!(!scoped_section.contains("OptionNonZeroU64.codec"));
    }
}
