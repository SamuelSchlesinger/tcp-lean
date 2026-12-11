// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Itanium C++ ABI symbol detection and demangling helpers (`[OUTSIDE TCB]`).
//!
//! Used by `untrusted_atoms` to:
//! - Distinguish ELF Itanium C++ mangled symbols (`_Z...`) from Rust legacy mangled symbols
//!   (`_ZN...17h...E`, handled by `rustc_demangle`) and plain C symbols.
//! - Produce human-readable full C++ signatures for Lean doc comments and boundary/export matching.
//! - Produce compact short names for readable Lean atom and export identifier stems.

use cpp_demangle::{DemangleOptions, Symbol};

/// Returns `true` when `raw` looks like an ELF Itanium C++ mangled symbol (`_Z...`) and is not
/// recognized as a Rust mangled symbol by `rustc_demangle`.
pub fn is_itanium_cpp_symbol(raw: &str) -> bool {
    raw.starts_with("_Z") && rustc_demangle::try_demangle(raw).is_err()
}

/// Demangle an Itanium C++ symbol to its full human-readable signature (including parameter types).
///
/// Returns `None` for non-C++ symbols (including all C symbols and Rust legacy/v0 symbols) or if
/// `raw` fails to parse as a valid Itanium C++ symbol.
pub fn demangle_cpp_full(raw: &str) -> Option<String> {
    if !is_itanium_cpp_symbol(raw) {
        return None;
    }
    let sym = Symbol::new(raw).ok()?;
    sym.demangle().ok()
}

/// Demangle an Itanium C++ symbol to a compact form suitable for deriving Lean identifier stems:
/// omits function parameter lists and template return types, strips inline `[abi:...]` tags, and
/// normalizes common C++ special-name and operator prefixes (e.g. `operator new` -> `operator_new`,
/// `vtable for X` -> `vtable_X`, `guard variable for X` -> `guard_X`).
///
/// Returns `None` for non-C++ symbols (including all C and Rust symbols) or unparseable inputs.
pub fn demangle_cpp_short(raw: &str) -> Option<String> {
    if !is_itanium_cpp_symbol(raw) {
        return None;
    }
    let sym = Symbol::new(raw).ok()?;
    let opts = DemangleOptions::new().no_params().no_return_type();
    let demangled = sym.demangle_with_options(&opts).ok()?;
    Some(normalize_short_cpp_name(&demangled))
}

/// Return the full demangled C++ signature for `raw`, falling back to `raw` itself when it is not
/// an Itanium C++ symbol.
pub fn display_cpp_or_raw(raw: &str) -> String {
    demangle_cpp_full(raw).unwrap_or_else(|| raw.to_string())
}

/// Collapse balanced `<...>` template argument lists from a demangled C++ name while leaving any
/// unbalanced `<` (such as `operator<`) untouched.
pub(crate) fn strip_template_args(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut buf = String::new();
    let mut depth = 0usize;
    for ch in s.chars() {
        match ch {
            '<' => {
                depth += 1;
                buf.push(ch);
            }
            '>' if depth > 0 => {
                depth -= 1;
                buf.push(ch);
                if depth == 0 {
                    buf.clear();
                }
            }
            _ => {
                if depth > 0 {
                    buf.push(ch);
                } else {
                    out.push(ch);
                }
            }
        }
    }
    if !buf.is_empty() {
        out.push_str(&buf);
    }
    out
}

/// Strip inline C++11/libc++ ABI tags (`[abi:...]`) from a demangled C++ string.
fn strip_abi_tags(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(idx) = rest.find("[abi:") {
        out.push_str(&rest[..idx]);
        let after = &rest[idx + 5..];
        if let Some(close) = after.find(']') {
            rest = &after[close + 1..];
        } else {
            out.push_str(&rest[idx..]);
            return out;
        }
    }
    out.push_str(rest);
    out
}

/// Normalize special-name and operator prefixes in a parameter-free demangled C++ string.
fn normalize_short_cpp_name(raw_demangled: &str) -> String {
    let stripped = strip_abi_tags(raw_demangled);
    let mut s = stripped.trim().to_string();

    for (prefix, replacement) in [
        ("construction vtable for ", "construction_vtable_"),
        ("vtable for ", "vtable_"),
        ("VTT for ", "vtt_"),
        ("typeinfo name for ", "typeinfo_name_"),
        ("typeinfo fn for ", "typeinfo_fn_"),
        ("typeinfo for ", "typeinfo_"),
        ("guard variable for ", "guard_"),
        ("non-virtual thunk to ", "thunk_"),
        ("virtual thunk to ", "vthunk_"),
        ("covariant return thunk to ", "covariant_thunk_"),
        ("TLS init function for ", "tls_init_"),
        ("TLS wrapper function for ", "tls_wrapper_"),
    ] {
        if let Some(rest) = s.strip_prefix(prefix) {
            s = format!("{replacement}{rest}");
            break;
        }
    }

    s = s
        .replace("operator new[]", "operator_new_array")
        .replace("operator delete[]", "operator_delete_array")
        .replace("operator new", "operator_new")
        .replace("operator delete", "operator_delete")
        .replace("operator ", "operator_");

    s
}
