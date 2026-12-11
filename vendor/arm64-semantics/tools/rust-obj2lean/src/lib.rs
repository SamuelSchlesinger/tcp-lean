// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Object-level `cargo` / `zig cc` -> Lean 4 exporter (`rust-obj2lean`) for AArch64 verification.
//!
//! # Purpose & Trust Role (`[TCB]` + `[OUTSIDE TCB]` Split)
//! Compiles configured Rust crates or C translation units to relocatable AArch64 `.o` objects
//! (`-ffunction-sections -fdata-sections`) and emits Lean 4 modules separated by trust role:
//! 1. [`trusted_common`] (`[TCB]`): Relocatable-object model (`ObjObject`, `ObjSection`,
//!    `ObjSymbol`, `ObjReloc`, `ExternDecl`, `Extraction`, `ObjModuleMeta`) and SHA-256.
//! 2. [`trusted_extractor`] (`[TCB]`): Pure ELF64 `.o` byte parser (`parse_object`,
//!    `parse_c_object`), symbol/extern collision checks, and pre-link `Obj.ExtractedObj` emission.
//! 3. [`untrusted_atoms`] (`[OUTSIDE TCB]`): Fine-grained per-section `AtomSep.ObjLink`
//!    `CodeAtom` / `ObjDataAtom` / `ExportDef` extraction and emission, pure AArch64 relocation
//!    word encoders/decoders ([`untrusted_atoms::aarch64_reloc`]), and static ELF64 `LinkPlacement`
//!    + `PT_LOAD` slice theorem generation.
//! 4. [`untrusted_driver`] (`[OUTSIDE TCB]`): `translation.toml` / CLI config loader,
//!    `cargo rustc` / `zig cc` build orchestration, `.rlib` / `.a` archive unpacking,
//!    `root_section_closure` reachability selector, and the export pipeline + CLI dispatch
//!    ([`untrusted_driver::pipeline`]).
//! 5. [`untrusted_dwarf`] (`[OUTSIDE TCB]`): Pure `gimli` DWARF struct/union/function layout
//!    reader and `rust-obj2lean layout` CLI.
//! 6. [`untrusted_index`] (`[OUTSIDE TCB]`): JSON symbol-index schema (`*Index.json`) shared with
//!    specification coverage tools.
//!
//! This crate root is module glue only: it declares the modules above and contains no logic, so
//! the `[TCB]` surface of the crate is strictly `trusted_common/` and `trusted_extractor/`
//! (`check-trust-guards` rule `tcb-rust-import` keeps those files free of references to
//! `untrusted_*` and non-TCB workspace crates).
//!
//! # When to Read This File
//! - Only to find which module owns a piece of the pipeline; each module has its own header.
//!   CLI dispatch and `--check` diffing live in [`untrusted_driver::pipeline`].

pub mod trusted_common;
pub mod trusted_extractor;
pub mod untrusted_atoms;
pub mod untrusted_driver;
pub mod untrusted_dwarf;
pub mod untrusted_index;

#[cfg(test)]
mod tests;
