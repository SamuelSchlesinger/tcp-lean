// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic AArch64-to-LowIR decompiler library (`tools/arm64-decompile`).
//!
//! Exposes instruction decoding, machine-CFG construction, DWARF metadata extraction,
//! ABI/frame inference, LowIR/HighIR/monadic lifting, lens generation, equivalence proof
//! emission, and proof-skeleton emission for both the `arm64-decompile` CLI and downstream
//! Rust crates.

pub mod arm_split;
pub mod atoms;
pub mod census;
pub mod cfg;
pub mod coalesce;
pub mod config;
pub mod decode;
pub mod dwarf;
pub mod dwarf_enum;
pub mod dwarf_hints;
pub mod emit;
pub mod equiv_emit;
pub mod fn_lift;
pub mod high_emit;
pub mod infer;
pub mod inv_synth;
pub mod lens_emit;
pub mod lift;
pub mod llvm_oracle;
pub mod monadic_emit;
pub mod nat_loops;
pub mod norm;
pub mod plan;
pub mod pure_emit;
pub mod rodata_inline;
pub mod skeleton_emit;

#[doc(hidden)]
pub fn test_compile_aarch64_c(
    c_path: &std::path::Path,
    o_path: &std::path::Path,
    extra_flags: &[&str],
) -> bool {
    let Ok(llvm) =
        rust_obj2lean::untrusted_driver::resolve_llvm(None, None, "arm64-decompile tests")
    else {
        return false;
    };
    let mut cmd = std::process::Command::new(&llvm.clang);
    cmd.arg("--target=aarch64-linux-musl");
    if let Some(sysroot) = &llvm.sysroot {
        cmd.arg(format!("--sysroot={}", sysroot.display()));
    }
    cmd.args(extra_flags)
        .arg("-c")
        .arg(c_path)
        .arg("-o")
        .arg(o_path);
    cmd.status().is_ok_and(|s| s.success())
}
