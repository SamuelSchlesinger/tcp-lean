// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Integration tests exercising `arm64_decompile`'s public library API.

use arm64_decompile::{cfg, decode, dwarf, fn_lift};

#[test]
fn public_api_decodes_builds_cfg_and_infers_frame() {
    // `add x0, x0, #1; ret`
    let words: [u32; 2] = [0x9100_0400, 0xd65f_03c0];
    let mut bytes = Vec::with_capacity(words.len() * 4);
    for w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }

    let first = decode::decode_leaf_word(words[0], 0).expect("decode `add x0, x0, #1`");
    assert!(matches!(first, decode::Instr::AddSubImm { .. }));

    let mach_cfg = cfg::build_mach_cfg(&bytes).expect("build leaf MachCfg");
    assert_eq!(mach_cfg.blocks.len(), 1);
    assert_eq!(mach_cfg.entry, 0);

    let fn_cfg = fn_lift::build_fn_mach_cfg(
        &bytes,
        &[],
        &[],
        &fn_lift::IndirectSigs::default(),
    )
    .expect("build function MachCfg");
    let layout = fn_lift::infer_frame_layout(&fn_cfg, 0, &[]).expect("infer empty frame layout");
    assert_eq!(layout.frame_size, 0);

    let sig = dwarf::DwarfFnSig {
        display_name: "inc".to_string(),
        arg_regs: vec![0],
        arg_names: vec![(0, "x".to_string())],
        ret_regs: vec![0],
        noreturn: false,
        uses_sret: false,
        is_declaration: false,
        stack_locals: Vec::new(),
        source: "<test>".to_string(),
    };
    assert_eq!(sig.positional_arg_count(), 1);
}
