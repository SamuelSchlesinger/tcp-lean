// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Integration tests for ProofLib V2 ergonomics, FP/SIMD (`v0..v7`) ABI support,
//! `--split-arms` license headers + V2 mode, `--list`/`--inspect`, and stderr diagnostics.

use arm64_decompile::{
    arm_split,
    atoms::{ParsedReloc, RelocKind, TargetRef},
    config, dwarf_hints, emit, fn_lift,
    lift::{BasicBlock, IrFn, Op, ParamTy, PureOp, Term},
    skeleton_emit,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct TestDir(PathBuf);

impl TestDir {
    fn new(tag: &str) -> Self {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!("test_v2_and_simd_{}_{}_{}", tag, std::process::id(), id));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bin_exe() -> &'static str {
    env!("CARGO_BIN_EXE_arm64-decompile")
}

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn fmt_inline_bytes(words: &[u32]) -> String {
    words_to_bytes(words)
        .into_iter()
        .map(|b| format!("0x{:02x}#8", b))
        .collect::<Vec<_>>()
        .join(", ")
}

fn write_fixture_atoms(dir: &Path) -> std::path::PathBuf {
    let gen_dir = dir.join("MyPkg/Generated");
    fs::create_dir_all(&gen_dir).unwrap();

    // 1. `add_twoAtom`: `add x0, x0, x1; ret` (pure 2-arg leaf).
    let add_bytes = fmt_inline_bytes(&[0x8b01_0000u32, 0xd65f_03c0]);

    // 2. `wrap_addAtom`: calls `add_twoAtom` via `.atom add_twoAtomId 0`.
    let wrap_bytes = fmt_inline_bytes(&[
        0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
        0xd280_00a1,    // mov x1, #5
        0x9400_0000,    // bl add_two (+0x08)
        0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
        0xd65f_03c0,    // ret
    ]);

    // 3. `guarded_incAtom`: `cbz x0, +0x0c (cold); add x0, x0, #1; ret; bl core::panicking::panic`
    let guarded_bytes = fmt_inline_bytes(&[
        0xb400_0060u32, // cbz x0, +0x0c (cold block at +0x0c)
        0x9100_0400,    // add x0, x0, #1
        0xd65f_03c0,    // ret
        0x9400_0000,    // bl panic (+0x0c)
    ]);

    // 4. `simd_callAtom`: `stp x29, x30, [sp, #-16]!; fmov d0, x0; bl vec_helper; fmov x0, d0; ldp x29, x30, [sp], #16; ret`
    //    `fmov d0, x0` = 0x9e67_0000, `fmov x0, d0` = 0x9e66_0000.
    let simd_call_bytes = fmt_inline_bytes(&[
        0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
        0x9e67_0000,    // fmov d0, x0
        0x9400_0000,    // bl vec_helper (+0x08)
        0x9e66_0000,    // fmov x0, d0
        0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
        0xd65f_03c0,    // ret
    ]);

    // 5. `simd_retAtom`: `fmov d0, x0; ret` (takes x0, returns v0).
    let simd_ret_bytes = fmt_inline_bytes(&[
        0x9e67_0000u32, // fmov d0, x0
        0xd65f_03c0,    // ret
    ]);

    let atoms_src = format!(
        r#"namespace MyPkg

@[expose] def add_twoAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := add_twoAtomId,
    debugName := ".text.add_two",
    bytes := [{add_bytes}],
    relocs := []
  }}

@[expose] def wrap_addAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := wrap_addAtomId,
    debugName := ".text.wrap_add",
    bytes := [{wrap_bytes}],
    relocs := [{{ offset := 0x8, kind := .call26, target := .atom add_twoAtomId 0, addend := 0 }}]
  }}

@[expose] def guarded_incAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := guarded_incAtomId,
    debugName := ".text.guarded_inc",
    bytes := [{guarded_bytes}],
    relocs := [{{ offset := 0xc, kind := .call26, target := .sym "core_panicking_panic" false, addend := 0 }}]
  }}

@[expose] def simd_callAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := simd_callAtomId,
    debugName := ".text.simd_call",
    bytes := [{simd_call_bytes}],
    relocs := [{{ offset := 0x8, kind := .call26, target := .sym "vec_helper" false, addend := 0 }}]
  }}

@[expose] def simd_retAtom : AtomSep.ObjLink.CodeAtom :=
  {{ id := simd_retAtomId,
    debugName := ".text.simd_ret",
    bytes := [{simd_ret_bytes}],
    relocs := []
  }}
"#
    );
    let atoms_path = gen_dir.join("WidgetAtoms.lean");
    fs::write(&atoms_path, atoms_src).unwrap();
    atoms_path
}

#[test]
fn v2_config_suppresses_v1_extract_and_supports_skeleton_and_call_sigs() {
    let tmp = TestDir::new("config");
    let atoms_path = write_fixture_atoms(tmp.path());
    let cfg_path = tmp.path().join("MyPkg/decompile.toml");
    let toml_src = r#"
out_dir = "Generated"
atoms = "Generated/WidgetAtoms.lean"
v2 = true
no_dwarf = true

[[fn]]
atom = "add_two"
out = "AddTwoV2Decomp.lean"
emit_skeleton = true
skeleton_out = "../Proofs/AddTwoV2Proof.lean"

[[fn]]
atom = "add_two"
out = "AddTwoOptInPureDecomp.lean"
emit_pure = true

[[fn]]
atom = "simd_call"
out = "SimdCallDecomp.lean"
call_sigs = { "vec_helper" = [0, 0, 1, 1] }

[[fn]]
atom = "wrap_add"
out = "WrapAddDecomp.lean"
call_sigs = { "atom:add_twoAtomId" = { args = 2, rets = 1, vargs = 0, vrets = 0, sret = false } }
"#;
    fs::write(&cfg_path, toml_src).unwrap();

    // Verify TOML resolution directly.
    let batch = config::load_config(&cfg_path, None).unwrap();
    assert_eq!(batch.targets.len(), 4);
    assert!(batch.targets[0].v2);
    assert_eq!(batch.targets[0].pure_policy, config::PurePolicy::Disable);
    assert!(!batch.targets[0].emit_monadic);
    assert!(!batch.targets[0].emit_high);
    assert!(batch.targets[0].emit_skeleton);
    assert!(batch.targets[0].skeleton_out.is_some());
    assert_eq!(batch.targets[1].pure_policy, config::PurePolicy::Require);
    assert_eq!(batch.targets[2].call_sigs, vec!["vec_helper:0:0:1:1"]);
    assert_eq!(
        batch.targets[3].call_sigs,
        vec!["atom:add_twoAtomId:2:1:nosret"]
    );

    // Run CLI end-to-end with `--config`.
    let output = Command::new(bin_exe())
        .args(["--config", cfg_path.to_str().unwrap(), "-q"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "arm64-decompile --config failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let v2_decomp = fs::read_to_string(tmp.path().join("MyPkg/Generated/AddTwoV2Decomp.lean")).unwrap();
    assert!(!v2_decomp.contains("VDec.Extract"), "v2 = true must suppress V1 VDec.Extract imports");
    assert!(!v2_decomp.contains("add_twoPure"), "v2 = true must suppress V1 Pure defs");
    assert!(v2_decomp.contains("def add_twoMachCFG : FnMachCFG"));
    assert!(v2_decomp.contains("def add_twoHints : FnHints"));
    assert!(v2_decomp.contains("def add_twoIR : IRFn"));
    assert!(v2_decomp.contains("checkFnDecompiled"));

    // Explicit `emit_pure = true` overrides `v2 = true`.
    let pure_decomp =
        fs::read_to_string(tmp.path().join("MyPkg/Generated/AddTwoOptInPureDecomp.lean")).unwrap();
    assert!(pure_decomp.contains("VDec.Extract"));

    // Skeleton written to declarative `skeleton_out` in V2 style.
    let skel = fs::read_to_string(tmp.path().join("MyPkg/Proofs/AddTwoV2Proof.lean")).unwrap();
    assert!(skel.starts_with("/-\nCopyright 2026 Google LLC"));
    assert!(skel.contains("\n-/\n\nmodule\n"));
    assert!(skel.contains("public import ProofLib.ABI.V2"));
    assert!(skel.contains("import ProofLib.VDec.V2"));
    assert!(skel.contains("CallSpec.fn2"));
    assert!(skel.contains("VDec.V2.liftFn_abiCallOk_decompiled_noRelocs"));
    assert!(skel.contains("v2_start"));
    assert!(skel.contains("wp_steps"));
    assert!(skel.contains("wp_ret"));

    // Keep atoms_path alive/used check.
    assert!(atoms_path.exists());
}

#[test]
fn cli_v2_emit_skeleton_selects_bridges_and_callees() {
    let tmp = TestDir::new("skeleton");
    let atoms_path = write_fixture_atoms(tmp.path());

    // 1. Caller with direct callee (`wrap_add`): uses `liftFn_abiCallOk_decompiled` + `FnSpecAt`.
    let wrap_out = tmp.path().join("MyPkg/Generated/WrapAddDecomp.lean");
    let wrap_skel = tmp.path().join("MyPkg/Proofs/WrapAddProof.lean");
    let st = Command::new(bin_exe())
        .args([
            "--v2",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "wrap_add",
            "--namespace",
            "MyPkg.Generated",
            "--out",
            wrap_out.to_str().unwrap(),
            "--emit-skeleton",
            "--skeleton-out",
            wrap_skel.to_str().unwrap(),
            "-q",
        ])
        .output()
        .unwrap();
    assert!(
        st.status.success(),
        "wrap_add failed:\n{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let skel = fs::read_to_string(&wrap_skel).unwrap();
    assert!(skel.starts_with("/-\nCopyright 2026 Google LLC"));
    assert!(skel.contains("\n-/\n\nmodule\n"));
    assert!(skel.contains("public import ProofLib.ABI.V2"));
    assert!(skel.contains("import ProofLib.VDec.V2"));
    assert!(skel.contains("import MyPkg.Generated.WrapAddDecomp"));
    assert!(!skel.contains("public import MyPkg.Generated.WrapAddDecomp"));
    assert!(skel.contains("open Arm64 AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.V2"));
    assert!(skel.contains("FnSpecAt onExit (pl.atomAddr add_twoAtomId) add_twoSpec"));
    assert!(skel.contains("VDec.V2.liftFn_abiCallOk_decompiled "));
    assert!(skel.contains("v2_start"));
    assert!(skel.contains("wp_steps"));
    assert!(skel.contains("wp_ret"));

    // 2. Cold/panic dead-block function (`guarded_inc`): uses `_deadBlocks`!
    let guard_out = tmp.path().join("MyPkg/Generated/GuardedIncDecomp.lean");
    let guard_skel = tmp.path().join("MyPkg/Proofs/GuardedIncProof.lean");
    let st2 = Command::new(bin_exe())
        .args([
            "--v2",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "guarded_inc",
            "--out",
            guard_out.to_str().unwrap(),
            "--emit-skeleton",
            "--skeleton-out",
            guard_skel.to_str().unwrap(),
            "-q",
        ])
        .output()
        .unwrap();
    assert!(
        st2.status.success(),
        "guarded_inc failed:\n{}",
        String::from_utf8_lossy(&st2.stderr)
    );
    let gskel = fs::read_to_string(&guard_skel).unwrap();
    assert!(gskel.contains("VDec.V2.liftFn_abiCallOk_decompiled_deadBlocks"));
    assert!(gskel.contains("wp_unreachable"));

    // 3. FP/SIMD returning function (`simd_ret`): uses explicit `CallSpec` with `RegLoc.v`!
    let simd_out = tmp.path().join("MyPkg/Generated/SimdRetDecomp.lean");
    let simd_skel = tmp.path().join("MyPkg/Proofs/SimdRetProof.lean");
    let st3 = Command::new(bin_exe())
        .args([
            "--v2",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "simd_ret",
            "--ret",
            "d0",
            "--out",
            simd_out.to_str().unwrap(),
            "--emit-skeleton",
            "--skeleton-out",
            simd_skel.to_str().unwrap(),
            "-q",
        ])
        .output()
        .unwrap();
    assert!(
        st3.status.success(),
        "simd_ret failed:\n{}",
        String::from_utf8_lossy(&st3.stderr)
    );
    let sskel = fs::read_to_string(&simd_skel).unwrap();
    assert!(sskel.contains("RegLoc.v ⟨0, by decide⟩"));
    assert!(sskel.contains("VDec.V2.liftFn_abiCallOk_decompiled_noRelocs"));
}

#[test]
fn split_arms_apache_header_precedes_module_and_supports_v2() {
    let mut blocks = vec![BasicBlock {
        id: 0,
        params: vec![ParamTy::I64],
        ops: vec![],
        term: Term::Switch {
            scrut: 0,
            cases: vec![(0, 1, vec![]), (1, 2, vec![]), (2, 3, vec![])],
        },
    }];
    for id in 1..=3 {
        blocks.push(BasicBlock {
            id,
            params: vec![],
            ops: vec![Op::Pure(PureOp::Const64(id as u64), vec![])],
            term: Term::Jump {
                target: 4,
                args: vec![],
            },
        });
    }
    blocks.push(BasicBlock {
        id: 4,
        params: vec![],
        ops: vec![],
        term: Term::Ret(vec![]),
    });
    let ir = IrFn {
        entry: 0,
        params: vec![ParamTy::I64],
        ret_tys: vec![],
        allocas: vec![],
        blocks,
    };

    // V1 arm split: Apache header BEFORE `module`.
    let v1 = arm_split::emit_arm_split_modules(
        &ir,
        &arm_split::ArmSplitEmitConfig {
            base_module: "MyPkg.Proofs.Dispatch",
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Generated.DispatchDecomp",
            fn_name: "myDispatch",
            debug_name: "my_dispatch",
            pure_emitted: false,
            monadic_emitted: false,
            high_emitted: false,
            v2: false,
        },
        4,
    );
    for (_, content) in std::iter::once(&v1.common_file)
        .chain(v1.arm_files.iter())
        .chain(std::iter::once(&v1.dispatch_file))
    {
        assert!(content.starts_with("/-\nCopyright 2026 Google LLC"));
        let hdr_end = content.find("-/\n").unwrap();
        let mod_pos = content.find("\nmodule\n").unwrap();
        assert!(hdr_end < mod_pos, "Apache header must precede `module`");
    }

    // V2 arm split: Apache header BEFORE `module` + `ProofLib.VDec.V2` / `ProofLib.IPM` / `wpBlock`.
    let v2 = arm_split::emit_arm_split_modules(
        &ir,
        &arm_split::ArmSplitEmitConfig {
            base_module: "MyPkg.Proofs.Dispatch",
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Generated.DispatchDecomp",
            fn_name: "myDispatch",
            debug_name: "my_dispatch",
            pure_emitted: false,
            monadic_emitted: false,
            high_emitted: false,
            v2: true,
        },
        4,
    );
    assert!(v2.common_file.1.starts_with("/-\nCopyright 2026 Google LLC"));
    assert!(v2.common_file.1.contains("\n-/\n\nmodule\n"));
    assert!(v2.common_file.1.contains("public import ProofLib.VDec.V2"));
    assert!(v2.common_file.1.contains("public import ProofLib.IPM"));
    assert!(v2.arm_files[0].1.contains("import ProofLib.VDec.V2"));
    assert!(v2.arm_files[0].1.contains("import ProofLib.IPM"));
    assert!(v2.arm_files[0].1.contains("wpBlock onExit cfg myDispatchIR"));
    assert!(v2.dispatch_file.1.contains("wpBlock onExit cfg myDispatchIR"));
}

#[test]
fn fp_simd_parsing_lifting_emission_and_zero_omission() {
    // 1. `parse_reg_list` accepts GPRs and v0..v7 / d0..d7 / s0..s7 / q0..q7, canonicalizing to 0..7.
    let parsed = config::parse_reg_list("x0,w1,d0,s1,q2,v7").unwrap();
    assert_eq!(parsed.gprs, vec![0, 1]);
    assert_eq!(parsed.vregs, vec![0, 1, 2, 7]);
    assert!(config::parse_reg_list("v8").is_err());
    assert!(config::parse_reg_list("d9").is_err());

    // 2. Lift and emit an FP/SIMD call (`fmov d0, x0; bl vec_helper; fmov x0, d0; ret`)
    //    and a pure GPR call (`add x0, x0, x1; ret`) to verify SIMD fields are emitted iff non-zero.
    let simd_words = [
        0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
        0x9e67_0000,    // fmov d0, x0
        0x9400_0000,    // bl vec_helper (+0x08)
        0x9e66_0000,    // fmov x0, d0
        0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
        0xd65f_03c0,    // ret
    ];
    let simd_bytes = words_to_bytes(&simd_words);
    let simd_relocs = vec![ParsedReloc {
        offset: 0x08,
        kind: RelocKind::Call26,
        target: Some(TargetRef::Sym {
            name: "vec_helper".to_string(),
            weak: false,
        }),
        addend: 0,
    }];
    let simd_sigs = vec![fn_lift::CallSig {
        sym_id: 0,
        target: TargetRef::Sym {
            name: "vec_helper".to_string(),
            weak: false,
        },
        arg_count: 0,
        ret_count: 0,
        varg_count: 1,
        vret_count: 1,
        uses_sret: false,
        sret_override: None,
    }];
    let mut mach = fn_lift::build_fn_mach_cfg(
        &simd_bytes,
        &simd_relocs,
        &simd_sigs,
        &fn_lift::IndirectSigs::default(),
    )
    .unwrap();
    let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
    let hints = fn_lift::compute_fn_hints_with_masks_and_vregs(
        &mut mach,
        layout,
        &[0],
        &[],
        &[0],
        &[],
    )
    .unwrap();
    let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
    // Verify `Op::Call` has 1 varg (arg list len 1) and `vret_count == 1`.
    let call_op = ir.blocks[0]
        .ops
        .iter()
        .find(|op| matches!(op, Op::Call { .. }))
        .expect("expected Op::Call");
    assert!(matches!(
        call_op,
        Op::Call {
            sym: 0,
            args,
            ret_count: 0,
            vret_count: 1,
        } if args.len() == 1
    ));

    let emit_cfg = emit::EmitConfig {
        namespace: "MyPkg.Generated",
        fn_name: "simdCall",
        atom_import: "MyPkg.Generated.WidgetAtoms",
        atom_expr: "simd_callAtom",
        debug_name: "simd_call",
        extra_imports: &[],
        extra_opens: &[],
    };
    let lean_simd = emit::emit_fn_lean_module(&emit_cfg, &simd_bytes, &mach, &hints, &ir, false).unwrap();
    assert!(lean_simd.contains("symSimdSigs := [(0, 1, 1)],"));
    assert!(lean_simd.contains(".call26 0 (.sym \"vec_helper\" false) 0 0 0x0#8 0 1 1"));
    assert!(lean_simd.contains(".call 0 [0] 0 1"));
    assert!(!lean_simd.contains("retVRegs"));

    // Also test non-empty `retVRegs` emission on `fmov d0, x0; ret`.
    let vret_words = [0x9e67_0000u32, 0xd65f_03c0];
    let vret_bytes = words_to_bytes(&vret_words);
    let mut vret_mach = fn_lift::build_fn_mach_cfg(
        &vret_bytes,
        &[],
        &[],
        &fn_lift::IndirectSigs::default(),
    )
    .unwrap();
    let vret_lay = fn_lift::infer_frame_layout(&vret_mach, 0, &[]).unwrap();
    let vret_hints = fn_lift::compute_fn_hints_with_masks_and_vregs(
        &mut vret_mach,
        vret_lay,
        &[0],
        &[],
        &[],
        &[0],
    )
    .unwrap();
    let vret_ir = fn_lift::lift_fn(&vret_mach, &vret_hints).unwrap();
    assert_eq!(vret_ir.ret_tys, vec![ParamTy::V128]);
    let lean_vret =
        emit::emit_fn_lean_module(&emit_cfg, &vret_bytes, &vret_mach, &vret_hints, &vret_ir, false)
            .unwrap();
    assert!(lean_vret.contains("retVRegs := [0#5]"));
    assert!(!lean_vret.contains("symSimdSigs"));

    // 3. Zero-SIMD call must omit `symSimdSigs`, `retVRegs`, and trailing varg/vret args completely.
    let gpr_words = [
        0xa9bf_7bfdu32,
        0x9400_0000,
        0xa8c1_7bfd,
        0xd65f_03c0,
    ];
    let gpr_bytes = words_to_bytes(&gpr_words);
    let gpr_relocs = vec![ParsedReloc {
        offset: 0x04,
        kind: RelocKind::Call26,
        target: Some(TargetRef::Sym {
            name: "gpr_helper".to_string(),
            weak: false,
        }),
        addend: 0,
    }];
    let gpr_sigs = vec![fn_lift::CallSig {
        sym_id: 0,
        target: TargetRef::Sym {
            name: "gpr_helper".to_string(),
            weak: false,
        },
        arg_count: 1,
        ret_count: 1,
        varg_count: 0,
        vret_count: 0,
        uses_sret: false,
        sret_override: None,
    }];
    let mut gpr_mach = fn_lift::build_fn_mach_cfg(
        &gpr_bytes,
        &gpr_relocs,
        &gpr_sigs,
        &fn_lift::IndirectSigs::default(),
    )
    .unwrap();
    let gpr_lay = fn_lift::infer_frame_layout(&gpr_mach, 0, &[]).unwrap();
    let gpr_hints = fn_lift::compute_fn_hints_with_masks(&mut gpr_mach, gpr_lay, &[0], &[0]).unwrap();
    let gpr_ir = fn_lift::lift_fn(&gpr_mach, &gpr_hints).unwrap();
    let lean_gpr =
        emit::emit_fn_lean_module(&emit_cfg, &gpr_bytes, &gpr_mach, &gpr_hints, &gpr_ir, false)
            .unwrap();
    assert!(!lean_gpr.contains("symSimdSigs"));
    assert!(!lean_gpr.contains("retVRegs"));
    assert!(lean_gpr.contains(".call26 0 (.sym \"gpr_helper\" false) 1 1 }"));
    assert!(lean_gpr.contains(".call 0 [0] 1"));

    // Verify `emit_v2_proof_skeleton` emits `RegLoc.v` for FP/SIMD functions directly.
    let skel_cfg = skeleton_emit::SkeletonConfig {
        namespace: "MyPkg.Proofs",
        decomp_import: "MyPkg.Generated.SimdRetDecomp",
        atom_import: "MyPkg.Generated.WidgetAtoms",
        atom_expr: "simd_retAtom",
        fn_name: "simdRet",
        debug_name: "simd_ret",
        hints: &dwarf_hints::DwarfHints::default(),
        pure_emitted: false,
        monadic_emitted: false,
        high_emitted: false,
        extra_imports: &[],
        extra_opens: &[],
        use_bv_oracle: false,
    };
    let v2_skel = skeleton_emit::emit_v2_proof_skeleton(
        &skel_cfg,
        &vret_mach,
        &vret_hints,
        &vret_ir,
        false,
        false,
        None,
    );
    assert!(v2_skel.contains("RegLoc.x ⟨0, by decide⟩"));
    assert!(v2_skel.contains("RegLoc.v ⟨0, by decide⟩"));
}

#[test]
fn cli_list_inspect_and_actionable_diagnostics() {
    let tmp = TestDir::new("list_inspect");
    let atoms_path = write_fixture_atoms(tmp.path());

    // 1. `--list --atoms <file>`
    let list_out = Command::new(bin_exe())
        .args(["--list", "--no-dwarf", "--atoms", atoms_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        list_out.status.success(),
        "--list failed:\n{}",
        String::from_utf8_lossy(&list_out.stderr)
    );
    let list_stdout = String::from_utf8_lossy(&list_out.stdout);
    assert!(list_stdout.contains("add_two"));
    assert!(list_stdout.contains("wrap_add"));
    assert!(list_stdout.contains("guarded_inc"));
    assert!(list_stdout.contains("simd_call"));
    assert!(list_stdout.contains("insns"));

    // 2. `--inspect --atoms <file> --atom guarded_inc` (read-only: creates no extra files)
    let before_entries: Vec<_> = fs::read_dir(tmp.path().join("MyPkg/Generated"))
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    let insp_out = Command::new(bin_exe())
        .args([
            "--inspect",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "guarded_inc",
        ])
        .output()
        .unwrap();
    assert!(
        insp_out.status.success(),
        "--inspect failed:\n{}",
        String::from_utf8_lossy(&insp_out.stderr)
    );
    let insp_stdout = String::from_utf8_lossy(&insp_out.stdout);
    assert!(insp_stdout.contains("=== Inspect: `guarded_incAtom`"));
    assert!(insp_stdout.contains("unreachable_blocks = ["));
    assert!(insp_stdout.contains("[[fn]]"));
    assert!(insp_stdout.contains("v2 = true"));
    let after_entries: Vec<_> = fs::read_dir(tmp.path().join("MyPkg/Generated"))
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert_eq!(before_entries, after_entries, "--inspect must not write files");

    // 3. `--inspect` on `simd_call` shows inferred FP/SIMD callee `(vargs=1, vrets=1)` and `call_sigs` snippet.
    let insp_simd = Command::new(bin_exe())
        .args([
            "--inspect",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "simd_call",
        ])
        .output()
        .unwrap();
    assert!(insp_simd.status.success());
    let insp_simd_stdout = String::from_utf8_lossy(&insp_simd.stdout);
    assert!(insp_simd_stdout.contains("vec_helper"));
    assert!(insp_simd_stdout.contains("vargs=1, vrets=1"));
    assert!(insp_simd_stdout.contains("call_sigs = { \"vec_helper\" = [0, 0, 1, 1] }"));

    // 4. Actionable stderr hints:
    //    (a) zero-arg callee hint when `x1` is written right before `BL`
    let diag_out = Command::new(bin_exe())
        .args([
            "--v2",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "wrap_add",
            "--call-sig",
            "atom:add_twoAtomId:0:1",
        ])
        .output()
        .unwrap();
    assert!(diag_out.status.success());
    let diag_stderr = String::from_utf8_lossy(&diag_out.stderr);
    assert!(
        diag_stderr.contains("inferred with 0 args despite prior writes")
            && diag_stderr.contains("call_sigs = {"),
        "expected zero-arg callee hint in stderr, got:\n{}",
        diag_stderr
    );

    //    (b) cold/unreachable block hint mentions `unreachable_blocks = [...]`
    let cold_out = Command::new(bin_exe())
        .args([
            "--v2",
            "--no-dwarf",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "guarded_inc",
        ])
        .output()
        .unwrap();
    assert!(cold_out.status.success());
    let cold_stderr = String::from_utf8_lossy(&cold_out.stderr);
    assert!(
        cold_stderr.contains("unreachable_blocks = ["),
        "expected cold block hint in stderr, got:\n{}",
        cold_stderr
    );
}
