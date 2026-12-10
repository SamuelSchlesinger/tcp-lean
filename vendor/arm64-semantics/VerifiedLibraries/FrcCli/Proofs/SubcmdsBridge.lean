/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Codec.Cli
public import ProofLib.Process.StaticCarve
public import VerifiedLibraries.Musl
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.FrcCli.Proofs.InitLibc
public import VerifiedLibraries.FrcCli.Proofs.CodecBridge
public import VerifiedLibraries.FrcCli.Proofs.Subcmds

/-!
# Whole-Binary Multi-Subcommand Bridge (`VerifiedLibraries.FrcCli.Proofs.SubcmdsBridge`)

Composes:
1. Static ELF lower-memory carving (`elab_static_carve`'s `<stem>_parse_ok` and `<stem>_world_init`),
2. `VerifiedLibraries.Mallocng.mkMallocngIface_init_heapCore` ghost-heap initialization over
   `brkOwn`, `physMem`, and `vaSlots`,
3. Musl CRT startup (`_start` → `_start_c` → `__libc_start_main` → `frc_init_libc_sym_ok` →
   `libc_start_main_stage2` → `__libc_start_init` → `main` → `exit` → `_Exit`), and
4. Multi-subcommand `main` contracts (`frcSubcmdsMainSpec` and `frcSubcmdsMainUsageSpec`) built on
   `VerifiedLibraries.FrcCli.Proofs.Subcmds`,

yielding turnkey whole-binary theorems `frc_c_subcmds_stmt`, `frc_c_subcmds_decode_stmt`, and
`frc_c_subcmds_usage_stmt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.Process
open VerifiedLibraries.Mallocng

/-! ## 1. Whole-Binary Placement & Loaded Context Bundles -/

/-- Combined static placement side conditions across musl CRT startup/exit, `__init_libc`,
    allocator runtime leaves, `read`/`write`, `mallocng`, and `frc_subcmds.o`. Every field defaults
    to `{}` or `by decide`, so concrete linked ELF placements instantiate `{}` directly. -/
public structure FrcCSubcmdsWholeElfPlacement (pl : LinkPlacement) : Prop where
  startup : VerifiedLibraries.Musl.MuslStartupPlacement pl := by exact {}
  initLibc : FrcInitLibcPlacement pl := by exact {}
  runtimeDeps : FrcRuntimeDepsPlacement pl := by exact {}
  readWrite : FrcReadWritePlacement pl := by exact {}
  mallocng : VerifiedLibraries.Mallocng.MallocngPlacement pl := by constructor <;> decide
  subcmds : FrcSubcmdsPlacement pl := by exact {}
  start_sym : pl.symAddr "_start" = pl.atomAddr startAtom.id := by decide
  start_ge_mmap_min : MMAP_MIN_ADDR ≤ (pl.symAddr "_start").toNat := by decide

/-- Persistent loaded code, `.rodata`, and GOT context for the multi-subcommand `FrcCli` +
    `Mallocng` + musl driver runtime (projected from `<stem>LoadedCtx` in 1 line via
    `by extract_loaded_ctx`). -/
@[expose] public def FrcCSubcmdsDriverLoadedCtx (pl : LinkPlacement) : SepProp :=
  FrcStartCtx pl ∗
  FrcInitLibcCtx pl ∗
  FrcAllocDepsCtx pl ∗
  FrcStdioCtx pl ∗
  VerifiedLibraries.Mallocng.MallocngLoadedAtoms pl ∗
  FrcSubcmdsCtx pl

public instance instSepPersistentFrcCSubcmdsDriverLoadedCtx (pl : LinkPlacement) :
    SepPersistent (FrcCSubcmdsDriverLoadedCtx pl) := by
  unfold FrcCSubcmdsDriverLoadedCtx
  infer_instance

/-! ## 2. `main` Interface Specs for Multi-Subcommand Binaries -/

/-- AAPCS64 contract for a multi-subcommand binary's `main(2, argv, envp)` when `argv[1]` points to
    `arg1 ++ [0#8]`, generalizing `frcMainModeSpec` for any `frc_cli_run_subcmds` driver. -/
@[expose] public def frcSubcmdsMainSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (_stdio : FrcStdioIface onExit pl)
    (mainStackNeed maxIn subcmdPhys subcmdSlots : Nat)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop) : AbiSpec where
  stackNeed := mainStackNeed
  pre := fun rb =>
    ⌜rb.x0 = 2#64 ∧
      rb.x1.toNat % 8 = 0 ∧
      rb.x1.toNat + 16 ≤ 2 ^ 64 ∧
      0#8 ∉ arg1 ∧
      arg1.length + 1 ≤ 2 ^ 64 ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + subcmdPhys ≤ physInit ∧
      Pure.readAllSlotsReserve + subcmdSlots ≤ slotsInit⌝ ∗
    ptsToU64 (rb.x1 + 8#64) .discarded argv1Ptr ∗
    ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗
    stdinStream stdin ∗
    stdoutStream [] ∗
    m.Heap physInit slotsInit
  post := fun _rb rb' =>
    (⌜(rb'.x0.truncate 32).signExtend 64 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
      ∃ₛ outBytes, ⌜acceptPred stdin outBytes⌝ ∗ stdoutStream outBytes) ∨ₛ
    (⌜(rb'.x0.truncate 32).signExtend 64 = 1#64 ∧ stdin.length ≤ maxIn ∧ rejectPred stdin⌝ ∗
      stdoutStream []) ∨ₛ
    (⌜(rb'.x0.truncate 32).signExtend 64 = 2#64 ∧ maxIn < stdin.length⌝ ∗
      stdoutStream [])

#derive_abi_frames frcSubcmdsMainSpec

/-- AAPCS64 usage-exit (`64#64`) contract for a multi-subcommand binary's `main(argc, argv, envp)`:
    covers both `argc ≠ 2` and `argc = 2` with an unmatched `argv[1]` satisfying `usageArg1`. -/
@[expose] public def frcSubcmdsMainUsageSpec
    (mainStackNeed : Nat)
    (usageArg1 : List (BitVec 8) → Prop) : AbiSpec where
  stackNeed := mainStackNeed
  pre := fun rb =>
    stdoutStream [] ∗
    (⌜rb.x0.truncate 32 ≠ 2#32⌝ ∨ₛ
      ∃ₛ (argv1Ptr : BitVec 64) (arg1 : List (BitVec 8)),
        ⌜rb.x0 = 2#64 ∧
          rb.x1.toNat % 8 = 0 ∧
          rb.x1.toNat + 16 ≤ 2 ^ 64 ∧
          0#8 ∉ arg1 ∧
          arg1.length + 1 ≤ 2 ^ 64 ∧
          usageArg1 arg1⌝ ∗
        ptsToU64 (rb.x1 + 8#64) .discarded argv1Ptr ∗
        ptsTo argv1Ptr .discarded (arg1 ++ [0#8]))
  post := fun _rb rb' =>
    ⌜(rb'.x0.truncate 32).signExtend 64 = 64#64⌝ ∗ stdoutStream []

#derive_abi_frames frcSubcmdsMainUsageSpec

/-! ## 3. `ExecveStackLayout` Argument Extraction & Stack/Heap Bounds -/

private theorem argv_eq_two_of_drop1 {arg1 : List (BitVec 8)} {inputs : ProcessInputs}
    (hv : inputs.Valid) (hdrop : inputs.argv.drop 1 = [arg1]) :
    ∃ arg0, inputs.argv = [arg0, arg1] := by
  cases hargv : inputs.argv with
  | nil =>
    exact absurd hargv hv.1.argc_pos
  | cons arg0 rest =>
    rw [hargv, List.drop_succ_cons, List.drop_zero] at hdrop
    exact ⟨arg0, by rw [hdrop]⟩

private theorem arg1_no_nul_and_len {inputs : ProcessInputs} {arg0 arg1 : List (BitVec 8)}
    (hv : inputs.Valid) (hargv : inputs.argv = [arg0, arg1]) :
    0#8 ∉ arg1 ∧ arg1.length + 1 ≤ 2 ^ 64 := by
  have hmem : arg1 ∈ inputs.argv := by simp [hargv]
  have hnul : 0#8 ∉ arg1 := hv.1.no_nul.1 arg1 hmem
  have hlen : arg1.length + 1 ≤ MAX_ARG_STRLEN :=
    hv.1.strlen arg1 (List.mem_append_left _ hmem)
  have hmax : MAX_ARG_STRLEN = 131072 := rfl
  exact ⟨hnul, by omega⟩

private theorem execveArgvPtr_align_and_bound {sp : BitVec 64} {inputs : ProcessInputs}
    (hv : inputs.Valid) (hsp : sp = execveInitialSp inputs) (hsp_al : sp.toNat % 16 = 0) :
    (execveArgvPtr sp).toNat % 8 = 0 ∧ (execveArgvPtr sp).toNat + 16 ≤ 2 ^ 64 := by
  have hb := execve_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_nat : sp.toNat = execveInitialSpNat inputs := by rw [hsp]; exact hb.2.2.2.2.2.2.1
  have hsp_le : sp.toNat ≤ 2 ^ 48 := by omega
  have hargv_nat : (execveArgvPtr sp).toNat = sp.toNat + 8 := by
    unfold execveArgvPtr
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem execveStackLayout_argv1_extract {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    {arg0 arg1 : List (BitVec 8)} (hargv : inputs.argv = [arg0, arg1])
    (h1 : 1 < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + 8#64) .discarded
        ((execveArgvAddrs inputs)[1]'(by simp [h1])) ∗
      ptsTo ((execveArgvAddrs inputs)[1]'(by simp [h1])) .discarded (arg1 ++ [0#8]) := by
  let E := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr
  have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
  have hptr := ExecveStackLayout.argv_ptr_ptsTo (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr) h1
  have hcstr := ExecveStackLayout.argv_cstr_ptsTo (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr) h1
  have h8 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
  have hget1 : inputs.argv[1]'h1 = arg1 := by simp [hargv]
  rw [h8] at hptr
  rw [hget1] at hcstr
  exact Entails.trans hdup (sepConj_mono hptr hcstr)

private theorem brk_bounds_of_wellFormed {img : ElfImage} {entryAddr : BitVec 64}
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entryAddr)
    (hmin : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ img.brkStart.toNat ∧
    img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  unfold ElfImage.WellFormed entryInExecRegion at hwf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
  have hr_brk := hall r hr_mem
  rw [hentry] at hr_props
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  exact ⟨by omega, by omega⟩

/-! ## 4. Shared CRT `_start` → `__init_libc` → `main` → `exit` Execution Bridge -/

private theorem zext32_zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl

private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem sp_sub48_aligned {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbound : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by
  have hle : 48#64 ≤ sp := BitVec.le_def.mpr hbound
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  rw [BitVec.toNat_sub_of_le hle, h48]
  omega

private theorem zeroExtend64_ofNat32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 inputs.argv.length) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem argc_trunc32_ne_two {inputs : ProcessInputs} (hv : inputs.Valid)
    (hne : inputs.argv.length ≠ 2) :
    (BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32)).truncate 32 ≠ 2#32 := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  rw [truncate32_zeroExtend64]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat
  omega

private theorem step_atom_blr_frameX30_conseq {onExit : ProcessOutcome → Prop}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {postS : MachineRegs → SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry sp' : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (htarget : rb.readReg64 rn = entry)
    (hsp_eq : rb.sp = sp')
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ spec.pre rb ∗ R)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → (spec.post rb rb' ∗ R) ⊢ postS rb')
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ postS rb')
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest)
      post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure :
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode : ctx ⊢ codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign_pc => ?_
  have hmono :
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R) := by
    rw [hx30.1 rb (pc + 4#64), hsp_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))
  refine Reaches.mono_pre hmono ?_
  refine AbiCallOk.step_blr hcode halign_pc hdec htarget hsp hcap hok fun rb' hcs => ?_
  rw [hx30.2 rb rb' (pc + 4#64), ← hcs.sp_eq]
  have hpc_add : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = BitVec.ofNat 64 (off + 4)
    rw [← BitVec.ofNat_add]
  rw [hpc_add]
  exact Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))))
    (hcont rb' hcs)

/-- Generic `libc_start_main_stage2Atom` handoff (`__libc_start_init` → `blr x21` (`main`) →
    `exit` → `_Exit`), shared by both matched subcommand dispatch and usage-exit proofs. -/
private theorem frc_subcmds_stage2_reaches {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    (mainSpec : AbiSpec) (hx30 : mainSpec.FrameX30)
    (P_main R_frame : SepProp)
    (entries : FsPath → Option FsEntry)
    {post : BitVec 64 → SepProp}
    (hpl : VerifiedLibraries.Musl.MuslStartupPlacement pl)
    (hctx_stage2 : ctx ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 48 + max 48 mainSpec.stackNeed ≤ cap)
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (hpre : ∀ rb_call : MachineRegs,
      rb_call.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_call.x1 = rb.x2 →
      (ctx ∗ P_main) ⊢ mainSpec.pre rb_call ∗ R_frame)
    (hpost : ∀ rb_call rb_main : MachineRegs,
      CalleeSavedPreserved rb_call rb_main →
      (mainSpec.post rb_call rb_main ∗ R_frame) ⊢
        ∃ₛ outBytes : List (BitVec 8),
          ⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := [], fs := fs }⌝ ∗
          stdoutStream outBytes) :
    Reaches onExit (pl.atomAddr VerifiedLibraries.Musl.libc_start_main_stage2Atom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        P_main ∗ stderrStream [] ∗ fsEntries .full entries)
      post := by
  have hcode_stage2 : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Musl.libc_start_main_stage2Atom pl :=
    Entails.trans hctx_stage2 (VerifiedLibraries.Musl.libcStartMainStage2Ctx_code pl)
  have hctx_start_init : ctx ⊢ VerifiedLibraries.Musl.libcStartInitCtx pl :=
    Entails.trans hctx_stage2 (VerifiedLibraries.Musl.libcStartMainStage2Ctx_init_ctx pl)
  have hctx_exit : ctx ⊢ VerifiedLibraries.Musl.exitCtx pl :=
    Entails.trans hctx_stage2 (VerifiedLibraries.Musl.libcStartMainStage2Ctx_exit_ctx pl)
  have hndef_si := hpl.ndef_start_init
  have hven_si := hpl.ven_start_init
  have hven_ex := hpl.ven_exit
  have hcap_init : VerifiedLibraries.Musl.libcStartInitEmptySpec.stackNeed ≤ cap - 48 := by
    change 32 ≤ cap - 48; omega
  have hcap_main : mainSpec.stackNeed ≤ cap - 48 := by omega
  sym_stack_alloc 48
  sym_steps
  sym_call (VerifiedLibraries.Musl.libc_start_init_sym_ok
    hpl.start_init_sym hpl.init_sym hpl.ndef_init hpl.ven_init hpl.empty_init_array)
  sym_steps 3
  simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64]
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := sp_sub48_aligned hsp hsp_bound
  let R_tail : SepProp := stderrStream [] ∗ fsEntries .full entries
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
      ((ctx ∗ P_main) ∗ R_tail))
    (by
      rw [pers_dup ctx]
      dsimp only [R_tail]
      sep_cancel)
    ?_
  refine step_atom_blr_frameX30_conseq
    (atom := VerifiedLibraries.Musl.libc_start_main_stage2Atom) (off := 0x2c)
    (rn := .gpr 21#5) (entry := rb.x0) (R := R_frame ∗ R_tail)
    (postS := fun rb_main =>
      (∃ₛ outBytes : List (BitVec 8),
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := [], fs := fs }⌝ ∗
        stdoutStream outBytes) ∗ R_tail)
    hx30 hcode_stage2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl hsp48 hcap_main
    ?_
    (fun rb_main hcs => by
      refine Entails.trans ?_ (sepConj_mono_left R_tail (hpost _ rb_main hcs))
      sep_perm)
    hmain fun rb_main hcs_main => ?_
  · rw [← sepConj_assoc (mainSpec.pre _) R_frame R_tail]
    apply sepConj_mono_left
    apply hpre <;> rfl
  have hsp_main : rb_main.sp.toNat % 16 = 0 := by
    rw [hcs_main.sp_eq]; exact hsp48
  have hdist :
      (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
        (∃ₛ outBytes : List (BitVec 8),
          ⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := [], fs := fs }⌝ ∗
          stdoutStream outBytes) ∗ R_tail) ⊢
      ∃ₛ outBytes : List (BitVec 8),
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := [], fs := fs }⌝ ∗
        ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
        stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries .full entries := by
    dsimp only [R_tail]
    simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    apply sepExists_mono; intro outBytes
    sep_perm
  refine Reaches.mono_pre hdist (Reaches.exists_left fun outBytes => Reaches.pure_left fun hexit => ?_)
  have hcap_exit : (VerifiedLibraries.Musl.exitSpec onExit outBytes [] .full entries).stackNeed ≤
      cap - 48 := by
    change 48 ≤ cap - 48; omega
  sym_call (VerifiedLibraries.Musl.exit_sym_ok outBytes [] .full entries
    hpl.exit_sym hpl.funcs_sym hpl.ndef_funcs hpl.ven_funcs
    hpl.exit_fini_sym hpl.ndef_exit_fini hpl.ven_exit_fini
    hpl.fini_sym hpl.ndef_fini hpl.ven_fini hpl.empty_fini_array
    hpl.stdio_sym hpl.ndef_stdio hpl.ven_stdio
    hpl.under_exit_sym hpl.ven_under_exit)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
  exact Reaches.pure_left False.elim

/-- Shared CRT `_start` → `_start_c` → `__libc_start_main` → `__init_libc` → `libc_start_main_stage2`
    execution for multi-subcommand binaries, threading `__init_libc`'s dynamically frozen
    `MallocngLibcAuxvCtx` into `(mkMallocngIface ...).Ctx` and `ErrnoOwn` into `m.Heap`. -/
private theorem frc_subcmds_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx0 : SepProp} [SepPersistent ctx0]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    {phdrBytes : List (BitVec 8)}
    (hpl : FrcCSubcmdsWholeElfPlacement pl)
    (physInit slotsInit : Nat) (γ : GName)
    (hctx_driver : ctx0 ⊢ FrcCSubcmdsDriverLoadedCtx pl)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bnd : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hcap : 0x5ff000 ≤ cap)
    (hstage2 :
      let muslDeps := frcAllocDepsIface onExit pl hpl.runtimeDeps
      let m := mkMallocngIface hpl.mallocng muslDeps
        (execveAuxvPtr rb.sp inputs)
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ
      let stdio := frcStdioIface onExit pl hpl.readWrite
      let E := ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr
      let auxvCtx := MallocngLibcAuxvCtx
        (pl.symAddr "__libc")
        (execveAuxvPtr rb.sp inputs)
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (execveRandomAddr inputs)
        inputs.init.auxv.randomBytes
        0#8
      let ctx1 := (ctx0 ∗ E ∗ ptsTo phdrAddr .discarded phdrBytes) ∗ auxvCtx
      inputs.Valid →
      rb.sp = execveInitialSp inputs →
      rb.sp.toNat % 16 = 0 →
      (ctx1 ⊢ ctx0 ∗ m.Ctx ∗ stdio.Ctx) →
      (ctx1 ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl) →
      (ctx1 ⊢ E) →
      ∀ (rb_s2 : MachineRegs),
        rb_s2.x0 = pl.symAddr "main" →
        rb_s2.x1 = BitVec.ofNat 64 inputs.argv.length →
        rb_s2.x2 = execveArgvPtr rb.sp →
        rb_s2.sp = rb.sp →
        Reaches onExit (pl.atomAddr VerifiedLibraries.Musl.libc_start_main_stage2Atom.id)
          (ctx1 ∗ regsOwn rb_s2 ∗ StackBelow rb_s2.sp cap ∗
            (stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap physInit slotsInit) ∗
            stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
          (fun _ => ⌜False⌝)) :
    let muslDeps := frcAllocDepsIface onExit pl hpl.runtimeDeps
    let m := mkMallocngIface hpl.mallocng muslDeps
      (execveAuxvPtr rb.sp inputs)
      (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
      (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx0 ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        FrcInitLibcGlobalsInit pl ∗
        tpidrOwn .full 0#64 ∗
        m.HeapCore physInit slotsInit ∗
        stdinStream inputs.stdin ∗ stdoutStream [] ∗
        stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
      (fun _ => ⌜False⌝) := by
  intro muslDeps m
  let stdio := frcStdioIface onExit pl hpl.readWrite
  have hctx_musl : ctx0 ⊢ VerifiedLibraries.Musl.muslStartCtx pl := by
    rw [← frcStartCtx_eq_musl]
    exact Entails.trans hctx_driver (by unfold FrcCSubcmdsDriverLoadedCtx; sep_cancel)
  have hctx_init_libc : ctx0 ⊢ FrcInitLibcCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCSubcmdsDriverLoadedCtx; sep_cancel)
  have hctx_alloc : ctx0 ⊢ FrcAllocDepsCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCSubcmdsDriverLoadedCtx; sep_cancel)
  have hctx_stdio : ctx0 ⊢ FrcStdioCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCSubcmdsDriverLoadedCtx; sep_cancel)
  have hctx_mal_atoms : ctx0 ⊢ MallocngLoadedAtoms pl :=
    Entails.trans hctx_driver (by unfold FrcCSubcmdsDriverLoadedCtx; sep_cancel)
  have hcode_start : ctx0 ⊢ CodeAtomLoaded VerifiedLibraries.Musl.startAtom pl :=
    Entails.trans hctx_musl (VerifiedLibraries.Musl.muslStartCtx_code pl)
  have hctx_sc : ctx0 ⊢ VerifiedLibraries.Musl.startCCtx pl :=
    Entails.trans hctx_musl (VerifiedLibraries.Musl.muslStartCtx_start_c pl)
  have hcode_sc : ctx0 ⊢ CodeAtomLoaded VerifiedLibraries.Musl.start_cAtom pl :=
    Entails.trans hctx_sc (VerifiedLibraries.Musl.startCCtx_code pl)
  have hgot_init : ctx0 ⊢ GotSlotFrozen pl (.sym "_init" true) :=
    Entails.trans hctx_sc (VerifiedLibraries.Musl.startCCtx_got_init pl)
  have hgot_fini : ctx0 ⊢ GotSlotFrozen pl (.sym "_fini" true) :=
    Entails.trans hctx_sc (VerifiedLibraries.Musl.startCCtx_got_fini pl)
  have hctx_lsm : ctx0 ⊢ VerifiedLibraries.Musl.libcStartMainCtx pl :=
    Entails.trans hctx_sc (VerifiedLibraries.Musl.startCCtx_lsm pl)
  have hcode_lsm : ctx0 ⊢ CodeAtomLoaded VerifiedLibraries.Musl.libc_start_mainAtom pl :=
    Entails.trans hctx_lsm (VerifiedLibraries.Musl.libcStartMainCtx_code pl)
  have hctx_stage2_0 : ctx0 ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl :=
    Entails.trans hctx_lsm (VerifiedLibraries.Musl.libcStartMainCtx_stage2 pl)
  let E := ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr
  have hexec_dup :
      E ⊢ ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
        ptsToU32 rb.sp .discarded (BitVec.ofNat 32 inputs.argv.length) ∗
        ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
        E ∗ E := by
    have hdupE : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    refine Entails.trans hdupE (sepConj_mono ExecveStackLayout.valid_and_sp ?_)
    refine Entails.trans hdupE (sepConj_mono ExecveStackLayout.argc_ptsToU32 ?_)
    refine Entails.trans hdupE (sepConj_mono ExecveStackLayout.argv0_ptr_ptsTo ?_)
    exact hdupE
  -- Step 1: `_start` (`startAtom`)
  rw [startAtom_eq_musl]
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx0 ∗ regsOwn rb ∗
      ptsToU32 rb.sp .discarded (BitVec.ofNat 32 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
      StackBelow rb.sp cap ∗
      (E ∗ ptsTo phdrAddr .discarded phdrBytes ∗ FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full 0#64) ∗
      (E ∗ m.HeapCore physInit slotsInit ∗
        stdinStream inputs.stdin ∗ stdoutStream [] ∗
        stderrStream [] ∗ fsEntries .full (initFsState inputs).entries))
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hexec_dup))) ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨hv, hsp_init, hsp_al⟩ => ?_
  sym_steps 5
  rw [sp_and_neg16_eq_self hsp_al]
  have hcall_sc :
      pl.callTarget VerifiedLibraries.Musl.startAtom.id 0x18 (.sym "_start_c" false) =
        pl.atomAddr VerifiedLibraries.Musl.start_cAtom.id := by
    simp [LinkPlacement.callTarget, hpl.startup.ven_start_c, LinkPlacement.targetBase,
      hpl.startup.start_c_sym]
  sym_jump
  change Reaches onExit
    (pl.callTarget VerifiedLibraries.Musl.startAtom.id 0x18 (.sym "_start_c" false)) _ _
  rw [hcall_sc]
  -- Step 2: `_start_c` (`start_cAtom`)
  sym_steps 8
  have hcall_lsm :
      pl.callTarget VerifiedLibraries.Musl.start_cAtom.id 0x24 (.sym "__libc_start_main" false) =
        pl.atomAddr VerifiedLibraries.Musl.libc_start_mainAtom.id := by
    simp [LinkPlacement.callTarget, hpl.startup.ven_lsm, LinkPlacement.targetBase,
      hpl.startup.lsm_sym]
  sym_jump
  change Reaches onExit
    (pl.callTarget VerifiedLibraries.Musl.start_cAtom.id 0x24 (.sym "__libc_start_main" false)) _ _
  rw [hcall_lsm]
  -- Step 3: `__libc_start_main` (`libc_start_mainAtom`) + `frc_init_libc_sym_ok`
  have hargc_val :
      BitVec.zeroExtend 64 (BitVec.ofNat 32 inputs.argv.length) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_ofNat32_argc hv
  have henvp_val :
      VerifiedLibraries.Musl.libcStartEnvpPtr
        (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr rb.sp) =
        execveEnvpPtr rb.sp inputs :=
    VerifiedLibraries.Musl.libcStartEnvpPtr_eq_execveEnvpPtr hv
  have hcap32 : 32 ≤ cap := by omega
  have hcap_init_libc :
      (frcInitLibcSpec pl rb.sp inputs phdrAddr phnum entryAddr phdrBytes 0#64).stackNeed ≤
        cap - 32 := by
    change 448 ≤ cap - 32; omega
  have hargv_ptr_eq : execveArgvPtr rb.sp = rb.sp + 8#64 := rfl
  let ctx_lsm : SepProp := ctx0 ∗ E ∗ ptsTo phdrAddr .discarded phdrBytes
  haveI : SepPersistent ctx_lsm := by dsimp only [ctx_lsm, E]; infer_instance
  have hc0_lsm : ctx_lsm ⊢ ctx0 := sepConj_elim_left ctx0 _
  have hcode_lsm' : ctx_lsm ⊢ CodeAtomLoaded VerifiedLibraries.Musl.libc_start_mainAtom pl :=
    Entails.trans hc0_lsm hcode_lsm
  have hctx_lsm_E : ctx_lsm ⊢ E :=
    Entails.trans (sepConj_elim_right ctx0 _) (sepConj_elim_left E _)
  refine Reaches.mono_pre
    (P' := ctx_lsm ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      ptsToU64 (rb.sp + 8#64) .discarded (execveArgvStrBase inputs) ∗
      (FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full 0#64) ∗
      (m.HeapCore physInit slotsInit ∗
        stdinStream inputs.stdin ∗ stdoutStream [] ∗
        stderrStream [] ∗ fsEntries .full (initFsState inputs).entries))
    (by
      rw [← hargv_ptr_eq]
      dsimp only [ctx_lsm]
      sep_cancel) ?_
  have hx0_raw_eq :
      execveArgvPtr rb.sp +
        BitVec.signExtend 64 (BitVec.ofNat 32 inputs.argv.length) <<< 3 + 8#64 =
      execveEnvpPtr rb.sp inputs := by
    have htrunc :
        (BitVec.ofNat 64 inputs.argv.length).truncate 32 =
          BitVec.ofNat 32 inputs.argv.length := by
      rw [← hargc_val, truncate32_zeroExtend64]
    rw [← henvp_val, VerifiedLibraries.Musl.libcStartEnvpPtr, htrunc]
  have hinit_ok_base : AbiCallOk onExit (pl.symAddr "__init_libc") ctx_lsm
      (frcInitLibcSpec pl rb.sp inputs phdrAddr phnum entryAddr phdrBytes 0#64) :=
    AbiCallOk.mono_ctx (Entails.trans hc0_lsm hctx_init_libc)
      (frc_init_libc_sym_ok rb.sp inputs phdrAddr phnum entryAddr phdrBytes 0#64 hpl.initLibc)
  let rawEnvp :=
    execveArgvPtr rb.sp +
      BitVec.signExtend 64 (BitVec.ofNat 32 inputs.argv.length) <<< 3 + 8#64
  have hinit_ok_lin : AbiCallOk onExit (pl.symAddr "__init_libc") ctx_lsm
      { stackNeed := 448
        pre := fun rb_in =>
          ⌜rb_in.x0 = rawEnvp ∧ rb_in.x1 = execveArgvStrBase inputs⌝ ∗
          (FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full 0#64)
        post := fun _ _ =>
          VerifiedLibraries.Musl.ErrnoOwn ∗
          MallocngLibcAuxvCtx
            (pl.symAddr "__libc")
            (execveAuxvPtr rb.sp inputs)
            (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
            (execveRandomAddr inputs)
            inputs.init.auxv.randomBytes
            0#8 ∗
          FrcInitLibcGlobalsPost pl } := by
    intro rb_in cap_in hsp_in hle_in
    dsimp only
    have hperm_in :
        (ctx_lsm ∗ regsOwn rb_in ∗ StackBelow rb_in.sp cap_in ∗
          (⌜rb_in.x0 = rawEnvp ∧ rb_in.x1 = execveArgvStrBase inputs⌝ ∗
            (FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full 0#64))) ⊢
        (⌜rb_in.x0 = rawEnvp ∧ rb_in.x1 = execveArgvStrBase inputs⌝ ∗
          (ctx_lsm ∗ regsOwn rb_in ∗ StackBelow rb_in.sp cap_in ∗
            (FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full 0#64))) := by
      sep_perm
    refine Reaches.mono_pre hperm_in (Reaches.pure_left fun ⟨hx0_in, hx1_in⟩ => ?_)
    have hx0_envp : rb_in.x0 = execveEnvpPtr rb.sp inputs :=
      hx0_in.trans hx0_raw_eq
    have hctx_ep : ctx_lsm ⊢ E ∗ ptsTo phdrAddr .discarded phdrBytes :=
      sepConj_elim_right ctx0 _
    refine Reaches.conseq ?_ ?_ (hinit_ok_base rb_in cap_in hsp_in hle_in)
    · dsimp only [frcInitLibcSpec, E]
      rw [pers_dup ctx_lsm]
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right ctx_lsm hctx_ep)) ?_
      refine Entails.trans (by sep_cancel)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hx0_envp, hx1_in, hphnum_lt, hphdr_len, hphdr_bnd, hno_tls⟩ Entails.rfl))))
    · intro _
      apply sepConj_mono_right
      apply sepExists_mono; intro rb_out
      dsimp only [frcInitLibcSpec]
      sep_cancel
  have hcode_lsm_hoist :
      (ctx_lsm ∗ ptsToU64 (rb.sp + 8#64) .discarded (execveArgvStrBase inputs)) ⊢
        CodeAtomLoaded VerifiedLibraries.Musl.libc_start_mainAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode_lsm'
  have hven_il := hpl.startup.ven_init_libc
  sym_stack_alloc 32
  sym_steps
  sym_call hinit_ok_lin
  sym_steps 6
  sym_stack_free
  sym_step
  -- Step 4: Merge `MallocngLibcAuxvCtx` into persistent `ctx1`, form `m.Heap`, and hand off to `hstage2`
  let auxvCtx := MallocngLibcAuxvCtx
    (pl.symAddr "__libc")
    (execveAuxvPtr rb.sp inputs)
    (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
    (execveRandomAddr inputs)
    inputs.init.auxv.randomBytes
    0#8
  let ctx1 : SepProp := ctx_lsm ∗ auxvCtx
  haveI : SepPersistent ctx1 := by dsimp only [ctx1, auxvCtx]; infer_instance
  have hc0_1 : ctx1 ⊢ ctx0 := Entails.trans (sepConj_elim_left ctx_lsm auxvCtx) hc0_lsm
  have hctx1_E : ctx1 ⊢ E := Entails.trans (sepConj_elim_left ctx_lsm auxvCtx) hctx_lsm_E
  have hctx1_stage2 : ctx1 ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl :=
    Entails.trans hc0_1 hctx_stage2_0
  have hctx1_m : ctx1 ⊢ m.Ctx := by
    refine Entails.trans ?_
      (mkMallocngIface_ctx_of_loaded hpl.mallocng muslDeps
        (execveAuxvPtr rb.sp inputs)
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ)
    have hmdeps_eq : muslDeps.Ctx = FrcAllocDepsCtx pl :=
      frcAllocDepsIface_ctx onExit pl hpl.runtimeDeps
    rw [hmdeps_eq]
    have hdup0 : ctx0 ⊢ MallocngLoadedAtoms pl ∗ FrcAllocDepsCtx pl := by
      rw [pers_dup ctx0]
      exact sepConj_mono hctx_mal_atoms hctx_alloc
    dsimp only [ctx1, auxvCtx]
    refine Entails.trans (sepConj_mono_left auxvCtx (Entails.trans hc0_lsm hdup0)) ?_
    sep_perm
  have hctx1_full : ctx1 ⊢ ctx0 ∗ m.Ctx ∗ stdio.Ctx := by
    have hstdio_eq : stdio.Ctx = FrcStdioCtx pl := rfl
    rw [hstdio_eq]
    rw [pers_dup ctx1]
    refine sepConj_mono hc0_1 ?_
    rw [pers_dup ctx1]
    exact sepConj_mono hctx1_m (Entails.trans hc0_1 hctx_stdio)
  have hheap_join :
      (VerifiedLibraries.Musl.ErrnoOwn ∗ m.HeapCore physInit slotsInit) ⊢
        m.Heap physInit slotsInit := by
    rw [musl_errnoOwn_eq_muslRust, ← m.heap_eq_errno_sep physInit slotsInit]
    exact Entails.rfl
  refine Reaches.mono_pre
    (P' := ctx1 ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      (stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap physInit slotsInit) ∗
      stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
    (by
      dsimp only [ctx1, auxvCtx]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hheap_join))))))
      sep_cancel)
    ?_
  refine hstage2 hv hsp_init hsp_al hctx1_full hctx1_stage2 hctx1_E _ rfl ?_ rfl rfl
  simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64]
  exact hargc_val

/-- Shared `ElfRunsTo` shell: parses the ELF, unpacks `fullStateWorld` via `hworld_init`,
    initializes `mkMallocngIface`'s ghost heap with `(physBudget, 3998)`, and enters `_start`. -/
private theorem frc_subcmds_elfRunsTo_core
    (Pre : ProcessInputs → Prop)
    (Post : ProcessInputs → ProcessOutcome → Prop)
    (physBudget : Nat)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (hpre_valid : ∀ inputs, Pre inputs → inputs.Valid ∧ physBudget ≤ inputs.physMemAvail)
    (hphys_max : physBudget ≤ Mallocng.Pure.MAX_HEAP_PHYS_INIT)
    (hparse_ok : ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hworld_init : FrcWorldInitOk elfBytes LoadedCtx WritableInit)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hpl : FrcCSubcmdsWholeElfPlacement pl)
    (hentry_sym : entryAddr = pl.symAddr "_start")
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hloaded_driver : LoadedCtx ⊢ FrcCSubcmdsDriverLoadedCtx pl)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl)
    (hstage2 : ∀ (inputs : ProcessInputs) (sp : BitVec 64) (cap : Nat) (γ : GName),
      Pre inputs →
      0x5ff000 ≤ cap →
      let onExit := Post inputs
      let muslDeps := frcAllocDepsIface onExit pl hpl.runtimeDeps
      let m := mkMallocngIface hpl.mallocng muslDeps
        (execveAuxvPtr sp inputs)
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ
      let stdio := frcStdioIface onExit pl hpl.readWrite
      let E := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr
      let auxvCtx := MallocngLibcAuxvCtx
        (pl.symAddr "__libc")
        (execveAuxvPtr sp inputs)
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (execveRandomAddr inputs)
        inputs.init.auxv.randomBytes
        0#8
      let ctx1 := (LoadedCtx ∗ E ∗ ptsTo phdrAddr .discarded phdrBytes) ∗ auxvCtx
      inputs.Valid →
      sp = execveInitialSp inputs →
      sp.toNat % 16 = 0 →
      (ctx1 ⊢ LoadedCtx ∗ m.Ctx ∗ stdio.Ctx) →
      (ctx1 ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl) →
      (ctx1 ⊢ E) →
      ∀ (rb_s2 : MachineRegs),
        rb_s2.x0 = pl.symAddr "main" →
        rb_s2.x1 = BitVec.ofNat 64 inputs.argv.length →
        rb_s2.x2 = execveArgvPtr sp →
        rb_s2.sp = sp →
        Reaches onExit (pl.atomAddr VerifiedLibraries.Musl.libc_start_main_stage2Atom.id)
          (ctx1 ∗ regsOwn rb_s2 ∗ StackBelow rb_s2.sp cap ∗
            (stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap physBudget 3998) ∗
            stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
          (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes Pre Post (fun _ _ => False) Program.pureMem := by
  rcases hparse_ok with ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  refine elfRunsTo_of_loadState_reaches hparse hbrk (fun inputs h => (hpre_valid inputs h).1) ?_
  intro inputs s0 hpre hload
  obtain ⟨hv, hmem_avail⟩ := hpre_valid inputs hpre
  change physBudget ≤ inputs.init.physMemAvail at hmem_avail
  have hs0 := loadState_state_props hv hbrk hload
  have hcap_ge : 0x5ff000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hs0.2.2.2.2.2.2.1
  have hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat := by
    rw [hentry_sym]; exact hpl.start_ge_mmap_min
  obtain ⟨hbrk_min, hbrk_va⟩ := brk_bounds_of_wellFormed hwf hentry hentry_min hbrk
  let onExit : ProcessOutcome → Prop := Post inputs
  have hphys_split :
      physMem inputs.init.physMemAvail =
        (physMem physBudget ∗ physMem (inputs.init.physMemAvail - physBudget)) := by
    have hsum : inputs.init.physMemAvail =
        physBudget + (inputs.init.physMemAvail - physBudget) := by omega
    conv => lhs; rw [hsum]
    exact physMem_add physBudget (inputs.init.physMemAvail - physBudget)
  have hw := hworld_init hparse hentry hphdr hphent hphnum hbrk hv hload
  have hloaded_split :
      LoadedCtx ⊢ LoadedCtx ∗ ptsTo phdrAddr .discarded phdrBytes :=
    Entails.trans (by rw [← pers_dup LoadedCtx]; exact Entails.rfl)
      (sepConj_mono_right LoadedCtx hloaded_phdr)
  have hwritable_eq :
      WritableInit ⊢ FrcInitLibcGlobalsInit pl ∗ MallocngGlobalsInit pl := by
    rw [← frcInitLibcWritable_eq]
    exact hwritable
  apply Reaches.bupd_left (Entails.trans hw (bupd_mono
    (sepConj_mono hloaded_split
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ hwritable_eq)))))))
  let muslDeps := frcAllocDepsIface onExit pl hpl.runtimeDeps
  let auxvPtr := execveAuxvPtr s0.sp inputs
  let auxPairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hheap_bupd := mkMallocngIface_init_heapCore hpl.mallocng muslDeps auxvPtr auxPairs
    (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8
    img.brkStart physBudget 3998 hbrk_min hbrk_va hphys_max
  rw [hphys_split]
  let Frame_pre_heap : SepProp :=
    LoadedCtx ∗ ptsTo phdrAddr .discarded phdrBytes ∗
    regsOwn (initMachineRegs s0.sp) ∗
    ExecveStackLayout s0.sp inputs phdrAddr 56 phnum entryAddr ∗
    StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
    FrcInitLibcGlobalsInit pl ∗
    tpidrOwn .full 0#64 ∗
    stdinStream inputs.stdin ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries
  have hto_heap_bupd :
      ((LoadedCtx ∗ ptsTo phdrAddr .discarded phdrBytes) ∗
        regsOwn (initMachineRegs s0.sp) ∗
        ExecveStackLayout s0.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
        (FrcInitLibcGlobalsInit pl ∗ MallocngGlobalsInit pl) ∗
        tpidrOwn .full 0#64 ∗
        brkOwn img.brkStart img.brkStart ∗
        (physMem physBudget ∗ physMem (inputs.init.physMemAvail - physBudget)) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        vaSlots 3998 ∗
        sigAltStackOwn {} ∗
        stdinStream inputs.stdin ∗
        fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries) ⊢
      |==> ∃ₛ γ : GName,
        Frame_pre_heap ∗
        (mkMallocngIface hpl.mallocng muslDeps auxvPtr auxPairs
          (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ).HeapCore physBudget 3998 := by
    refine Entails.trans ?_
      (Entails.trans (sepConj_mono_right Frame_pre_heap hheap_bupd)
        (Entails.trans (bupd_frame_l Frame_pre_heap _)
          (bupd_mono (by rw [sepExists_sepConj_right]; exact Entails.rfl))))
    dsimp only [Frame_pre_heap]
    sep_cancel
  apply Reaches.bupd_left hto_heap_bupd
  refine Reaches.exists_left fun γ => ?_
  have hpc_eq : img.entry = pl.atomAddr startAtom.id := by
    rw [hentry, hentry_sym, hpl.start_sym]
  rw [hpc_eq]
  refine Reaches.mono_pre ?_
    (frc_subcmds_start_reaches (rb := initMachineRegs s0.sp) (entryAddr := entryAddr)
      hpl physBudget 3998 γ
      hloaded_driver hphdr_bnd.1 hphdr_len hphdr_bnd.2 hno_tls hcap_ge
      (hstage2 inputs s0.sp (s0.sp.toNat - execveStackBaseNat inputs) γ hpre hcap_ge))
  dsimp only [Frame_pre_heap, auxvPtr, auxPairs]
  sep_cancel

/-! ## 5. Turnkey Whole-Binary Multi-Subcommand Theorems -/

/-- Turnkey whole-binary `ElfRunsTo` theorem for any matched subcommand `subcmdName` in a C CLI
    linking `VerifiedLibraries.FrcCli` (`frc_subcmds.o`) + `VerifiedLibraries.Mallocng`. -/
public theorem frc_c_subcmds_stmt
    (subcmdName : List (BitVec 8))
    (maxIn maxOut memBase memPerByte mainStackNeed subcmdPhysNeed subcmdSlotsNeed : Nat)
    (Post : List (BitVec 8) → ProcessOutcome → Prop)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (hparse_ok : ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hworld_init : FrcWorldInitOk elfBytes LoadedCtx WritableInit)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hmain_call : ∀ (onExit : ProcessOutcome → Prop)
      (m : MallocngIface onExit pl),
      HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
      ∀ (stdio : FrcStdioIface onExit pl)
        (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64) (physInit slotsInit : Nat),
        AbiCallOk onExit (pl.symAddr "main")
          (LoadedCtx ∗ m.Ctx ∗ stdio.Ctx)
          (frcSubcmdsMainSpec m stdio mainStackNeed maxIn subcmdPhysNeed subcmdSlotsNeed
            subcmdName stdin argv1Ptr physInit slotsInit acceptPred rejectPred))
    (hpost_accept : ∀ stdin outBytes (out : ProcessOutcome),
      stdin.length ≤ maxIn →
      out.signal = none → out.exitCode = 0#64 → out.stdout = outBytes →
      acceptPred stdin outBytes → Post stdin out)
    (hpost_reject : ∀ stdin (out : ProcessOutcome),
      stdin.length ≤ maxIn →
      out.signal = none → out.exitCode = 1#64 → out.stdout = [] →
      rejectPred stdin → Post stdin out)
    (hpost_too_long : ∀ stdin (out : ProcessOutcome),
      maxIn < stdin.length →
      out.signal = none → out.exitCode = 2#64 → out.stdout = [] →
      Post stdin out)
    (hpl : FrcCSubcmdsWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCSubcmdsDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN := by decide)
    (hstack_need : mainStackNeed ≤ 0x500000 := by decide)
    (hphys_budget :
      Pure.readAllPhysReserve maxIn + subcmdPhysNeed ≤
        memBase + memPerByte * (maxIn + maxOut) := by decide)
    (hphys_max :
      memBase + memPerByte * (maxIn + maxOut) ≤ Mallocng.Pure.MAX_HEAP_PHYS_INIT := by decide)
    (hslots_budget :
      Pure.readAllSlotsReserve + subcmdSlotsNeed ≤ 3998 := by decide) :
    ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧ inputs.argv.drop 1 = [subcmdName] ∧
        memBase + memPerByte * (maxIn + maxOut) ≤ inputs.physMemAvail)
      (fun inputs => Post inputs.stdin)
      (fun _ _ => False)
      Program.pureMem := by
  let physBudget := memBase + memPerByte * (maxIn + maxOut)
  refine frc_subcmds_elfRunsTo_core
    (fun inputs => inputs.Valid ∧ inputs.argv.drop 1 = [subcmdName] ∧
      physBudget ≤ inputs.physMemAvail)
    (fun inputs => Post inputs.stdin)
    physBudget elfBytes pl phdrBytes LoadedCtx WritableInit
    (fun _ h => ⟨h.1, h.2.2⟩) hphys_max
    hparse_ok hworld_init hphdr_len hno_tls
    hpl hentry_sym hphdr_bnd hloaded_driver hloaded_phdr hwritable ?_
  intro inputs sp cap γ ⟨_, hdrop, _⟩ hcap_ge
  intro onExit muslDeps m stdio E auxvCtx ctx1
  intro hv hsp_init hsp_al hctx1_full hctx1_stage2 hctx1_E rb_s2 hx0_s2 hx1_s2 hx2_s2 hsp_s2
  obtain ⟨arg0, hargv_eq⟩ := argv_eq_two_of_drop1 hv hdrop
  obtain ⟨harg1_nul, harg1_len⟩ := arg1_no_nul_and_len hv hargv_eq
  obtain ⟨hargv_al, hargv_bnd⟩ := execveArgvPtr_align_and_bound hv hsp_init hsp_al
  have h1_lt : 1 < inputs.argv.length := by simp [hargv_eq]
  have hlen2 : inputs.argv.length = 2 := by rw [hargv_eq]; rfl
  let argv1Ptr := (execveArgvAddrs inputs)[1]'(by simp [h1_lt])
  have hctx1_argv1 : ctx1 ⊢
      ptsToU64 (execveArgvPtr sp + 8#64) .discarded argv1Ptr ∗
      ptsTo argv1Ptr .discarded (subcmdName ++ [0#8]) :=
    Entails.trans hctx1_E (execveStackLayout_argv1_extract hargv_eq h1_lt)
  let mainSp := frcSubcmdsMainSpec m stdio mainStackNeed maxIn subcmdPhysNeed subcmdSlotsNeed
    subcmdName inputs.stdin argv1Ptr physBudget 3998 acceptPred rejectPred
  haveI : SepPersistent ctx1 := by dsimp only [ctx1, E, auxvCtx]; infer_instance
  have hsp_s2_al : rb_s2.sp.toNat % 16 = 0 := by rw [hsp_s2]; exact hsp_al
  have hcap_s2 : 48 + max 48 mainSp.stackNeed ≤ cap := by
    change 48 + max 48 mainStackNeed ≤ cap
    omega
  have hmain_ok : AbiCallOk onExit rb_s2.x0 ctx1 mainSp := by
    rw [hx0_s2]
    exact AbiCallOk.mono_ctx hctx1_full
      (hmain_call onExit m
        (mkMallocngIface_hasBlockVaLimit hpl.mallocng muslDeps
          (execveAuxvPtr sp inputs)
          (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
          (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ)
        (Nat.le_refl 4960) stdio inputs.stdin argv1Ptr physBudget 3998)
  refine frc_subcmds_stage2_reaches mainSp
    (frcSubcmdsMainSpec_frameX30 m stdio mainStackNeed maxIn subcmdPhysNeed subcmdSlotsNeed
      subcmdName inputs.stdin argv1Ptr physBudget 3998 acceptPred rejectPred)
    (stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap physBudget 3998) emp
    (initFsState inputs).entries
    hpl.startup hctx1_stage2 hsp_s2_al hcap_s2 hmain_ok ?_ ?_
  · intro rb_call hcall_x0 hcall_x1
    have hx0_2 : rb_call.x0 = 2#64 := by
      rw [hcall_x0, hx1_s2, hlen2]; rfl
    dsimp only [mainSp, frcSubcmdsMainSpec]
    rw [hcall_x1, hx2_s2]
    refine Entails.trans (sepConj_mono_left _ hctx1_argv1) ?_
    refine Entails.trans ?_
      (sepConj_mono_left emp
        (pure_sepConj_intro_left
          ⟨hx0_2, hargv_al, hargv_bnd, harg1_nul, harg1_len, hmax_in, hphys_budget, hslots_budget⟩
          Entails.rfl))
    sep_cancel
  · intro _ rb_main _
    dsimp only [mainSp, frcSubcmdsMainSpec]
    rw [sepConj_emp]
    refine sepOr_elim ?_ (sepOr_elim ?_ ?_)
    · refine pure_sepConj_elim_left fun ⟨hrc0, hlen⟩ => ?_
      refine sepExists_elim fun outBytes => ?_
      refine pure_sepConj_elim_left fun hacc => ?_
      refine Entails.trans ?_ (sepExists_intro _ outBytes)
      refine pure_sepConj_intro_left (fun fs _ => ?_) Entails.rfl
      rw [hrc0]
      exact hpost_accept inputs.stdin outBytes _ hlen rfl rfl rfl hacc
    · refine pure_sepConj_elim_left fun ⟨hrc1, hlen, hrej⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ [])
      refine pure_sepConj_intro_left (fun fs _ => ?_) Entails.rfl
      rw [hrc1]
      exact hpost_reject inputs.stdin _ hlen rfl rfl rfl hrej
    · refine pure_sepConj_elim_left fun ⟨hrc2, hgt⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ [])
      refine pure_sepConj_intro_left (fun fs _ => ?_) Entails.rfl
      rw [hrc2]
      exact hpost_too_long inputs.stdin _ hgt rfl rfl rfl

/-- Turnkey whole-binary decode-mode corollary of `frc_c_subcmds_stmt` for any
    `S : Specs.Codec.CodecSpec α` and subcommand name `subcmdName` (definitionally equal to
    `S.DecodeStmt elfBytes` when `subcmdName = Specs.Codec.Mode.decode.arg`). -/
public theorem frc_c_subcmds_decode_stmt {α : Type}
    (S : Specs.Codec.CodecSpec α)
    (subcmdName : List (BitVec 8))
    (mainStackNeed subcmdPhysNeed subcmdSlotsNeed : Nat)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    {acceptPred : List (BitVec 8) → List (BitVec 8) → Prop}
    {rejectPred : List (BitVec 8) → Prop}
    (hcovers : S.Covers)
    (hparse_ok : ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hworld_init : FrcWorldInitOk elfBytes LoadedCtx WritableInit)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hmain_call : ∀ (onExit : ProcessOutcome → Prop)
      (m : MallocngIface onExit pl),
      HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
      ∀ (stdio : FrcStdioIface onExit pl)
        (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64) (physInit slotsInit : Nat),
        AbiCallOk onExit (pl.symAddr "main")
          (LoadedCtx ∗ m.Ctx ∗ stdio.Ctx)
          (frcSubcmdsMainSpec m stdio mainStackNeed S.budget.maxIn subcmdPhysNeed subcmdSlotsNeed
            subcmdName stdin argv1Ptr physInit slotsInit acceptPred rejectPred))
    (hpl : FrcCSubcmdsWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCSubcmdsDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hmax_in : S.budget.maxIn ≤ Pure.MAX_FRC_IN := by decide)
    (hstack_need : mainStackNeed ≤ 0x500000 := by decide)
    (hphys_budget :
      Pure.readAllPhysReserve S.budget.maxIn + subcmdPhysNeed ≤
        S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) := by decide)
    (hslots_budget :
      Pure.readAllSlotsReserve + subcmdSlotsNeed ≤ 3998 := by decide)
    (hdec_acc : ∀ stdin outBytes,
      stdin.length ≤ S.budget.maxIn →
      acceptPred stdin outBytes → FrcDecodeAccept S stdin outBytes := by
        intro _ _ _ h; exact h)
    (hdec_rej : ∀ stdin,
      stdin.length ≤ S.budget.maxIn →
      rejectPred stdin → FrcDecodeReject S stdin := by
        intro _ _ h; exact h) :
    S.Covers ∧
    ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧ inputs.argv.drop 1 = [subcmdName] ∧ S.budget.MemOk inputs)
      (fun inputs => S.DecodePost inputs.stdin)
      (fun _ _ => False)
      Program.pureMem := by
  have hphys_le_2p34 :
      S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) ≤ 2 ^ 34 :=
    hcovers.2.2.2.2.2
  have hmax_heap : Mallocng.Pure.MAX_HEAP_PHYS_INIT = 120 * 2 ^ 30 := rfl
  have hphys_max :
      S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) ≤
        Mallocng.Pure.MAX_HEAP_PHYS_INIT := by omega
  refine ⟨hcovers, ?_⟩
  exact frc_c_subcmds_stmt subcmdName
    S.budget.maxIn S.budget.maxOut S.budget.memBase S.budget.memPerByte
    mainStackNeed subcmdPhysNeed subcmdSlotsNeed
    S.DecodePost acceptPred rejectPred
    elfBytes pl phdrBytes LoadedCtx WritableInit
    hparse_ok hworld_init hphdr_len hno_tls hmain_call
    (fun stdin outBytes out hlen hsig hrc hout hacc => by
      obtain ⟨hd1, hd2⟩ := hdec_acc stdin outBytes hlen hacc
      refine ⟨hsig, Or.inl ⟨hrc, ?_⟩⟩
      rw [hout]
      exact ⟨hd1, hd2⟩)
    (fun stdin out hlen hsig hrc _ hrej =>
      ⟨hsig, Or.inr (Or.inl ⟨hrc, hdec_rej stdin hlen hrej⟩)⟩)
    (fun stdin out hgt hsig hrc _ =>
      ⟨hsig, Or.inr (Or.inr ⟨hrc, hgt⟩)⟩)
    hpl hentry_sym hphdr_bnd hloaded_driver hloaded_phdr hwritable
    hmax_in hstack_need hphys_budget hphys_max hslots_budget

/-- Turnkey whole-binary usage-exit (`64#64`, empty `stdout`) theorem for any multi-subcommand C CLI
    linking `VerifiedLibraries.FrcCli` (`frc_subcmds.o`) + `VerifiedLibraries.Mallocng`: holds for
    every valid invocation with `inputs.argv.length ≠ 2` or `inputs.argv.drop 1 = [arg1]` satisfying
    `usageArg1 arg1`, without requiring any physical-memory budget. -/
public theorem frc_c_subcmds_usage_stmt
    (usageArg1 : List (BitVec 8) → Prop)
    (mainStackNeed : Nat)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (hparse_ok : ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hworld_init : FrcWorldInitOk elfBytes LoadedCtx WritableInit)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hmain_call : ∀ (onExit : ProcessOutcome → Prop)
      (m : MallocngIface onExit pl),
      HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
      ∀ (stdio : FrcStdioIface onExit pl),
        AbiCallOk onExit (pl.symAddr "main")
          (LoadedCtx ∗ m.Ctx ∗ stdio.Ctx)
          (frcSubcmdsMainUsageSpec mainStackNeed usageArg1))
    (hpl : FrcCSubcmdsWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCSubcmdsDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hstack_need : mainStackNeed ≤ 0x500000 := by decide) :
    ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧
        (inputs.argv.length ≠ 2 ∨ ∃ arg1, inputs.argv.drop 1 = [arg1] ∧ usageArg1 arg1))
      (fun _ out => out.signal = none ∧ out.exitCode = 64#64 ∧ out.stdout = [])
      (fun _ _ => False)
      Program.pureMem := by
  refine frc_subcmds_elfRunsTo_core
    (fun inputs => inputs.Valid ∧
      (inputs.argv.length ≠ 2 ∨ ∃ arg1, inputs.argv.drop 1 = [arg1] ∧ usageArg1 arg1))
    (fun _ out => out.signal = none ∧ out.exitCode = 64#64 ∧ out.stdout = [])
    0 elfBytes pl phdrBytes LoadedCtx WritableInit
    (fun _ h => ⟨h.1, Nat.zero_le _⟩) (Nat.zero_le _)
    hparse_ok hworld_init hphdr_len hno_tls
    hpl hentry_sym hphdr_bnd hloaded_driver hloaded_phdr hwritable ?_
  intro inputs sp cap γ ⟨_, husage⟩ hcap_ge
  intro onExit muslDeps m stdio E auxvCtx ctx1
  intro hv hsp_init hsp_al hctx1_full hctx1_stage2 hctx1_E rb_s2 hx0_s2 hx1_s2 hx2_s2 hsp_s2
  let mainSp := frcSubcmdsMainUsageSpec mainStackNeed usageArg1
  haveI : SepPersistent ctx1 := by dsimp only [ctx1, E, auxvCtx]; infer_instance
  have hsp_s2_al : rb_s2.sp.toNat % 16 = 0 := by rw [hsp_s2]; exact hsp_al
  have hcap_s2 : 48 + max 48 mainSp.stackNeed ≤ cap := by
    change 48 + max 48 mainStackNeed ≤ cap
    omega
  have hmain_ok : AbiCallOk onExit rb_s2.x0 ctx1 mainSp := by
    rw [hx0_s2]
    exact AbiCallOk.mono_ctx hctx1_full
      (hmain_call onExit m
        (mkMallocngIface_hasBlockVaLimit hpl.mallocng muslDeps
          (execveAuxvPtr sp inputs)
          (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
          (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ)
        (Nat.le_refl 4960) stdio)
  refine frc_subcmds_stage2_reaches mainSp
    (frcSubcmdsMainUsageSpec_frameX30 mainStackNeed usageArg1)
    (stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap 0 3998)
    (stdinStream inputs.stdin ∗ m.Heap 0 3998)
    (initFsState inputs).entries
    hpl.startup hctx1_stage2 hsp_s2_al hcap_s2 hmain_ok ?_ ?_
  · intro rb_call hcall_x0 hcall_x1
    dsimp only [mainSp, frcSubcmdsMainUsageSpec]
    rcases husage with hne | ⟨arg1, hdrop, hu_arg1⟩
    · have hne32 : rb_call.x0.truncate 32 ≠ 2#32 := by
        rw [hcall_x0, hx1_s2]
        exact argc_trunc32_ne_two hv hne
      have hpure : (emp : SepProp) ⊢ ⌜rb_call.x0.truncate 32 ≠ 2#32⌝ :=
        pure_sepConj_intro_left hne32 Entails.rfl |> (Entails.trans · (sepConj_elim_left _ _))
      refine Entails.trans ?_
        (sepConj_mono_left _ (sepConj_mono_right _ (sepOr_intro_left _ _)))
      refine Entails.trans ?_
        (sepConj_mono_left _ (sepConj_mono_right (stdoutStream []) hpure))
      sep_cancel
    · obtain ⟨arg0, hargv_eq⟩ := argv_eq_two_of_drop1 hv hdrop
      obtain ⟨harg1_nul, harg1_len⟩ := arg1_no_nul_and_len hv hargv_eq
      obtain ⟨hargv_al, hargv_bnd⟩ := execveArgvPtr_align_and_bound hv hsp_init hsp_al
      have h1_lt : 1 < inputs.argv.length := by simp [hargv_eq]
      have hlen2 : inputs.argv.length = 2 := by rw [hargv_eq]; rfl
      let argv1Ptr := (execveArgvAddrs inputs)[1]'(by simp [h1_lt])
      have hctx1_argv1 : ctx1 ⊢
          ptsToU64 (execveArgvPtr sp + 8#64) .discarded argv1Ptr ∗
          ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) :=
        Entails.trans hctx1_E (execveStackLayout_argv1_extract hargv_eq h1_lt)
      have hx0_2 : rb_call.x0 = 2#64 := by
        rw [hcall_x0, hx1_s2, hlen2]; rfl
      rw [hcall_x1, hx2_s2]
      refine Entails.trans (sepConj_mono_left _ hctx1_argv1) ?_
      refine Entails.trans ?_
        (sepConj_mono_left _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
      refine Entails.trans ?_
        (sepConj_mono_left _ (sepConj_mono_right _ (sepExists_intro _ argv1Ptr)))
      refine Entails.trans ?_
        (sepConj_mono_left _ (sepConj_mono_right _ (sepExists_intro _ arg1)))
      refine Entails.trans ?_
        (sepConj_mono_left _
          (sepConj_mono_right _
            (pure_sepConj_intro_left
              ⟨hx0_2, hargv_al, hargv_bnd, harg1_nul, harg1_len, hu_arg1⟩ Entails.rfl)))
      sep_cancel
  · intro _ rb_main _
    dsimp only [mainSp, frcSubcmdsMainUsageSpec]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine pure_sepConj_elim_left fun hrc64 => ?_
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left (fun fs _ => ?_) Entails.rfl
    rw [hrc64]
    exact ⟨rfl, rfl, rfl⟩

end VerifiedLibraries.FrcCli
