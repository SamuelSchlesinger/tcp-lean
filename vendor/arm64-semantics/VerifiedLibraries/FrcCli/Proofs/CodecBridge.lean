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
public import VerifiedLibraries.FrcCli.Proofs.Main

/-!
# Whole-Binary `CodecSpec` Bridge (`VerifiedLibraries.FrcCli.Proofs.CodecBridge`)

Composes:
1. Static ELF lower-memory carving (`elab_static_carve`'s `<stem>_parse_ok` and `<stem>_world_init`),
2. `VerifiedLibraries.Mallocng.mkMallocngIface_init_heapCore` ghost-heap initialization over
   `brkOwn`, `physMem`, and `vaSlots`,
3. Musl CRT startup (`_start` → `_start_c` → `__libc_start_main` → `frc_init_libc_sym_ok` →
   `libc_start_main_stage2` → `__libc_start_init` → `main` → `exit` → `_Exit`), and
4. `frc_c_main_decode_ok` / `frc_c_main_encode_ok` parameterized over any `FrcCCodecIface`,

yielding turnkey whole-binary theorems `frc_c_decode_stmt`, `frc_c_encode_stmt`, and
`frc_c_codec_stmt` establishing `Specs.Codec.CodecSpec.{DecodeStmt, EncodeStmt, CodecStmt}`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.Process
open VerifiedLibraries.Mallocng

/-! ## 1. Whole-Binary Placement & Extracted Context/Writable Bundles -/

/-- Alias for allocator-dependency leaf placement (`FrcAllocDepsPlacement`). -/
abbrev FrcRuntimeDepsPlacement (pl : LinkPlacement) : Prop :=
  FrcAllocDepsPlacement pl

/-- Alias for standard-stream `read`/`write` placement (`FrcStdioPlacement`). -/
abbrev FrcReadWritePlacement (pl : LinkPlacement) : Prop :=
  FrcStdioPlacement pl

/-- Combined static placement side conditions across musl CRT startup/exit, `__init_libc`,
    allocator runtime leaves, `read`/`write`, `mallocng`, and `FrcCli` `main`. Every field defaults
    to `{}` or `by decide`, so concrete linked ELF placements instantiate `{}` directly. -/
structure FrcCWholeElfPlacement (pl : LinkPlacement) : Prop where
  startup : VerifiedLibraries.Musl.MuslStartupPlacement pl := by exact {}
  initLibc : FrcInitLibcPlacement pl := by exact {}
  runtimeDeps : FrcRuntimeDepsPlacement pl := by exact {}
  readWrite : FrcReadWritePlacement pl := by exact {}
  mallocng : VerifiedLibraries.Mallocng.MallocngPlacement pl := by constructor <;> decide
  main : FrcMainPlacement pl := by exact {}
  start_sym : pl.symAddr "_start" = pl.atomAddr startAtom.id := by decide
  start_ge_mmap_min : MMAP_MIN_ADDR ≤ (pl.symAddr "_start").toNat := by decide

/-- CRT `__libc_exit_fini` context expressed over `VerifiedLibraries.FrcCli` atom constants so
    `extract_loaded_ctx` indexes identical constant keys. -/
def FrcExitFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true)

/-- CRT `exit` context expressed over `VerifiedLibraries.FrcCli` atom constants. -/
def FrcExitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  FrcExitFiniCtx pl

/-- CRT `__libc_start_init` context expressed over `VerifiedLibraries.FrcCli` atom constants. -/
def FrcStartInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_initAtom pl ∗
  CodeAtomLoaded initAtom pl ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  GotSlotFrozen pl (.sym "__init_array_start" true)

/-- CRT `libc_start_main_stage2` context expressed over `VerifiedLibraries.FrcCli` atom constants. -/
def FrcStage2Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  FrcStartInitCtx pl ∗
  FrcExitCtx pl

/-- CRT `__libc_start_main` context expressed over `VerifiedLibraries.FrcCli` atom constants. -/
def FrcLsmCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_mainAtom pl ∗
  FrcStage2Ctx pl

/-- CRT `_start_c` context expressed over `VerifiedLibraries.FrcCli` atom constants. -/
def FrcStartCCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  FrcLsmCtx pl

/-- CRT `_start` context expressed over `VerifiedLibraries.FrcCli` atom constants (definitionally
    equal to `VerifiedLibraries.Musl.muslStartCtx pl`). -/
def FrcStartCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded startAtom pl ∗
  FrcStartCCtx pl

theorem frcStartCtx_eq_musl (pl : LinkPlacement) :
    FrcStartCtx pl = VerifiedLibraries.Musl.muslStartCtx pl := rfl

instance instSepPersistentFrcStartCtx (pl : LinkPlacement) :
    SepPersistent (FrcStartCtx pl) := by
  rw [frcStartCtx_eq_musl]
  infer_instance

/-- Persistent loaded code, `.rodata`, and GOT context for the entire `FrcCli` + `Mallocng` + musl
    driver runtime (projected from `<stem>LoadedCtx` in 1 line via `by extract_loaded_ctx`). -/
def FrcCDriverLoadedCtx (pl : LinkPlacement) : SepProp :=
  FrcStartCtx pl ∗
  FrcInitLibcCtx pl ∗
  FrcAllocDepsCtx pl ∗
  FrcStdioCtx pl ∗
  VerifiedLibraries.Mallocng.MallocngLoadedAtoms pl ∗
  FrcMainCtx pl

instance instSepPersistentFrcCDriverLoadedCtx (pl : LinkPlacement) :
    SepPersistent (FrcCDriverLoadedCtx pl) := by
  unfold FrcCDriverLoadedCtx
  infer_instance

/-- Initial writable `.data`/`.bss` globals for `__init_libc` expressed over `VerifiedLibraries.FrcCli`
    atom constants so `extract_writable_init` matches constant keys directly. -/
def FrcInitLibcWritable (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗
  BssDataAtomInit environAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗
  BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit progname_fullAtom pl ∗
  BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit libcAtom pl ∗
  BssDataAtomInit main_tlsAtom pl ∗
  BssDataAtomInit builtin_tlsAtom pl

theorem frcInitLibcWritable_eq (pl : LinkPlacement) :
    FrcInitLibcWritable pl = FrcInitLibcGlobalsInit pl := rfl

/-- Initial writable `.data`/`.bss` globals for the `FrcCli` + `Mallocng` driver runtime at `execve`
    entry (projected from `<stem>WritableInit` in 1 line via `by extract_writable_init`). -/
def FrcCDriverWritableInit (pl : LinkPlacement) : SepProp :=
  FrcInitLibcWritable pl ∗
  VerifiedLibraries.Mallocng.MallocngGlobalsInit pl

/-- Exact type of `elab_static_carve`'s generated `<stem>_world_init` theorem. -/
abbrev FrcWorldInitOk (elfBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) : Prop :=
  ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat},
    ElfImage.parse elfBytes = .ok img →
    img.entry = entry →
    img.phdrVaddr = phdrVaddr →
    img.phent = 56 →
    img.phnum = ePhnum →
    img.brkStart.toNat ≤ STACK_BASE_MIN →
    inputs.Valid →
    img.loadState inputs = .ok s0 →
    fullStateWorld s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigAltStackOwn {} ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries)

/-- Construct `FrcWorldInitOk` from `<stem>_carve_static` when desired. -/
theorem frcWorldInit_of_carve {elfBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp}
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit)) :
    FrcWorldInitOk elfBytes LoadedCtx WritableInit :=
  fun hparse hentry hphdr hphent hphnum hbrk hvalid hload =>
    world_init_of_carve_static (fun hp hl => hcarve hp hl)
      hparse hentry hphdr hphent hphnum hbrk hvalid hload

/-- Canonical decode-mode acceptance predicate matching `Specs.Codec.CodecSpec.DecodePost`. -/
abbrev FrcDecodeAccept {α : Type} (S : Specs.Codec.CodecSpec α)
    (stdin outBytes : List (BitVec 8)) : Prop :=
  S.DecodesTo stdin outBytes ∧ (S.deterministic = true → S.Unambiguous stdin outBytes)

/-- Canonical decode-mode rejection predicate matching `Specs.Codec.CodecSpec.DecodePost`. -/
abbrev FrcDecodeReject {α : Type} (S : Specs.Codec.CodecSpec α)
    (stdin : List (BitVec 8)) : Prop :=
  ¬ ∃ v, S.Encodes v stdin ∧ S.decodeLimit v stdin ∧ (S.dump v).length ≤ S.budget.maxOut

/-- Canonical encode-mode acceptance predicate matching `Specs.Codec.CodecSpec.EncodePost`. -/
abbrev FrcEncodeAccept {α : Type} (S : Specs.Codec.CodecSpec α)
    (stdin outBytes : List (BitVec 8)) : Prop :=
  S.Unambiguous outBytes stdin ∧
    ((∃ v w, S.dump v = stdin ∧ S.Encodes v w ∧ S.decodeLimit v w) →
      ∃ v, S.Encodes v outBytes ∧ S.decodeLimit v outBytes)

/-- Canonical encode-mode rejection predicate matching `Specs.Codec.CodecSpec.EncodePost`. -/
abbrev FrcEncodeReject {α : Type} (S : Specs.Codec.CodecSpec α)
    (stdin : List (BitVec 8)) : Prop :=
  ¬ (S.encodeLimit stdin ∧
      ∃ v w, S.dump v = stdin ∧ S.Encodes v w ∧
             S.decodeLimit v w ∧ w.length ≤ S.budget.maxOut)

/-! ## 2. `ExecveStackLayout` Argument Extraction & Stack/Heap Bounds -/

private theorem cliModeArgv_eq_two {mode : Specs.Codec.Mode} {inputs : ProcessInputs}
    (hv : inputs.Valid) (hmode : Specs.Codec.CliModeArgv mode inputs) :
    ∃ arg0, inputs.argv = [arg0, mode.arg] := by
  cases hargv : inputs.argv with
  | nil =>
    exact absurd hargv hv.1.argc_pos
  | cons arg0 rest =>
    unfold Specs.Codec.CliModeArgv at hmode
    rw [hargv, List.drop_succ_cons, List.drop_zero] at hmode
    exact ⟨arg0, by rw [hmode]⟩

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

private theorem frc_stage2_stack_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (hpl_m : MallocngPlacement pl)
    (muslDeps : VerifiedLibraries.MuslRust.MuslAllocVmaDepsIface onExit pl)
    (hpl_io : FrcStdioPlacement pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (γ : GName)
    (codec : FrcCCodecIface onExit pl maxIn maxOut) :
    let m := mkMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 0#8 γ
    let stdio := frcStdioIface onExit pl hpl_io
    max (32 + 448) (48 + max 48 (frcMainStackNeed m stdio codec)) ≤ 0x5ff000 := by
  intro m stdio
  have hc := codec.codecStackNeed_le
  have hm_mal : m.mallocStackNeed = 4880 := rfl
  have hm_real : m.reallocStackNeed = 4960 := rfl
  have hm_free : m.freeStackNeed = 1680 := rfl
  have hio_r : stdio.readStackNeed = 48 := rfl
  have hio_w : stdio.writeStackNeed = 48 := rfl
  dsimp only [frcMainStackNeed, frcMainSubStackNeed, frcReadAllStackNeed]
  rw [hm_mal, hm_real, hm_free, hio_r, hio_w]
  simp only [Nat.max_def]
  repeat (split <;> try omega)

/-! ## 3. CRT `_start` → `__init_libc` → `main` → `exit` Execution Bridge -/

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

/-- `libc_start_main_stage2Atom` handoff specialized to `frcMainModeSpec`, unpacking the
    postcondition disjunction and existential `outBytes` before calling `exit`. -/
private theorem frc_stage2_reaches {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (entries : FsPath → Option FsEntry)
    {post : BitVec 64 → SepProp}
    (hpl : VerifiedLibraries.Musl.MuslStartupPlacement pl)
    (hctx_stage2 : ctx ⊢ VerifiedLibraries.Musl.libcStartMainStage2Ctx pl)
    (hctx_argv1 : ctx ⊢
      ptsToU64 (rb.x2 + 8#64) .discarded argv1Ptr ∗
      ptsTo argv1Ptr .discarded (arg1 ++ [0#8]))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 48 + max 48 (frcMainStackNeed m stdio codec) ≤ cap)
    (hargc : BitVec.zeroExtend 64 (rb.x1.truncate 32) = 2#64)
    (hargv_al : rb.x2.toNat % 8 = 0)
    (hargv_bnd : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys : Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit)
    (hslots : Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (hmain : AbiCallOk onExit rb.x0 ctx
      (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit acceptPred rejectPred))
    (haccept : ∀ outBytes fs, stdin.length ≤ maxIn → acceptPred stdin outBytes → fs.entries = entries →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := [], fs := fs })
    (hreject : ∀ fs, stdin.length ≤ maxIn → rejectPred stdin → fs.entries = entries →
      onExit { exitCode := 1#64, signal := none, stdout := [], stderr := [], fs := fs })
    (htoo_long : ∀ fs, maxIn < stdin.length → fs.entries = entries →
      onExit { exitCode := 2#64, signal := none, stdout := [], stderr := [], fs := fs }) :
    Reaches onExit (pl.atomAddr VerifiedLibraries.Musl.libc_start_main_stage2Atom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        stdinStream stdin ∗ stdoutStream [] ∗ m.Heap physInit slotsInit ∗
        stderrStream [] ∗ fsEntries .full entries)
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
  have hcap_main :
      (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
        acceptPred rejectPred).stackNeed ≤ cap - 48 := by
    change frcMainStackNeed m stdio codec ≤ cap - 48; omega
  sym_stack_alloc 48
  sym_steps
  sym_call (VerifiedLibraries.Musl.libc_start_init_sym_ok
    hpl.start_init_sym hpl.init_sym hpl.ndef_init hpl.ven_init hpl.empty_init_array)
  sym_steps 3
  simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64]
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := sp_sub48_aligned hsp hsp_bound
  let mainSp := frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
    acceptPred rejectPred
  let R_tail : SepProp := stderrStream [] ∗ fsEntries .full entries
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
      ((ptsToU64 (rb.x2 + 8#64) .discarded argv1Ptr ∗
        ptsTo argv1Ptr .discarded (arg1 ++ [0#8])) ∗
        stdinStream stdin ∗ stdoutStream [] ∗ m.Heap physInit slotsInit ∗
        stderrStream [] ∗ fsEntries .full entries))
    (by
      rw [pers_dup ctx]
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right ctx hctx_argv1)) ?_
      sep_cancel)
    ?_
  refine step_atom_blr_frameX30_conseq
    (atom := VerifiedLibraries.Musl.libc_start_main_stage2Atom) (off := 0x2c)
    (rn := .gpr 21#5) (entry := rb.x0) (R := R_tail)
    (postS := fun rb_main => mainSp.post rb rb_main ∗ R_tail)
    (frcMainModeSpec_frameX30 m stdio codec arg1 stdin argv1Ptr physInit slotsInit
      acceptPred rejectPred)
    hcode_stage2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl hsp48 hcap_main
    (by
      dsimp only [mainSp, frcMainModeSpec, R_tail]
      refine Entails.trans ?_
        (sepConj_mono_left _
          (pure_sepConj_intro_left
            ⟨hargc, hargv_al, hargv_bnd, hmax_in, hphys, hslots⟩ Entails.rfl))
      sep_cancel)
    (fun rb_main _ => Entails.rfl)
    hmain fun rb_main hcs_main => ?_
  have hsp_main : rb_main.sp.toNat % 16 = 0 := by
    rw [hcs_main.sp_eq]; exact hsp48
  dsimp only [mainSp, frcMainModeSpec, R_tail]
  have hdist :
      (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
        (((⌜(rb_main.x0.truncate 32).signExtend 64 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
            ∃ₛ outBytes, ⌜acceptPred stdin outBytes⌝ ∗ stdoutStream outBytes) ∨ₛ
          (⌜(rb_main.x0.truncate 32).signExtend 64 = 1#64 ∧ stdin.length ≤ maxIn ∧ rejectPred stdin⌝ ∗
            stdoutStream []) ∨ₛ
          (⌜(rb_main.x0.truncate 32).signExtend 64 = 2#64 ∧ maxIn < stdin.length⌝ ∗
            stdoutStream [])) ∗
          (stderrStream [] ∗ fsEntries .full entries))) ⊢
      ((∃ₛ outBytes,
          ⌜(rb_main.x0.truncate 32).signExtend 64 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
          ⌜acceptPred stdin outBytes⌝ ∗
          ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
          stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries .full entries) ∨ₛ
        (⌜(rb_main.x0.truncate 32).signExtend 64 = 1#64 ∧ stdin.length ≤ maxIn ∧ rejectPred stdin⌝ ∗
          ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries) ∨ₛ
        (⌜(rb_main.x0.truncate 32).signExtend 64 = 2#64 ∧ maxIn < stdin.length⌝ ∗
          ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries)) := by
    simp only [sepOr_sepConj_right, sepOr_sepConj_left,
      sepExists_sepConj_right, sepExists_sepConj_left]
    refine sepOr_elim (Entails.trans ?_ (sepOr_intro_left _ _))
      (Entails.trans ?_ (sepOr_intro_right _ _))
    · apply sepExists_mono; intro outBytes
      sep_perm
    · refine sepOr_elim (Entails.trans ?_ (sepOr_intro_left _ _))
        (Entails.trans ?_ (sepOr_intro_right _ _))
      · sep_perm
      · sep_perm
  refine Reaches.mono_pre hdist (Reaches.or_left ?_ (Reaches.or_left ?_ ?_))
  · refine Reaches.exists_left fun outBytes => ?_
    refine Reaches.pure_left fun ⟨hrc0, hlen⟩ => ?_
    refine Reaches.pure_left fun hacc => ?_
    have hcap_exit : (VerifiedLibraries.Musl.exitSpec onExit outBytes [] .full entries).stackNeed ≤
        cap - 48 := by
      change 48 ≤ cap - 48; omega
    have hexit : ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                 signal := none, stdout := outBytes, stderr := [], fs := fs } := by
      intro fs hfs
      rw [hrc0]
      exact haccept outBytes fs hlen hacc hfs
    sym_call (VerifiedLibraries.Musl.exit_sym_ok outBytes [] .full entries
      hpl.exit_sym hpl.funcs_sym hpl.ndef_funcs hpl.ven_funcs
      hpl.exit_fini_sym hpl.ndef_exit_fini hpl.ven_exit_fini
      hpl.fini_sym hpl.ndef_fini hpl.ven_fini hpl.empty_fini_array
      hpl.stdio_sym hpl.ndef_stdio hpl.ven_stdio
      hpl.under_exit_sym hpl.ven_under_exit)
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
    exact Reaches.pure_left False.elim
  · refine Reaches.pure_left fun ⟨hrc1, hlen, hrej⟩ => ?_
    have hcap_exit : (VerifiedLibraries.Musl.exitSpec onExit [] [] .full entries).stackNeed ≤
        cap - 48 := by
      change 48 ≤ cap - 48; omega
    have hexit : ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                 signal := none, stdout := [], stderr := [], fs := fs } := by
      intro fs hfs
      rw [hrc1]
      exact hreject fs hlen hrej hfs
    sym_call (VerifiedLibraries.Musl.exit_sym_ok [] [] .full entries
      hpl.exit_sym hpl.funcs_sym hpl.ndef_funcs hpl.ven_funcs
      hpl.exit_fini_sym hpl.ndef_exit_fini hpl.ven_exit_fini
      hpl.fini_sym hpl.ndef_fini hpl.ven_fini hpl.empty_fini_array
      hpl.stdio_sym hpl.ndef_stdio hpl.ven_stdio
      hpl.under_exit_sym hpl.ven_under_exit)
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
    exact Reaches.pure_left False.elim
  · refine Reaches.pure_left fun ⟨hrc2, hgt⟩ => ?_
    have hcap_exit : (VerifiedLibraries.Musl.exitSpec onExit [] [] .full entries).stackNeed ≤
        cap - 48 := by
      change 48 ≤ cap - 48; omega
    have hexit : ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                 signal := none, stdout := [], stderr := [], fs := fs } := by
      intro fs hfs
      rw [hrc2]
      exact htoo_long fs hgt hfs
    sym_call (VerifiedLibraries.Musl.exit_sym_ok [] [] .full entries
      hpl.exit_sym hpl.funcs_sym hpl.ndef_funcs hpl.ven_funcs
      hpl.exit_fini_sym hpl.ndef_exit_fini hpl.ven_exit_fini
      hpl.fini_sym hpl.ndef_fini hpl.ven_fini hpl.empty_fini_array
      hpl.stdio_sym hpl.ndef_stdio hpl.ven_stdio
      hpl.under_exit_sym hpl.ven_under_exit)
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
    exact Reaches.pure_left False.elim

/-- Full CRT `_start` → `_start_c` → `__libc_start_main` → `__init_libc` → `libc_start_main_stage2`
    → `main` → `exit` execution for `FrcCli`, threading `__init_libc`'s dynamically frozen
    `MallocngLibcAuxvCtx` into `(mkMallocngIface ...).Ctx` and `ErrnoOwn` into `m.Heap`. -/
private theorem frc_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx0 : SepProp} [SepPersistent ctx0]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    {phdrBytes : List (BitVec 8)}
    {maxIn maxOut : Nat}
    (hpl : FrcCWholeElfPlacement pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (arg0 arg1 : List (BitVec 8))
    (physInit slotsInit : Nat) (γ : GName)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (hctx_driver : ctx0 ⊢ FrcCDriverLoadedCtx pl)
    (hctx_codec : ctx0 ⊢ codec.Ctx)
    (hctx_max_in : ctx0 ⊢ ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 maxIn))
    (hargv : inputs.argv = [arg0, arg1])
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bnd : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hcap : 0x5ff000 ≤ cap)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys : Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit)
    (hslots : Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (hmain :
      ∀ (m : MallocngIface onExit pl),
        HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
        ∀ (stdio : FrcStdioIface onExit pl) (argv1Ptr : BitVec 64),
          AbiCallOk onExit (pl.symAddr "main")
            (FrcMainFullCtx m stdio codec)
            (frcMainModeSpec m stdio codec arg1 inputs.stdin argv1Ptr
              physInit slotsInit acceptPred rejectPred))
    (haccept : ∀ outBytes fs, inputs.stdin.length ≤ maxIn → acceptPred inputs.stdin outBytes →
      fs.entries = (initFsState inputs).entries →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := [], fs := fs })
    (hreject : ∀ fs, inputs.stdin.length ≤ maxIn → rejectPred inputs.stdin →
      fs.entries = (initFsState inputs).entries →
      onExit { exitCode := 1#64, signal := none, stdout := [], stderr := [], fs := fs })
    (htoo_long : ∀ fs, maxIn < inputs.stdin.length →
      fs.entries = (initFsState inputs).entries →
      onExit { exitCode := 2#64, signal := none, stdout := [], stderr := [], fs := fs }) :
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
    exact Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
  have hctx_init_libc : ctx0 ⊢ FrcInitLibcCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
  have hctx_alloc : ctx0 ⊢ FrcAllocDepsCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
  have hctx_stdio : ctx0 ⊢ FrcStdioCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
  have hctx_mal_atoms : ctx0 ⊢ MallocngLoadedAtoms pl :=
    Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
  have hctx_main_atoms : ctx0 ⊢ FrcMainCtx pl :=
    Entails.trans hctx_driver (by unfold FrcCDriverLoadedCtx; sep_cancel)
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
  have hmain_addr : pl.resolveTarget (.sym "main" false) 0 = pl.symAddr "main" := by
    simp [LinkPlacement.targetBase]
  have hargc_val :
      BitVec.zeroExtend 64 (BitVec.ofNat 32 inputs.argv.length) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_ofNat32_argc hv
  have henvp_val :
      VerifiedLibraries.Musl.libcStartEnvpPtr
        (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr rb.sp) =
        execveEnvpPtr rb.sp inputs :=
    VerifiedLibraries.Musl.libcStartEnvpPtr_eq_execveEnvpPtr hv
  have hstack_le_cap := frc_stage2_stack_le hpl.mallocng muslDeps hpl.readWrite
    (execveAuxvPtr rb.sp inputs)
    (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
    (execveRandomAddr inputs) inputs.init.auxv.randomBytes γ codec
  have hcap32 : 32 ≤ cap := by omega
  have hcap_init_libc :
      (frcInitLibcSpec pl rb.sp inputs phdrAddr phnum entryAddr phdrBytes 0#64).stackNeed ≤
        cap - 32 := by
    change 448 ≤ cap - 32; omega
  have hcap_stage2 : 48 + max 48 (frcMainStackNeed m stdio codec) ≤ cap := by
    dsimp only [m, stdio] at hstack_le_cap ⊢
    omega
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
  -- Step 4: Merge `MallocngLibcAuxvCtx` into persistent `ctx1`, form `m.Heap`, and enter `frc_stage2_reaches`!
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
  have hctx1_full : ctx1 ⊢ FrcMainFullCtx m stdio codec := by
    unfold FrcMainFullCtx
    have hstdio_eq : stdio.Ctx = FrcStdioCtx pl := rfl
    rw [hstdio_eq]
    rw [pers_dup ctx1]
    refine sepConj_mono (Entails.trans hc0_1 hctx_main_atoms) ?_
    rw [pers_dup ctx1]
    refine sepConj_mono (Entails.trans hc0_1 hctx_max_in) ?_
    rw [pers_dup ctx1]
    refine sepConj_mono hctx1_m ?_
    rw [pers_dup ctx1]
    exact sepConj_mono (Entails.trans hc0_1 hctx_stdio) (Entails.trans hc0_1 hctx_codec)
  have h1_lt : 1 < inputs.argv.length := by simp [hargv]
  let argv1Ptr := (execveArgvAddrs inputs)[1]'(by simp [h1_lt])
  have hctx1_argv1 : ctx1 ⊢
      ptsToU64 ((rb.sp + 8#64) + 8#64) .discarded argv1Ptr ∗
      ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) := by
    have hargv_eq' : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    rw [hargv_eq']
    exact Entails.trans hctx1_E (execveStackLayout_argv1_extract hargv h1_lt)
  have hheap_join :
      (VerifiedLibraries.Musl.ErrnoOwn ∗ m.HeapCore physInit slotsInit) ⊢
        m.Heap physInit slotsInit := by
    rw [musl_errnoOwn_eq_muslRust, ← m.heap_eq_errno_sep physInit slotsInit]
    exact Entails.rfl
  obtain ⟨hargv_al, hargv_bnd⟩ := execveArgvPtr_align_and_bound hv hsp_init hsp_al
  have hlen2 : inputs.argv.length = 2 := by rw [hargv]; rfl
  refine Reaches.mono_pre
    (P' := ctx1 ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      stdinStream inputs.stdin ∗ stdoutStream [] ∗ m.Heap physInit slotsInit ∗
      stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
    (by
      dsimp only [ctx1, auxvCtx]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ hheap_join))))))
      sep_cancel)
    ?_
  refine frc_stage2_reaches m stdio codec arg1 inputs.stdin argv1Ptr physInit slotsInit
    acceptPred rejectPred (initFsState inputs).entries
    hpl.startup hctx1_stage2 hctx1_argv1 hsp_al hcap_stage2
    ?_ ?_ ?_ hmax_in hphys hslots
    ?_ haccept hreject htoo_long
  · simp only [hlen2]
    rfl
  · change (execveArgvPtr rb.sp).toNat % 8 = 0
    exact hargv_al
  · change (execveArgvPtr rb.sp).toNat + 16 ≤ 2 ^ 64
    exact hargv_bnd
  · simpa [hmain_addr] using
      AbiCallOk.mono_ctx hctx1_full
        (hmain m
          (mkMallocngIface_hasBlockVaLimit hpl.mallocng muslDeps
            (execveAuxvPtr rb.sp inputs)
            (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
            (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ)
          (Nat.le_refl 4960) stdio argv1Ptr)

/-! ## 4. Turnkey Whole-Binary `DecodeStmt`, `EncodeStmt`, & `CodecStmt` Theorems -/

private theorem frc_c_mode_elfRunsTo {α : Type}
    (S : Specs.Codec.CodecSpec α)
    (mode : Specs.Codec.Mode)
    (arg1 : List (BitVec 8))
    (modePost : List (BitVec 8) → ProcessOutcome → Prop)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (codec : ∀ onExit : ProcessOutcome → Prop,
      FrcCCodecIface onExit pl S.budget.maxIn S.budget.maxOut)
    (hcovers : S.Covers)
    (harg1_eq : mode.arg = arg1)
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
    (hloaded_codec : ∀ onExit, LoadedCtx ⊢ (codec onExit).Ctx)
    (hloaded_max_in : LoadedCtx ⊢
      ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 S.budget.maxIn))
    (hpl : FrcCWholeElfPlacement pl)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hloaded_driver : LoadedCtx ⊢ FrcCDriverLoadedCtx pl)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl)
    (hmax_in : S.budget.maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_budget : ∀ onExit,
      Pure.readAllPhysReserve S.budget.maxIn + (codec onExit).codecPhysNeed ≤
        S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut))
    (hslots_budget : ∀ onExit,
      Pure.readAllSlotsReserve + (codec onExit).codecSlotsNeed ≤ 3998)
    (acceptOf : (ProcessOutcome → Prop) → List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectOf : (ProcessOutcome → Prop) → List (BitVec 8) → Prop)
    (hmain_call : ∀ (onExit : ProcessOutcome → Prop)
      (m : MallocngIface onExit pl),
      HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
      ∀ (stdio : FrcStdioIface onExit pl)
        (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64) (physInit slotsInit : Nat),
        AbiCallOk onExit (pl.symAddr "main")
          (FrcMainFullCtx m stdio (codec onExit))
          (frcMainModeSpec m stdio (codec onExit) arg1 stdin argv1Ptr physInit slotsInit
            (acceptOf onExit) (rejectOf onExit)))
    (hpost_acc : ∀ onExit stdin outBytes (out : ProcessOutcome),
      stdin.length ≤ S.budget.maxIn →
      out.signal = none → out.exitCode = 0#64 → out.stdout = outBytes →
      acceptOf onExit stdin outBytes → modePost stdin out)
    (hpost_rej : ∀ onExit stdin (out : ProcessOutcome),
      stdin.length ≤ S.budget.maxIn →
      out.signal = none → out.exitCode = 1#64 →
      rejectOf onExit stdin → modePost stdin out)
    (hpost_long : ∀ stdin (out : ProcessOutcome),
      S.budget.maxIn < stdin.length →
      out.signal = none → out.exitCode = 2#64 →
      modePost stdin out)
    (hentry_sym : entryAddr = pl.symAddr "_start") :
    ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧ Specs.Codec.CliModeArgv mode inputs ∧
        S.budget.MemOk inputs)
      (fun inputs => modePost inputs.stdin)
      (fun _ _ => False)
      Program.pureMem := by
  rcases hparse_ok with ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  refine elfRunsTo_of_loadState_reaches hparse hbrk (fun _ h => h.1) ?_
  intro inputs s0 ⟨hv, hmode, hmem_ok⟩ hload
  have hs0 := loadState_state_props hv hbrk hload
  have hcap_ge : 0x5ff000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hs0.2.2.2.2.2.2.1
  have hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat := by
    rw [hentry_sym]; exact hpl.start_ge_mmap_min
  obtain ⟨hbrk_min, hbrk_va⟩ := brk_bounds_of_wellFormed hwf hentry hentry_min hbrk
  obtain ⟨arg0, hargv_eq⟩ := cliModeArgv_eq_two hv hmode
  rw [harg1_eq] at hargv_eq
  let onExit : ProcessOutcome → Prop := modePost inputs.stdin
  let physBudget := S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut)
  have hphys_le_2p34 : physBudget ≤ 2 ^ 34 := hcovers.2.2.2.2.2
  have hmax_heap : Mallocng.Pure.MAX_HEAP_PHYS_INIT = 120 * 2 ^ 30 := rfl
  have hphys_le_max : physBudget ≤ Mallocng.Pure.MAX_HEAP_PHYS_INIT := by omega
  have hmem_avail : physBudget ≤ inputs.init.physMemAvail := hmem_ok
  have hphys_split :
      physMem inputs.init.physMemAvail =
        (physMem physBudget ∗ physMem (inputs.init.physMemAvail - physBudget)) := by
    have hsum : inputs.init.physMemAvail =
        physBudget + (inputs.init.physMemAvail - physBudget) := by omega
    conv => lhs; rw [hsum]
    exact physMem_add physBudget (inputs.init.physMemAvail - physBudget)
  -- 1. Unpack `fullStateWorld s0` via `<stem>_world_init`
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
  -- 2. Initialize `mkMallocngIface` ghost heap `γ` over `MallocngGlobalsInit + brkOwn + physMem + vaSlots`
  let muslDeps := frcAllocDepsIface onExit pl hpl.runtimeDeps
  let auxvPtr := execveAuxvPtr s0.sp inputs
  let auxPairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hheap_bupd := mkMallocngIface_init_heapCore hpl.mallocng muslDeps auxvPtr auxPairs
    (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8
    img.brkStart physBudget 3998 hbrk_min hbrk_va hphys_le_max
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
  -- 3. Enter `_start` (`pl.atomAddr startAtom.id`)
  have hpc_eq : img.entry = pl.atomAddr startAtom.id := by
    rw [hentry, hentry_sym, hpl.start_sym]
  rw [hpc_eq]
  refine Reaches.mono_pre ?_
    (frc_start_reaches (rb := initMachineRegs s0.sp) (entryAddr := entryAddr)
      hpl (codec onExit) arg0 arg1 physBudget 3998 γ
      (acceptOf onExit) (rejectOf onExit)
      hloaded_driver (hloaded_codec onExit) hloaded_max_in hargv_eq
      hphdr_bnd.1 hphdr_len hphdr_bnd.2 hno_tls
      hcap_ge hmax_in (hphys_budget onExit) (hslots_budget onExit)
      (fun m hva hreal stdio argv1Ptr =>
        hmain_call onExit m hva hreal stdio inputs.stdin argv1Ptr physBudget 3998)
      (fun outBytes fs hlen hacc _ => hpost_acc onExit inputs.stdin outBytes _ hlen rfl rfl rfl hacc)
      (fun fs hlen hrej _ => hpost_rej onExit inputs.stdin _ hlen rfl rfl hrej)
      (fun fs hgt _ => hpost_long inputs.stdin _ hgt rfl rfl))
  dsimp only [Frame_pre_heap, auxvPtr, auxPairs]
  sep_cancel

/-- Turnkey discharge of `hloaded_max_in` (or `frc_max_out` in adapter `Ctx`) from a relocation-free
    8-byte `.rodata` `ObjDataAtom` (`const size_t frc_max_in = ...;`) in `<stem>LoadedCtx`:
    `roDataU64_of_loadedCtx frc_max_inAtom` discharges every side-condition automatically. -/
theorem roDataU64_of_loadedCtx {LoadedCtx : SepProp} {pl : LinkPlacement}
    {sym : String} {val : BitVec 64}
    (atom : ObjDataAtom)
    (hloaded : LoadedCtx ⊢ RODataAtomLoaded atom pl := by extract_loaded_ctx)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hsym : pl.atomAddr atom.id = pl.symAddr sym := by decide)
    (hbytes : atom.bytes = leBytes64 val := by decide) :
    LoadedCtx ⊢ ptsToU64 (pl.symAddr sym) .discarded val := by
  refine Entails.trans hloaded ?_
  refine Entails.trans (roDataAtomLoaded_noRelocs hnorel hlen) ?_
  rw [hsym, hbytes]
  exact Entails.rfl

/-- Turnkey whole-binary `DecodeStmt` proof for any C CLI linking `VerifiedLibraries.FrcCli` +
    `VerifiedLibraries.Mallocng` with a verified `FrcCCodecIface` adapter. -/
theorem frc_c_decode_stmt {α : Type}
    (S : Specs.Codec.CodecSpec α)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (codec : ∀ onExit : ProcessOutcome → Prop,
      FrcCCodecIface onExit pl S.budget.maxIn S.budget.maxOut)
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
    (hloaded_codec : ∀ onExit, LoadedCtx ⊢ (codec onExit).Ctx)
    (hloaded_max_in : LoadedCtx ⊢
      ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 S.budget.maxIn) := by
        extract_loaded_ctx)
    (hpl : FrcCWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hmax_in : S.budget.maxIn ≤ Pure.MAX_FRC_IN := by decide)
    (hphys_budget : ∀ onExit,
      Pure.readAllPhysReserve S.budget.maxIn + (codec onExit).codecPhysNeed ≤
        S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) := by
          intro _; decide)
    (hslots_budget : ∀ onExit,
      Pure.readAllSlotsReserve + (codec onExit).codecSlotsNeed ≤ 3998 := by
        intro _; decide)
    (hdec_acc : ∀ onExit stdin outBytes,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).decodeAccept stdin outBytes → FrcDecodeAccept S stdin outBytes := by
        intro _ _ _ _ h; exact h)
    (hdec_rej : ∀ onExit stdin,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).decodeReject stdin → FrcDecodeReject S stdin := by
        intro _ _ _ h; exact h) :
    S.DecodeStmt elfBytes := by
  refine ⟨hcovers, ?_⟩
  exact frc_c_mode_elfRunsTo S .decode Pure.decodeBytes S.DecodePost
    elfBytes pl phdrBytes LoadedCtx WritableInit codec hcovers
    Pure.decodeBytes_eq_bytesOfString.symm
    hparse_ok hworld_init hphdr_len hno_tls hloaded_codec hloaded_max_in
    hpl hphdr_bnd hloaded_driver hloaded_phdr hwritable
    hmax_in hphys_budget hslots_budget
    (fun onExit => (codec onExit).decodeAccept)
    (fun onExit => (codec onExit).decodeReject)
    (fun onExit m hva hreal stdio stdin argv1Ptr physInit slotsInit =>
      frc_c_main_decode_ok m hva hreal stdio (codec onExit) hpl.main stdin argv1Ptr physInit slotsInit)
    (fun onExit stdin outBytes out hlen hsig hrc hout hacc => by
      obtain ⟨hd1, hd2⟩ := hdec_acc onExit stdin outBytes hlen hacc
      refine ⟨hsig, Or.inl ⟨hrc, ?_⟩⟩
      rw [hout]
      exact ⟨hd1, hd2⟩)
    (fun onExit stdin out hlen hsig hrc hrej =>
      ⟨hsig, Or.inr (Or.inl ⟨hrc, hdec_rej onExit stdin hlen hrej⟩)⟩)
    (fun stdin out hgt hsig hrc =>
      ⟨hsig, Or.inr (Or.inr ⟨hrc, hgt⟩)⟩)
    hentry_sym

/-- Turnkey whole-binary `EncodeStmt` proof for any C CLI linking `VerifiedLibraries.FrcCli` +
    `VerifiedLibraries.Mallocng` with a verified `FrcCCodecIface` adapter. -/
theorem frc_c_encode_stmt {α : Type}
    (S : Specs.Codec.CodecSpec α)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (codec : ∀ onExit : ProcessOutcome → Prop,
      FrcCCodecIface onExit pl S.budget.maxIn S.budget.maxOut)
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
    (hloaded_codec : ∀ onExit, LoadedCtx ⊢ (codec onExit).Ctx)
    (hloaded_max_in : LoadedCtx ⊢
      ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 S.budget.maxIn) := by
        extract_loaded_ctx)
    (hpl : FrcCWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hmax_in : S.budget.maxIn ≤ Pure.MAX_FRC_IN := by decide)
    (hphys_budget : ∀ onExit,
      Pure.readAllPhysReserve S.budget.maxIn + (codec onExit).codecPhysNeed ≤
        S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) := by
          intro _; decide)
    (hslots_budget : ∀ onExit,
      Pure.readAllSlotsReserve + (codec onExit).codecSlotsNeed ≤ 3998 := by
        intro _; decide)
    (henc_acc : ∀ onExit stdin outBytes,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).encodeAccept stdin outBytes → FrcEncodeAccept S stdin outBytes := by
        intro _ _ _ _ h; exact h)
    (henc_rej : ∀ onExit stdin,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).encodeReject stdin → FrcEncodeReject S stdin := by
        intro _ _ _ h; exact h) :
    S.EncodeStmt elfBytes := by
  refine ⟨hcovers, ?_⟩
  exact frc_c_mode_elfRunsTo S .encode Pure.encodeBytes S.EncodePost
    elfBytes pl phdrBytes LoadedCtx WritableInit codec hcovers
    Pure.encodeBytes_eq_bytesOfString.symm
    hparse_ok hworld_init hphdr_len hno_tls hloaded_codec hloaded_max_in
    hpl hphdr_bnd hloaded_driver hloaded_phdr hwritable
    hmax_in hphys_budget hslots_budget
    (fun onExit => (codec onExit).encodeAccept)
    (fun onExit => (codec onExit).encodeReject)
    (fun onExit m hva hreal stdio stdin argv1Ptr physInit slotsInit =>
      frc_c_main_encode_ok m hva hreal stdio (codec onExit) hpl.main stdin argv1Ptr physInit slotsInit)
    (fun onExit stdin outBytes out hlen hsig hrc hout hacc => by
      obtain ⟨he1, he2⟩ := henc_acc onExit stdin outBytes hlen hacc
      refine ⟨hsig, Or.inl ⟨hrc, ?_⟩⟩
      rw [hout]
      exact ⟨he1, he2⟩)
    (fun onExit stdin out hlen hsig hrc hrej =>
      ⟨hsig, Or.inr (Or.inl ⟨hrc, henc_rej onExit stdin hlen hrej⟩)⟩)
    (fun stdin out hgt hsig hrc =>
      ⟨hsig, Or.inr (Or.inr ⟨hrc, hgt⟩)⟩)
    hentry_sym

/-- Turnkey bidirectional (`DecodeStmt ∧ EncodeStmt`) whole-binary proof for any C CLI linking
    `VerifiedLibraries.FrcCli` + `VerifiedLibraries.Mallocng` with a verified `FrcCCodecIface`. -/
theorem frc_c_codec_stmt {α : Type}
    (S : Specs.Codec.CodecSpec α)
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (phdrBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (codec : ∀ onExit : ProcessOutcome → Prop,
      FrcCCodecIface onExit pl S.budget.maxIn S.budget.maxOut)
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
    (hloaded_codec : ∀ onExit, LoadedCtx ⊢ (codec onExit).Ctx)
    (hloaded_max_in : LoadedCtx ⊢
      ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 S.budget.maxIn) := by
        extract_loaded_ctx)
    (hpl : FrcCWholeElfPlacement pl := by exact {})
    (hentry_sym : entryAddr = pl.symAddr "_start" := by decide)
    (hphdr_bnd : phnum < 2 ^ 64 ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide)
    (hloaded_driver : LoadedCtx ⊢ FrcCDriverLoadedCtx pl := by extract_loaded_ctx)
    (hloaded_phdr : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes := by extract_loaded_ctx)
    (hwritable : WritableInit ⊢ FrcCDriverWritableInit pl := by extract_writable_init)
    (hmax_in : S.budget.maxIn ≤ Pure.MAX_FRC_IN := by decide)
    (hphys_budget : ∀ onExit,
      Pure.readAllPhysReserve S.budget.maxIn + (codec onExit).codecPhysNeed ≤
        S.budget.memBase + S.budget.memPerByte * (S.budget.maxIn + S.budget.maxOut) := by
          intro _; decide)
    (hslots_budget : ∀ onExit,
      Pure.readAllSlotsReserve + (codec onExit).codecSlotsNeed ≤ 3998 := by
        intro _; decide)
    (hdec_acc : ∀ onExit stdin outBytes,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).decodeAccept stdin outBytes → FrcDecodeAccept S stdin outBytes := by
        intro _ _ _ _ h; exact h)
    (hdec_rej : ∀ onExit stdin,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).decodeReject stdin → FrcDecodeReject S stdin := by
        intro _ _ _ h; exact h)
    (henc_acc : ∀ onExit stdin outBytes,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).encodeAccept stdin outBytes → FrcEncodeAccept S stdin outBytes := by
        intro _ _ _ _ h; exact h)
    (henc_rej : ∀ onExit stdin,
      stdin.length ≤ S.budget.maxIn →
      (codec onExit).encodeReject stdin → FrcEncodeReject S stdin := by
        intro _ _ _ h; exact h) :
    S.CodecStmt elfBytes :=
  ⟨frc_c_decode_stmt S elfBytes pl phdrBytes LoadedCtx WritableInit codec hcovers
      hparse_ok hworld_init hphdr_len hno_tls hloaded_codec hloaded_max_in
      hpl hentry_sym hphdr_bnd hloaded_driver hloaded_phdr hwritable
      hmax_in hphys_budget hslots_budget hdec_acc hdec_rej,
   frc_c_encode_stmt S elfBytes pl phdrBytes LoadedCtx WritableInit codec hcovers
      hparse_ok hworld_init hphdr_len hno_tls hloaded_codec hloaded_max_in
      hpl hentry_sym hphdr_bnd hloaded_driver hloaded_phdr hwritable
      hmax_in hphys_budget hslots_budget henc_acc henc_rej⟩

end VerifiedLibraries.FrcCli

end
