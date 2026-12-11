/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.LibcStartMain

/-!
# Musl CRT Entry Proofs `_start` & `_start_c` (`VerifiedLibraries.Musl.Proofs.Start`)

Verifies musl's `crt1.o` entry sequence from Linux `execve` initial stack state to process exit:
1. `start_cAtom` (`_start_c(sp)`): copies `x0` (`sp`) into `x2`, loads GOT slots for weak `_init`
   and `_fini`, reads `argc` via post-indexed `ldr w1, [x2], #8` (setting `x2 = sp + 8 = argv`),
   computes `x0 = pl.symAddr "main"` via `adrp+add`, clears `x5 = 0` (`ldso_fini`), and tail-jumps
   via `b __libc_start_main` into `libc_start_main_reaches`.
2. `startAtom` (`_start`): clears frame link `x29 = 0` and return address `x30 = 0`, moves `sp`
   into `x0`, loads weak `_DYNAMIC` into `x1`, aligns `sp` via `and sp, x0, #-16`
   (`sp_and_neg16_eq_self`), and tail-jumps via `b _start_c` into `start_c_reaches`.

Both theorems are parameterized over `ExecveStackLayout`, an abstract `initLibcSpec : AbiSpec` for
`__init_libc`, and an abstract `mainSpec : AbiSpec` for `main`, so linking `init_libc_sym_ok` and
`Main.main_sym_ok` closes `_start` → `_Exit` directly.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-- Persistent code and GOT context required by `start_cAtom` and the downstream
    `__libc_start_main` / `libc_start_main_stage2` / `__libc_start_init` / `exit` chain. -/
def startCCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  libcStartMainCtx pl

instance instSepPersistentStartCCtx (pl : LinkPlacement) :
    SepPersistent (startCCtx pl) := by
  unfold startCCtx
  infer_instance

theorem startCCtx_code (pl : LinkPlacement) :
    startCCtx pl ⊢ CodeAtomLoaded start_cAtom pl :=
  sepConj_elim_left _ _

theorem startCCtx_got_init (pl : LinkPlacement) :
    startCCtx pl ⊢ GotSlotFrozen pl (.sym "_init" true) :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem startCCtx_got_fini (pl : LinkPlacement) :
    startCCtx pl ⊢ GotSlotFrozen pl (.sym "_fini" true) :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))

theorem startCCtx_lsm (pl : LinkPlacement) :
    startCCtx pl ⊢ libcStartMainCtx pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

/-- Persistent code and GOT context required by `startAtom` (`_start`) and the full musl CRT
    startup/shutdown chain (excluding caller-supplied `__init_libc` and `main` contexts). -/
def muslStartCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded startAtom pl ∗
  startCCtx pl

instance instSepPersistentMuslStartCtx (pl : LinkPlacement) :
    SepPersistent (muslStartCtx pl) := by
  unfold muslStartCtx
  infer_instance

theorem muslStartCtx_code (pl : LinkPlacement) :
    muslStartCtx pl ⊢ CodeAtomLoaded startAtom pl :=
  sepConj_elim_left _ _

theorem muslStartCtx_start_c (pl : LinkPlacement) :
    muslStartCtx pl ⊢ startCCtx pl :=
  sepConj_elim_right _ _

/-- Pure symbol-resolution, weak-binding, veneer-absence, and empty init/fini array side conditions
    for musl's static CRT startup and `exit` chain on `pl : LinkPlacement`. Every field defaults to
    `by decide` so concrete linked ELF placements instantiate `{}` automatically. -/
structure MuslStartupPlacement (pl : LinkPlacement) : Prop where
  start_c_sym : pl.symAddr "_start_c" = pl.atomAddr start_cAtom.id := by decide
  ven_start_c : pl.veneerAt startAtom.id 0x18 = none := by decide
  lsm_sym : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtom.id := by decide
  ven_lsm : pl.veneerAt start_cAtom.id 0x24 = none := by decide
  ven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x20 = none := by decide
  start_init_sym : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id := by decide
  ndef_start_init : pl.undefWeak "__libc_start_init" = false := by decide
  ven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x1c = none := by decide
  init_sym : pl.symAddr "_init" = pl.atomAddr initAtom.id := by decide
  ndef_init : pl.undefWeak "_init" = false := by decide
  ven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none := by decide
  empty_init_array : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end" := by decide
  exit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id := by decide
  ven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x30 = none := by decide
  funcs_sym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id := by decide
  ndef_funcs : pl.undefWeak "__funcs_on_exit" = false := by decide
  ven_funcs : pl.veneerAt exitAtom.id 0x08 = none := by decide
  exit_fini_sym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id := by decide
  ndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false := by decide
  ven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none := by decide
  fini_sym : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id := by decide
  ndef_fini : pl.undefWeak "_fini" = false := by decide
  ven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none := by decide
  empty_fini_array : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end" := by decide
  stdio_sym : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id := by decide
  ndef_stdio : pl.undefWeak "__stdio_exit" = false := by decide
  ven_stdio : pl.veneerAt exitAtom.id 0x10 = none := by decide
  under_exit_sym : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id := by decide
  ven_under_exit : pl.veneerAt exitAtom.id 0x18 = none := by decide

private theorem zeroExtend64_ofNat32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 inputs.argv.length) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem zeroExtend64_truncate32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem libcStartEnvpPtr_eq_execveEnvpPtr {sp : BitVec 64} {inputs : ProcessInputs}
    (hv : inputs.Valid) :
    libcStartEnvpPtr (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr sp) =
      execveEnvpPtr sp inputs := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  unfold libcStartEnvpPtr
  rw [sxtw_w_lsl3_eq hlt, execveEnvpPtr_eq_argvPtr_add, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * inputs.argv.length) + BitVec.ofNat 64 8 =
    BitVec.ofNat 64 (8 * (inputs.argv.length + 1))
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem execveStackLayout_startup_dup {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = execveInitialSp inputs ∧ sp.toNat % 16 = 0⌝ ∗
      ptsToU32 sp .discarded (BitVec.ofNat 32 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr sp) .discarded (execveArgvStrBase inputs) ∗
      ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ∗
      ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr := by
  let E := ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  change E ⊢ _
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.valid_and_sp ?_
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.argc_ptsToU32 ?_
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.argv0_ptr_ptsTo ?_
  rw [← pers_dup E]
  exact Entails.refl E

/-- `start_cAtom` (`_start_c`) with `rb.x0 = rb.sp` reads `argc` and `argv` from
    `ExecveStackLayout`, loads `_init`, `_fini`, and `main`, and tail-jumps into
    `__libc_start_main`, establishing `Reaches` for any `post`. -/
theorem start_c_reaches {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ startCCtx pl)
    (hpl : MuslStartupPlacement pl)
    (hx0 : rb.x0 = rb.sp)
    (hcap : max (32 + initLibcSpec.stackNeed) (48 + max 48 mainSpec.stackNeed) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hmain : AbiCallOk onExit (pl.symAddr "main") ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ postInit ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries) :
    Reaches onExit (pl.atomAddr start_cAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R)
      post := by
  have hcode_sc : ctx ⊢ CodeAtomLoaded start_cAtom pl :=
    Entails.trans hctx (startCCtx_code pl)
  have hgot_init : ctx ⊢ GotSlotFrozen pl (.sym "_init" true) :=
    Entails.trans hctx (startCCtx_got_init pl)
  have hgot_fini : ctx ⊢ GotSlotFrozen pl (.sym "_fini" true) :=
    Entails.trans hctx (startCCtx_got_fini pl)
  have hctx_lsm : ctx ⊢ libcStartMainCtx pl :=
    Entails.trans hctx (startCCtx_lsm pl)
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗
      ptsToU32 rb.sp .discarded (BitVec.ofNat 32 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
      StackBelow rb.sp cap ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ execveStackLayout_startup_dup)))
        ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨hv, _, hsp_al⟩ => ?_
  sym_steps 3
  rw [hx0]
  sym_steps 5
  have hcall_lsm :
      pl.callTarget start_cAtom.id 0x24 (.sym "__libc_start_main" false) =
        pl.atomAddr libc_start_mainAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_lsm, LinkPlacement.targetBase, hpl.lsm_sym]
  sym_jump
  rw [hcall_lsm]
  have hmain_addr :
      pl.resolveTarget (.sym "main" false) 0 = pl.symAddr "main" := by
    simp [LinkPlacement.targetBase]
  have hargc_val :
      BitVec.zeroExtend 64 (BitVec.ofNat 32 inputs.argv.length) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_ofNat32_argc hv
  have henvp_val :
      libcStartEnvpPtr (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr rb.sp) =
        execveEnvpPtr rb.sp inputs :=
    libcStartEnvpPtr_eq_execveEnvpPtr hv
  have hargc_trunc :
      BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_truncate32_argc hv
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      ptsToU64 (rb.sp + 8#64) .discarded (execveArgvStrBase inputs) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by
      have hargv_eq : execveArgvPtr rb.sp = rb.sp + 8#64 := rfl
      rw [hargv_eq]
      sep_cancel)
    ?_
  refine libc_start_main_reaches
    (preInit := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit)
    (postInit := postInit)
    (R := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R)
    (R_main := R_main)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hctx_lsm hsp_al hcap
    hpl.ven_init_libc hinit_libc
    (fun rb_in hx0_in hx1_in => ?_)
    (fun rb_in rb_out hcs_i hx0_in hx1_in => ?_)
    hpl.start_init_sym hpl.ndef_start_init hpl.ven_start_init
    hpl.init_sym hpl.ndef_init hpl.ven_init hpl.empty_init_array
    (by simpa [hmain_addr] using hmain)
    hmain_x30
    (fun rb_in hx0_m hx1_m hx2_m => ?_)
    (fun rb_in rb_main hcs_m hx0_m hx1_m hx2_m => ?_)
    hpl.exit_sym hpl.ven_exit
    hpl.funcs_sym hpl.ndef_funcs hpl.ven_funcs
    hpl.exit_fini_sym hpl.ndef_exit_fini hpl.ven_exit_fini
    hpl.fini_sym hpl.ndef_fini hpl.ven_fini hpl.empty_fini_array
    hpl.stdio_sym hpl.ndef_stdio hpl.ven_stdio
    hpl.under_exit_sym hpl.ven_under_exit
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_val, hargv_eq, henvp_val] at hx0_in
    exact hinit_pre rb_in hv hx0_in hx1_in
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_val, hargv_eq, henvp_val] at hx0_in
    exact hinit_post rb_in rb_out hcs_i hv hx0_in hx1_in
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_val, hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    exact Entails.trans
      (by sep_cancel :
        postInit ∗ (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R) ⊢
          ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ postInit ∗ R)
      (hmain_pre rb_in hv hx0_m hx1_m hx2_m)
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_val, hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    exact hmain_post rb_in rb_main hcs_m hv hx0_m hx1_m hx2_m

/-- `startAtom` (`_start`) clears `x29` and `x30`, moves `sp` into `x0`, loads `_DYNAMIC` into `x1`,
    masks `sp` by `-16` (`sp_and_neg16_eq_self`), and jumps via `b _start_c` into `start_c_reaches`,
    closing the full CRT startup → `__init_libc` → `__libc_start_init` → `main` → `exit` → `_Exit`
    execution for any `post`. -/
theorem musl_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ muslStartCtx pl)
    (hpl : MuslStartupPlacement pl)
    (hcap : max (32 + initLibcSpec.stackNeed) (48 + max 48 mainSpec.stackNeed) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hmain : AbiCallOk onExit (pl.symAddr "main") ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ postInit ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R)
      post := by
  have hcode_start : ctx ⊢ CodeAtomLoaded startAtom pl :=
    Entails.trans hctx (muslStartCtx_code pl)
  have hctx_sc : ctx ⊢ startCCtx pl :=
    Entails.trans hctx (muslStartCtx_start_c pl)
  have hexec_valid :
      ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ⊢
        ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
          ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr := by
    let E := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr
    change E ⊢ _
    rw [pers_dup E]
    exact sepConj_mono_left E ExecveStackLayout.valid_and_sp
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗
      ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
      StackBelow rb.sp cap ∗ preInit ∗ R)
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hexec_valid)))
        ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨_, _, hsp_al⟩ => ?_
  sym_steps 5
  rw [sp_and_neg16_eq_self hsp_al]
  have hcall_sc :
      pl.callTarget startAtom.id 0x18 (.sym "_start_c" false) =
        pl.atomAddr start_cAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_start_c, LinkPlacement.targetBase, hpl.start_c_sym]
  sym_jump
  rw [hcall_sc]
  exact start_c_reaches
    (R_main := R_main) (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hctx_sc hpl rfl hcap
    hinit_libc hinit_pre hinit_post
    hmain hmain_x30 hmain_pre hmain_post

end VerifiedLibraries.Musl

end
