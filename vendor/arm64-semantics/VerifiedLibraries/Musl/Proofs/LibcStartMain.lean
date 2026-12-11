/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.LibcStartInit
public import VerifiedLibraries.Musl.Proofs.Exit

/-!
# Musl `__libc_start_main` & `libc_start_main_stage2` Proofs (`VerifiedLibraries.Musl.Proofs.LibcStartMain`)

Verifies musl's two-stage C runtime handoff:
1. `libc_start_main_stage2Atom` (`libc_start_main_stage2(main, argc, argv)`): allocates a 48-byte
   stack frame, saves `x30` and `x19..x22`, invokes `__libc_start_init`, computes
   `envp = argv + ((w1 sxtw #3) + 8)`, calls `main(argc, argv, envp)` indirectly via `blr x21`
   (`AbiCallOk.step_blr`), and passes `main`'s return value in `x0` to `exit`, never returning.
2. `libc_start_mainAtom` (`__libc_start_main(main, argc, argv, _init, _fini, ldso_fini)`):
   allocates a 32-byte stack frame, loads `argv[0] = *argv` into `x1` and computes `envp` in `x0`,
   invokes `__init_libc(envp, argv[0])` (parameterized over any `initLibcSpec : AbiSpec`), loads
   the address of `libc_start_main_stage2Atom` via `adrp+add`, restores its 32-byte frame and
   callee-saved registers, and jumps via `br x3` into `libc_start_main_stage2`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code and GOT context required by `libc_start_main_stage2Atom` and its fixed musl
    callees (`__libc_start_init` and `exit`). -/
def libcStartMainStage2Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  libcStartInitCtx pl ∗
  exitCtx pl

instance instSepPersistentLibcStartMainStage2Ctx (pl : LinkPlacement) :
    SepPersistent (libcStartMainStage2Ctx pl) := by
  unfold libcStartMainStage2Ctx
  infer_instance

theorem libcStartMainStage2Ctx_code (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl :=
  sepConj_elim_left _ _

theorem libcStartMainStage2Ctx_init_ctx (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ libcStartInitCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem libcStartMainStage2Ctx_exit_ctx (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ exitCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

/-- Persistent code and GOT context required by `libc_start_mainAtom` and
    `libc_start_main_stage2Atom` (excluding caller-supplied `__init_libc` and `main` contexts). -/
def libcStartMainCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_mainAtom pl ∗
  libcStartMainStage2Ctx pl

instance instSepPersistentLibcStartMainCtx (pl : LinkPlacement) :
    SepPersistent (libcStartMainCtx pl) := by
  unfold libcStartMainCtx
  infer_instance

theorem libcStartMainCtx_code (pl : LinkPlacement) :
    libcStartMainCtx pl ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
  sepConj_elim_left _ _

theorem libcStartMainCtx_stage2 (pl : LinkPlacement) :
    libcStartMainCtx pl ⊢ libcStartMainStage2Ctx pl :=
  sepConj_elim_right _ _

/-- Computes the `envp` pointer `(argv + (w_argc sxtw #3)) + 8` constructed by
    `__libc_start_main` and `libc_start_main_stage2`. -/
def libcStartEnvpPtr (argcReg argvPtr : BitVec 64) : BitVec 64 :=
  (argvPtr + ((argcReg.truncate 32).signExtend 64 <<< 3)) + 8#64

private theorem zext32_zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

private theorem sp_sub48_aligned {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbound : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by
  have hle : 48#64 ≤ sp := BitVec.le_def.mpr hbound
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  rw [BitVec.toNat_sub_of_le hle, h48]
  omega

private theorem abiCallOk_specialize2 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx preS postS : SepProp} {spec : AbiSpec} {v0 v1 : BitVec 64}
    (hpre : ∀ rb : MachineRegs, rb.x0 = v0 → rb.x1 = v1 → preS ⊢ spec.pre rb)
    (hpost : ∀ rb rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      rb.x0 = v0 → rb.x1 = v1 → spec.post rb rb' ⊢ postS)
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS
        post := fun _ _ => postS } := by
  intro rb cap hsp hle
  dsimp only
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS)) ⊢
      (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preS)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb hx0 hx1))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs =>
        pure_sepConj_intro_left hcs
          (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs hx0 hx1)))))
    (hok rb cap hsp hle)

/-- Atom-level `BLR` call rule with `FrameX30` and pre/post consequence at a
    non-relocated `CodeAtom` offset. -/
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

/-- `libc_start_main_stage2Atom` runs `__libc_start_init`, calls `main(argc, argv, envp)` at
    `rb.x0` via `blr x21`, and passes `main`'s return code `rb_main.x0` to `exit`, establishing
    `Reaches` for any `post`. -/
theorem libc_start_main_stage2_reaches {onExit : ProcessOutcome → Prop}
    {ctx preMain R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ libcStartMainStage2Ctx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 48 + max 48 mainSpec.stackNeed ≤ cap)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x1c = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      preMain ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x30 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    Reaches onExit (pl.atomAddr libc_start_main_stage2Atom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preMain)
      post := by
  have hcode_stage2 : ctx ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_code pl)
  have hctx_start_init : ctx ⊢ libcStartInitCtx pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_init_ctx pl)
  have hctx_exit : ctx ⊢ exitCtx pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_exit_ctx pl)
  have hcap_init : libcStartInitEmptySpec.stackNeed ≤ cap - 48 := by
    change 32 ≤ cap - 48; omega
  have hcap_main : mainSpec.stackNeed ≤ cap - 48 := by omega
  have hcap_exit : (exitSpec onExit outBytes errBytes dq entries).stackNeed ≤ cap - 48 := by
    change 48 ≤ cap - 48; omega
  sym_stack_alloc 48
  sym_steps
  sym_call (libc_start_init_sym_ok hstart_init hinit hndef_init hven_init hempty_init)
  sym_steps 3
  simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64]
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := sp_sub48_aligned hsp hsp_bound
  refine step_atom_blr_frameX30_conseq (atom := libc_start_main_stage2Atom) (off := 0x2c)
    (rn := .gpr 21#5) (entry := rb.x0) (R := R_main)
    hmain_x30 hcode_stage2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl hsp48 hcap_main
    (Entails.trans (by sep_cancel) (hmain_pre _ rfl rfl rfl))
    (fun rb_main hcs_main => hmain_post _ rb_main hcs_main rfl rfl rfl)
    hmain fun rb_main hcs_main => ?_
  have hperm :
      (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  have hsp_main : rb_main.sp.toNat % 16 = 0 := by
    rw [hcs_main.sp_eq]; exact hsp48
  sym_call (exit_sym_ok outBytes errBytes dq entries hexit_sym
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
  exact Reaches.pure_left False.elim

/-- `libc_start_mainAtom` (`__libc_start_main`) loads `argv[0]` from `[rb.x2]`, invokes
    `__init_libc(envp, argv[0])`, restores its 32-byte frame, and jumps via `br x3` into
    `libc_start_main_stage2Atom`, establishing `Reaches` for any `post`. -/
theorem libc_start_main_reaches {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : max (32 + initLibcSpec.stackNeed) (48 + max 48 mainSpec.stackNeed) ≤ cap)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x20 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x1c = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x30 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ preInit ∗ R)
      post := by
  have hcode_lsm : ctx ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
    Entails.trans hctx (libcStartMainCtx_code pl)
  have hctx_stage2 : ctx ⊢ libcStartMainStage2Ctx pl :=
    Entails.trans hctx (libcStartMainCtx_stage2 pl)
  have hcap32 : 32 ≤ cap := by omega
  have hcap_init_libc : initLibcSpec.stackNeed ≤ cap - 32 := by omega
  have hcap_stage2 : 48 + max 48 mainSpec.stackNeed ≤ cap := by omega
  sym_stack_alloc 32
  sym_steps
  sym_call (abiCallOk_specialize2 hinit_pre hinit_post hinit_libc)
  sym_steps 6
  sym_stack_free
  sym_step
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗ (postInit ∗ R))
    (by sep_cancel) ?_
  have henvp_eq :
      libcStartEnvpPtr (BitVec.zeroExtend 64 (rb.x1.truncate 32)) rb.x2 =
        libcStartEnvpPtr rb.x1 rb.x2 := by
    simp [libcStartEnvpPtr]
  refine libc_start_main_stage2_reaches
    (R_main := R_main) (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hctx_stage2 hsp hcap_stage2
    hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
    hmain hmain_x30
    (fun rb_in hx0 hx1 hx2 => ?_)
    (fun rb_in rb_main hcs_m hx0 hx1 hx2 => ?_)
    hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit
  · simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64, henvp_eq] at hx0 hx2
    exact hmain_pre rb_in hx0 hx1 hx2
  · simp only [zext32_zero, BitVec.zero_or, truncate32_zeroExtend64, henvp_eq] at hx0 hx2
    exact hmain_post rb_in rb_main hcs_m hx0 hx1 hx2

/-- Non-returning AAPCS64 contract for `__libc_start_main(main, argc, argv, ...)`, parameterized
    over `initLibcSpec` and `mainSpec` (`post := fun _ _ => ⌜False⌝`). -/
def libcStartMainSpec (mainAddr argcReg argvPtr : BitVec 64)
    (argv0Dq : Dfrac) (argv0Ptr : BitVec 64)
    (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (32 + initLibcSpec.stackNeed) (48 + max 48 mainSpec.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
    ptsToU64 argvPtr argv0Dq argv0Ptr ∗
    preInit ∗
    R
  post := fun _ _ => ⌜False⌝

#derive_abi_frames libcStartMainSpec

/-- `libc_start_mainAtom` satisfies the non-returning `libcStartMainSpec`. -/
theorem libc_start_main_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {mainAddr argcReg argvPtr : BitVec 64}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x20 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x1c = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit mainAddr ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x30 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr libc_start_mainAtom.id) ctx
      (libcStartMainSpec mainAddr argcReg argvPtr argv0Dq argv0Ptr initLibcSpec mainSpec preInit R) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcStartMainSpec]
  let cap := max (32 + initLibcSpec.stackNeed) (48 + max 48 mainSpec.stackNeed)
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
          ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R)) ⊢
      (⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  subst hx0; subst hx1; subst hx2
  exact libc_start_main_reaches hctx hsp (Nat.le_refl _)
    hven_init_libc hinit_libc hinit_pre hinit_post
    hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
    hmain hmain_x30 hmain_pre hmain_post
    hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit

@[fn_spec "__libc_start_main"]
theorem libc_start_main_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {mainAddr argcReg argvPtr : BitVec 64}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hsym : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtom.id)
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x20 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x1c = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit mainAddr ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x30 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x08 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x0c = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x10 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_start_main") ctx
      (libcStartMainSpec mainAddr argcReg argvPtr argv0Dq argv0Ptr initLibcSpec mainSpec preInit R) := by
  rw [hsym]
  exact libc_start_main_atom_ok hctx hven_init_libc hinit_libc hinit_pre hinit_post
    hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
    hmain hmain_x30 hmain_pre hmain_post
    hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit

end VerifiedLibraries.Musl

end
