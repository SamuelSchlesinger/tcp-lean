/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.InitDummy
public import VerifiedLibraries.Musl.Proofs.SetThreadArea
public import VerifiedLibraries.Musl.Proofs.ErrnoLocation
public import VerifiedLibraries.Musl.Proofs.LibcStartInit
public import VerifiedLibraries.Musl.Proofs.ExitFini
public import VerifiedLibraries.Musl.Proofs.UnderExit
public import VerifiedLibraries.Musl.Proofs.Exit
public import VerifiedLibraries.Musl.Proofs.SyscallCp
public import VerifiedLibraries.Musl.Proofs.SyscallRet
public import VerifiedLibraries.Musl.Proofs.Read
public import VerifiedLibraries.Musl.Proofs.Write
public import VerifiedLibraries.Musl.Proofs.LibcStartMain
public import VerifiedLibraries.Musl.Proofs.Start
public import VerifiedLibraries.Musl.Proofs.InitTp
public import VerifiedLibraries.Musl.Proofs.CopyTls
public import VerifiedLibraries.Musl.Proofs.StaticInitTls
public import VerifiedLibraries.Musl.Proofs.Memset
public import VerifiedLibraries.Musl.Proofs.Memcpy
public import VerifiedLibraries.Musl.Proofs.InitLibc
public import VerifiedLibraries.Musl.Proofs.StartupStandalone

/-!
# Verified Musl Static Runtime Umbrella (`VerifiedLibraries.Musl`)

- **Layer / Role**: Reusable static C runtime library umbrella (`VerifiedLibraries.Musl`).
- **Purpose**:
  1. Re-exports all verified musl CRT startup, TLS/errno initialization, syscall/stdio (`read`,
     `write`), memory (`memset`, `memcpy`), and process-exit (`exit`, `_Exit`) proof modules.
  2. Verifies `@[fn_spec]` registry completeness across all 24 musl `CodeAtom`s via
     `#check_fn_specs`.
  3. Provides turnkey position-independent linking bundles (`MuslRuntimeCtx`,
     `MuslRuntimeGlobalsInit`, `MuslRuntimePlacement`, `muslRuntimeStdioIface`) and the end-to-end
     `execve(2)` `_start → __init_libc → main → exit` bridge theorem `musl_execve_start_reaches`.
-/

@[expose] public section

set_option autoImplicit false

-- Verify `@[fn_spec]` coverage across all 24 musl runtime code atoms (`main` is caller-supplied;
-- `_start_c` is an internal non-ABI jump target entered solely from `startAtom`).
#check_fn_specs [
  VerifiedLibraries.Musl.startAtom,
  VerifiedLibraries.Musl.start_cAtom,
  VerifiedLibraries.Musl.init_libcAtom,
  VerifiedLibraries.Musl.libc_start_mainAtom,
  VerifiedLibraries.Musl.libc_start_main_stage2Atom,
  VerifiedLibraries.Musl.libc_start_initAtom,
  VerifiedLibraries.Musl.init_tlsAtom,
  VerifiedLibraries.Musl.copy_tlsAtom,
  VerifiedLibraries.Musl.init_tpAtom,
  VerifiedLibraries.Musl.set_thread_areaAtom,
  VerifiedLibraries.Musl.exitAtom,
  VerifiedLibraries.Musl.libc_exit_finiAtom,
  VerifiedLibraries.Musl.exit_exitAtom,
  VerifiedLibraries.Musl.readAtom,
  VerifiedLibraries.Musl.writeAtom,
  VerifiedLibraries.Musl.syscall_cpAtom,
  VerifiedLibraries.Musl.syscall_cp_cAtom,
  VerifiedLibraries.Musl.syscall_retAtom,
  VerifiedLibraries.Musl.errno_locationAtom,
  VerifiedLibraries.Musl.memsetAtom,
  VerifiedLibraries.Musl.memcpyAtom,
  VerifiedLibraries.Musl.initAtom,
  VerifiedLibraries.Musl.init_sspAtom,
  VerifiedLibraries.Musl.funcs_on_exitAtom
] ignoring ["main", "_start_c"]

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-! ## Turnkey Runtime Context, Globals, Placement, & `MuslStdioIface` -/

/-- Combined persistent code-atom and GOT context for the full musl CRT startup/exit chain,
    `__init_libc` (including TLS & `memset`), and `read`/`write` standard-stream wrappers. -/
def MuslRuntimeCtx (pl : LinkPlacement) : SepProp :=
  muslStartCtx pl ∗
  initLibcCtx pl ∗
  muslStdioCtx pl

instance instSepPersistentMuslRuntimeCtx (pl : LinkPlacement) :
    SepPersistent (MuslRuntimeCtx pl) := by
  unfold MuslRuntimeCtx
  infer_instance

theorem MuslRuntimeCtx_start (pl : LinkPlacement) :
    MuslRuntimeCtx pl ⊢ muslStartCtx pl :=
  sepConj_elim_left _ _

theorem MuslRuntimeCtx_initLibc (pl : LinkPlacement) :
    MuslRuntimeCtx pl ⊢ initLibcCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem MuslRuntimeCtx_stdio (pl : LinkPlacement) :
    MuslRuntimeCtx pl ⊢ muslStdioCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

theorem MuslRuntimeCtx_crt (pl : LinkPlacement) :
    MuslRuntimeCtx pl ⊢ MuslCrtCtx pl := by
  unfold MuslRuntimeCtx MuslCrtCtx
  sep_cancel

/-- Initial writable `.data` (`__default_stacksize`) and zero-initialized `.bss` globals required
    at `_start` by `__init_libc`. -/
abbrev MuslRuntimeGlobalsInit (pl : LinkPlacement) : SepProp :=
  initLibcGlobalsInit pl

/-- Combined pure symbol-resolution, weak-binding, veneer-absence, empty init/fini array, and
    `.bss` address-bound side conditions for the musl CRT startup, `__init_libc`, and `read`/`write`
    runtime on `pl : LinkPlacement`. Every field defaults to `by decide` so concrete linked ELF
    placements instantiate `{}` automatically. -/
structure MuslRuntimePlacement (pl : LinkPlacement) : Prop extends
    MuslStartupPlacement pl, MuslInitLibcPlacement pl where
  start_sym : pl.symAddr "_start" = pl.atomAddr startAtom.id := by decide
  read_sym : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  write_sym : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  syscall_cp_sym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  syscall_cp_c_sym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_syscall_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  syscall_ret_sym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  ven_syscall_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x24 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x2c = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x24 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x2c = none := by decide

/-- Project a full `MuslRuntimePlacement pl` down to its standalone CRT subset
    `MuslCrtPlacement pl`. -/
theorem MuslRuntimePlacement.toMuslCrtPlacement {pl : LinkPlacement}
    (hpl : MuslRuntimePlacement pl) : MuslCrtPlacement pl :=
  { toMuslStartupPlacement := hpl.toMuslStartupPlacement
    toMuslInitLibcPlacement := hpl.toMuslInitLibcPlacement
    start_sym := hpl.start_sym }

/-- Construct the existential `MuslStdioIface` for `read` and `write` directly from a verified
    `MuslRuntimePlacement pl` (`(muslRuntimeStdioIface onExit pl hpl).Ctx = muslStdioCtx pl`,
    entailed by `MuslRuntimeCtx pl` via `MuslRuntimeCtx_stdio`). -/
def muslRuntimeStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : MuslRuntimePlacement pl) :
    MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write") :=
  muslStdioIface onExit pl
    hpl.read_sym hpl.write_sym hpl.syscall_cp_sym hpl.syscall_cp_c_sym
    hpl.ndef_syscall_cp_c hpl.syscall_ret_sym hpl.ven_syscall_cp_c
    hpl.ven_read_cp hpl.ven_read_ret hpl.ven_write_cp hpl.ven_write_ret

theorem muslRuntimeStdioIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : MuslRuntimePlacement pl) :
    MuslRuntimeCtx pl ⊢ (muslRuntimeStdioIface onExit pl hpl).Ctx :=
  MuslRuntimeCtx_stdio pl

/-! ## Turnkey `_start → __init_libc → main → exit` Bridge (`musl_execve_start_reaches`) -/

/-- End-to-end CRT entry theorem combining `musl_start_reaches` and `init_libc_sym_ok`: starting at
    `pl.atomAddr startAtom.id` (`_start`) on a fresh `execve(2)` user stack (`phent = 56`, static
    binary with no `PT_TLS` program header), musl initializes globals, TLS, and `TPIDR_EL0`,
    delivers `ErrnoOwn` to `main(argc, argv, envp)`, and exits cleanly via `exit(ret)`. -/
theorem musl_execve_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    {phdrBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslRuntimePlacement pl)
    (hctx : ctx ⊢ MuslRuntimeCtx pl)
    (hcap : max 480 (48 + max 48 mainSpec.stackNeed) ≤ cap)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hmain : AbiCallOk onExit (pl.symAddr "main") ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ ErrnoOwn ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        MuslRuntimeGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslStartCtx pl :=
    Entails.trans hctx (MuslRuntimeCtx_start pl)
  have hctx_init : ctx ⊢ initLibcCtx pl :=
    Entails.trans hctx (MuslRuntimeCtx_initLibc pl)
  have hinit_ok :
      AbiCallOk onExit (pl.symAddr "__init_libc") ctx
        (initLibcSpec pl rb.sp inputs phdrAddr phnum entryAddr phdrBytes oldTp) :=
    AbiCallOk.mono_ctx hctx_init
      (init_libc_sym_ok rb.sp inputs phdrAddr phnum entryAddr phdrBytes oldTp
        hpl.toMuslInitLibcPlacement)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗
      ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
      StackBelow rb.sp cap ∗
      (ptsTo phdrAddr .discarded phdrBytes ∗
        MuslRuntimeGlobalsInit pl ∗
        tpidrOwn .full oldTp) ∗
      R)
    (by sep_cancel)
    ?_
  exact musl_start_reaches
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗
      MuslRuntimeGlobalsInit pl ∗ tpidrOwn .full oldTp)
    (initLibcSpec := initLibcSpec pl rb.sp inputs phdrAddr phnum entryAddr phdrBytes oldTp)
    (mainSpec := mainSpec)
    (postInit := ErrnoOwn)
    (R_main := R_main)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hctx_start
    hpl.toMuslStartupPlacement
    hcap
    hinit_ok
    (fun rb_in _ hx0 hx1 => by
      dsimp only [initLibcSpec, MuslRuntimeGlobalsInit]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, hphnum_lt, hphdr_len, hphdr_bound, hno_tls⟩
        Entails.rfl)
    (fun _ _ _ _ _ _ => by
      dsimp only [initLibcSpec]
      exact sepConj_elim_left _ _)
    hmain
    hmain_x30
    hmain_pre
    hmain_post

end VerifiedLibraries.Musl

end
