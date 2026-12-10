/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process
public import VerifiedLibraries.Musl.Proofs.Start
public import VerifiedLibraries.Musl.Proofs.InitLibc

/-!
# Standalone Musl CRT Startup & Whole-Process Adequacy (`VerifiedLibraries.Musl.Proofs.StartupStandalone`)

- **Layer / Role**: Reusable static C runtime startup/exit bridge (`VerifiedLibraries.Musl`).
- **Purpose**: Decouples the verified musl CRT entry/initialization/shutdown chain
  (`_start` → `_start_c` → `__libc_start_main` → `__init_libc` → `__init_tls` → `main` → `exit` →
  `_Exit`) from optional library heap allocators and optional `read`/`write` stdio wrappers.
  Binaries linked with `--gc-sections` that manage memory directly via `SYS_brk` or `SYS_mmap`
  (with unreferenced or stubbed allocator teardown symbols) or issue raw `svc #0` I/O syscalls
  can discharge whole-process adequacy using only the CRT atoms actually retained by the linker.

## Key Exports

1. **`MuslCrtCtx` / `MuslCrtGlobalsInit` / `MuslCrtPlacement`**:
   Minimal persistent code/GOT context, writable `.data`/`.bss` globals, and `by decide` placement
   side conditions for `_start`, `__libc_start_main`, `__init_libc`, `memset`, TLS setup, and
   `exit`.
2. **`musl_crt_execve_start_reaches`**:
   Position-independent `Reaches` theorem from `pl.atomAddr startAtom.id` through `exit(ret)` under
   `MuslCrtPlacement pl` and `ctx ⊢ MuslCrtCtx pl`.
3. **`musl_crt_elfRunsTo_at` / `musl_crt_elfRunsTo` / `musl_crt_elfRunsTo_brk`**:
   Turnkey whole-process `ElfRunsTo elfBytes pre post oom Program.pureMem` theorems combining
   `elab_static_carve` (`<stem>_parse_ok`, `<stem>_carve_static`) with `musl_crt_execve_start_reaches`:
   - `musl_crt_elfRunsTo` (and granular `musl_crt_elfRunsTo_at g`) delivers
     `MuslCrtInitialResources` (including `vaSlots 3998`, `brkOwn`, `physMem`, `fdCredit`, and
     standard streams) to `main`.
   - `musl_crt_elfRunsTo_brk` carves the unmapped heap-to-stack gap
     `[img.brkStart.toNat, STACK_BASE_MIN)` via `ProofLib.Process.Brk`, delivering
     `MuslCrtInitialResourcesBrk` (`brkOwn img.brkStart img.brkStart ∗
     brkUnmapped img.brkStart.toNat STACK_BASE_MIN ∗ physMem ...`) directly to `main` for
     deterministic zero-filled `SYS_brk` bump or arena allocation.

## Usage Outline

Given `elab_static_carve widget from widgetElfBytes using widgetStaticConfig`:
```lean
obtain ⟨img, hparse, _, hentry, hphdr, hphent, hphnum, hbrk⟩ := widget_parse_ok
exact musl_crt_elfRunsTo_brk
  (pl := widgetBinPl)
  (AppWritableInit := widgetAppGlobalsInit)
  (R_main := fun inputs => ...)
  (outBytes := fun inputs => ...)
  (errBytes := fun _ => [])
  (dq := fun _ => .full)
  (entries := fun inputs => (initFsState inputs).entries)
  hparse hentry hphdr hphent hphnum hbrk
  (fun hp hl => widget_carve_static hp hl)
  ({} : MuslCrtPlacement widgetBinPl)
  (widgetLoadedCtx_extract _)
  (widgetWritableInit_extract _)
  (by decide) widgetPhdrBytes_length (by decide) widgetPhdrBytes_no_pt_tls
  hvalid hstack hmain hmain_x30 hmain_pre hmain_post
```
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-! ## 1. Standalone CRT Context, Globals, & Placement -/

/-- Minimal persistent code-atom and GOT context for musl's CRT startup/exit chain (`muslStartCtx`)
    and `__init_libc` (`initLibcCtx`, including static TLS setup and `memset`), with no dependency
    on `read`/`write` wrappers or library heap allocators. -/
def MuslCrtCtx (pl : LinkPlacement) : SepProp :=
  muslStartCtx pl ∗
  initLibcCtx pl

instance instSepPersistentMuslCrtCtx (pl : LinkPlacement) :
    SepPersistent (MuslCrtCtx pl) := by
  unfold MuslCrtCtx
  infer_instance

theorem MuslCrtCtx_start (pl : LinkPlacement) :
    MuslCrtCtx pl ⊢ muslStartCtx pl :=
  sepConj_elim_left _ _

theorem MuslCrtCtx_initLibc (pl : LinkPlacement) :
    MuslCrtCtx pl ⊢ initLibcCtx pl :=
  sepConj_elim_right _ _

/-- Initial writable `.data` (`__default_stacksize`) and zero-initialized `.bss` globals consumed at
    startup by `__init_libc`. -/
abbrev MuslCrtGlobalsInit (pl : LinkPlacement) : SepProp :=
  initLibcGlobalsInit pl

/-- Pure symbol-resolution, weak-binding, veneer-absence, empty init/fini array, and `.bss`
    address-bound side conditions for the standalone musl CRT startup, `__init_libc`, and `exit`
    chain on `pl : LinkPlacement`. Every field defaults to `by decide` so concrete linked ELF
    placements instantiate `{}` automatically. -/
structure MuslCrtPlacement (pl : LinkPlacement) : Prop extends
    MuslStartupPlacement pl, MuslInitLibcPlacement pl where
  start_sym : pl.symAddr "_start" = pl.atomAddr startAtom.id := by decide

/-! ## 2. Standalone `_start → __init_libc → main → exit` Bridge -/

/-- End-to-end standalone CRT entry theorem combining `musl_start_reaches` and `init_libc_sym_ok`:
    starting at `pl.atomAddr startAtom.id` (`_start`) on a fresh `execve(2)` user stack
    (`phent = 56`, static binary with no `PT_TLS` program header), musl initializes globals, TLS,
    and `TPIDR_EL0`, delivers `ErrnoOwn` to `main(argc, argv, envp)`, and exits cleanly via
    `exit(ret)`. Requires only `MuslCrtPlacement pl` and `ctx ⊢ MuslCrtCtx pl`. -/
theorem musl_crt_execve_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    {phdrBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslCrtPlacement pl)
    (hctx : ctx ⊢ MuslCrtCtx pl)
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
        MuslCrtGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslStartCtx pl :=
    Entails.trans hctx (MuslCrtCtx_start pl)
  have hctx_init : ctx ⊢ initLibcCtx pl :=
    Entails.trans hctx (MuslCrtCtx_initLibc pl)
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
        MuslCrtGlobalsInit pl ∗
        tpidrOwn .full oldTp) ∗
      R)
    (by sep_cancel)
    ?_
  exact musl_start_reaches
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗
      MuslCrtGlobalsInit pl ∗ tpidrOwn .full oldTp)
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
      dsimp only [initLibcSpec, MuslCrtGlobalsInit]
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

/-! ## 3. Turnkey Whole-Process `ElfRunsTo` Adequacy Theorems -/

/-- Remaining initial process resources delivered alongside `ExecveStackLayout` and `ErrnoOwn` to
    `main` after musl CRT startup in the VA-slot world `fullStateWorldAt g`. -/
def MuslCrtInitialResourcesAt (g : VaGranularity) (brkStart : BitVec 64)
    (inputs : ProcessInputs) (AppWritableInit : SepProp) : SepProp :=
  AppWritableInit ∗
  brkOwn brkStart brkStart ∗
  physMem inputs.init.physMemAvail ∗
  fdCredit (FsState.maxOpenFds - 3) ∗
  vaSlotsAt g g.initSupply ∗
  sigAltStackOwn {} ∗
  stdinStream inputs.stdin ∗
  fdOwn 1#64 .full stdioOutFdEntry ∗
  fdOwn 2#64 .full stdioOutFdEntry ∗
  stdoutStream [] ∗
  stderrStream [] ∗
  fsEntries .full (initFsState inputs).entries

/-- Remaining initial process resources delivered alongside `ExecveStackLayout` and `ErrnoOwn` to
    `main` in the default 64 GiB VA-slot world (`vaSlots 3998`). -/
abbrev MuslCrtInitialResources (brkStart : BitVec 64)
    (inputs : ProcessInputs) (AppWritableInit : SepProp) : SepProp :=
  MuslCrtInitialResourcesAt .gib64 brkStart inputs AppWritableInit

/-- Remaining initial process resources delivered alongside `ExecveStackLayout` and `ErrnoOwn` to
    `main` in the `SYS_brk`-ready world (`brkOwn brkStart brkStart ∗
    brkUnmapped brkStart.toNat STACK_BASE_MIN ∗ physMem ...`). -/
def MuslCrtInitialResourcesBrk (brkStart : BitVec 64)
    (inputs : ProcessInputs) (AppWritableInit : SepProp) : SepProp :=
  AppWritableInit ∗
  brkOwn brkStart brkStart ∗
  brkUnmapped brkStart.toNat STACK_BASE_MIN ∗
  physMem inputs.init.physMemAvail ∗
  fdCredit (FsState.maxOpenFds - 3) ∗
  sigAltStackOwn {} ∗
  stdinStream inputs.stdin ∗
  fdOwn 1#64 .full stdioOutFdEntry ∗
  fdOwn 2#64 .full stdioOutFdEntry ∗
  stdoutStream [] ∗
  stderrStream [] ∗
  fsEntries .full (initFsState inputs).entries

/-- Turnkey whole-process `ElfRunsTo` adequacy at VA-slot granularity `g` for static binaries
    linking musl CRT (`MuslCrtPlacement pl`) without library heap allocators or `read`/`write`
    wrapper obligations. -/
theorem musl_crt_elfRunsTo_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pl : LinkPlacement}
    {LoadedCtx WritableInit AppWritableInit : SepProp} [SepPersistent LoadedCtx]
    {phdrVaddr : BitVec 64} {phnum : Nat} {phdrBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {mainSpec : ProcessInputs → AbiSpec}
    {R_main : ProcessInputs → SepProp}
    {outBytes errBytes : ProcessInputs → List (BitVec 8)}
    {dq : ProcessInputs → Dfrac}
    {entries : ProcessInputs → FsPath → Option FsEntry}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr startAtom.id)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = phnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs s0}, ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hpl : MuslCrtPlacement pl)
    (hctx : LoadedCtx ⊢ MuslCrtCtx pl ∗ ptsTo phdrVaddr .discarded phdrBytes)
    (hwritable : WritableInit ⊢ MuslCrtGlobalsInit pl ∗ AppWritableInit)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrVaddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hstack : ∀ inputs, pre inputs → inputs.Valid →
      max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤ 0x5ff000)
    (hmain : ∀ inputs, pre inputs → inputs.Valid →
      AbiCallOk (post inputs) (pl.symAddr "main") LoadedCtx (mainSpec inputs))
    (hmain_x30 : ∀ inputs, pre inputs → inputs.Valid → (mainSpec inputs).FrameX30)
    (hmain_pre : ∀ inputs (sp : BitVec 64) (rb_in : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      (ExecveStackLayout sp inputs phdrVaddr 56 phnum (pl.atomAddr startAtom.id) ∗
        ErrnoOwn ∗
        MuslCrtInitialResourcesAt g img.brkStart inputs AppWritableInit) ⊢
        (mainSpec inputs).pre rb_in ∗ R_main inputs)
    (hmain_post : ∀ inputs (sp : BitVec 64) (rb_in rb_main : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      ((mainSpec inputs).post rb_in rb_main ∗ R_main inputs) ⊢
        ⌜∀ fs : FsState, fs.entries = entries inputs →
          post inputs { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                        signal := none,
                        stdout := outBytes inputs,
                        stderr := errBytes inputs,
                        fs := fs }⌝ ∗
        stdoutStream (outBytes inputs) ∗
        stderrStream (errBytes inputs) ∗
        fsEntries (dq inputs) (entries inputs)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  refine elfRunsTo_of_loadState_reaches_at g hparse hbrk hvalid (fun inputs s0 hpre hload => ?_)
  have hv := hvalid inputs hpre
  rw [hentry]
  refine Reaches.bupd_left
    (world_init_of_carve_static_at g (fun hp hl => hcarve hp hl)
      hparse hentry hphdr hphent hphnum hbrk hv hload) ?_
  have hprops := loadState_state_props hv hbrk hload
  have hsp : s0.sp = execveInitialSp inputs := hprops.2.2.2.1
  have hheadroom : 0x5ff000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hprops.2.2.2.2.2.2.1
  have hcap :
      max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤
        s0.sp.toNat - execveStackBaseNat inputs :=
    Nat.le_trans (hstack inputs hpre hv) hheadroom
  have hctx_dup : LoadedCtx ⊢ LoadedCtx ∗ ptsTo phdrVaddr .discarded phdrBytes :=
    Entails.trans (Entails.of_eq (pers_dup LoadedCtx))
      (sepConj_mono_right LoadedCtx (Entails.trans hctx (sepConj_elim_right _ _)))
  have hctx_crt : LoadedCtx ⊢ MuslCrtCtx pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  refine Reaches.mono_pre
    (P' := LoadedCtx ∗
      regsOwn (initMachineRegs s0.sp) ∗
      ExecveStackLayout s0.sp inputs phdrVaddr 56 phnum (pl.atomAddr startAtom.id) ∗
      StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
      ptsTo phdrVaddr .discarded phdrBytes ∗
      MuslCrtGlobalsInit pl ∗
      tpidrOwn .full 0#64 ∗
      MuslCrtInitialResourcesAt g img.brkStart inputs AppWritableInit)
    (by
      sep_rw [hctx_dup]
      sep_rw [hwritable]
      dsimp only [MuslCrtInitialResourcesAt]
      sep_cancel)
    ?_
  exact musl_crt_execve_start_reaches
    (R := MuslCrtInitialResourcesAt g img.brkStart inputs AppWritableInit)
    (R_main := R_main inputs)
    (outBytes := outBytes inputs)
    (errBytes := errBytes inputs)
    (dq := dq inputs)
    (entries := entries inputs)
    hpl hctx_crt hcap hphnum_lt hphdr_len hphdr_bound hno_tls
    (hmain inputs hpre hv)
    (hmain_x30 inputs hpre hv)
    (fun rb_in hv' hx0 hx1 hx2 => hmain_pre inputs s0.sp rb_in hpre hv' hsp hx0 hx1 hx2)
    (fun rb_in rb_main hcs hv' hx0 hx1 hx2 =>
      hmain_post inputs s0.sp rb_in rb_main hpre hv' hsp hcs hx0 hx1 hx2)

/-- Turnkey whole-process `ElfRunsTo` adequacy in the default 64 GiB VA-slot world (`vaSlots 3998`)
    for static binaries linking musl CRT (`MuslCrtPlacement pl`). -/
theorem musl_crt_elfRunsTo
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pl : LinkPlacement}
    {LoadedCtx WritableInit AppWritableInit : SepProp} [SepPersistent LoadedCtx]
    {phdrVaddr : BitVec 64} {phnum : Nat} {phdrBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {mainSpec : ProcessInputs → AbiSpec}
    {R_main : ProcessInputs → SepProp}
    {outBytes errBytes : ProcessInputs → List (BitVec 8)}
    {dq : ProcessInputs → Dfrac}
    {entries : ProcessInputs → FsPath → Option FsEntry}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr startAtom.id)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = phnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs s0}, ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hpl : MuslCrtPlacement pl)
    (hctx : LoadedCtx ⊢ MuslCrtCtx pl ∗ ptsTo phdrVaddr .discarded phdrBytes)
    (hwritable : WritableInit ⊢ MuslCrtGlobalsInit pl ∗ AppWritableInit)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrVaddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hstack : ∀ inputs, pre inputs → inputs.Valid →
      max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤ 0x5ff000)
    (hmain : ∀ inputs, pre inputs → inputs.Valid →
      AbiCallOk (post inputs) (pl.symAddr "main") LoadedCtx (mainSpec inputs))
    (hmain_x30 : ∀ inputs, pre inputs → inputs.Valid → (mainSpec inputs).FrameX30)
    (hmain_pre : ∀ inputs (sp : BitVec 64) (rb_in : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      (ExecveStackLayout sp inputs phdrVaddr 56 phnum (pl.atomAddr startAtom.id) ∗
        ErrnoOwn ∗
        MuslCrtInitialResources img.brkStart inputs AppWritableInit) ⊢
        (mainSpec inputs).pre rb_in ∗ R_main inputs)
    (hmain_post : ∀ inputs (sp : BitVec 64) (rb_in rb_main : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      ((mainSpec inputs).post rb_in rb_main ∗ R_main inputs) ⊢
        ⌜∀ fs : FsState, fs.entries = entries inputs →
          post inputs { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                        signal := none,
                        stdout := outBytes inputs,
                        stderr := errBytes inputs,
                        fs := fs }⌝ ∗
        stdoutStream (outBytes inputs) ∗
        stderrStream (errBytes inputs) ∗
        fsEntries (dq inputs) (entries inputs)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  musl_crt_elfRunsTo_at .gib64 hparse hentry hphdr hphent hphnum hbrk hcarve hpl hctx hwritable
    hphnum_lt hphdr_len hphdr_bound hno_tls hvalid hstack hmain hmain_x30 hmain_pre hmain_post

/-- Turnkey whole-process `ElfRunsTo` adequacy in the `SYS_brk`-ready world (`brkOwn` +
    `brkUnmapped img.brkStart.toNat STACK_BASE_MIN`) for static binaries linking musl CRT
    (`MuslCrtPlacement pl`) with deterministic `SYS_brk` heap growth. -/
theorem musl_crt_elfRunsTo_brk
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pl : LinkPlacement}
    {LoadedCtx WritableInit AppWritableInit : SepProp} [SepPersistent LoadedCtx]
    {phdrVaddr : BitVec 64} {phnum : Nat} {phdrBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {mainSpec : ProcessInputs → AbiSpec}
    {R_main : ProcessInputs → SepProp}
    {outBytes errBytes : ProcessInputs → List (BitVec 8)}
    {dq : ProcessInputs → Dfrac}
    {entries : ProcessInputs → FsPath → Option FsEntry}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr startAtom.id)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = phnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs s0}, ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hpl : MuslCrtPlacement pl)
    (hctx : LoadedCtx ⊢ MuslCrtCtx pl ∗ ptsTo phdrVaddr .discarded phdrBytes)
    (hwritable : WritableInit ⊢ MuslCrtGlobalsInit pl ∗ AppWritableInit)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrVaddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hstack : ∀ inputs, pre inputs → inputs.Valid →
      max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤ 0x5ff000)
    (hmain : ∀ inputs, pre inputs → inputs.Valid →
      AbiCallOk (post inputs) (pl.symAddr "main") LoadedCtx (mainSpec inputs))
    (hmain_x30 : ∀ inputs, pre inputs → inputs.Valid → (mainSpec inputs).FrameX30)
    (hmain_pre : ∀ inputs (sp : BitVec 64) (rb_in : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      (ExecveStackLayout sp inputs phdrVaddr 56 phnum (pl.atomAddr startAtom.id) ∗
        ErrnoOwn ∗
        MuslCrtInitialResourcesBrk img.brkStart inputs AppWritableInit) ⊢
        (mainSpec inputs).pre rb_in ∗ R_main inputs)
    (hmain_post : ∀ inputs (sp : BitVec 64) (rb_in rb_main : MachineRegs),
      pre inputs → inputs.Valid →
      sp = execveInitialSp inputs →
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp →
      rb_in.x2 = execveEnvpPtr sp inputs →
      ((mainSpec inputs).post rb_in rb_main ∗ R_main inputs) ⊢
        ⌜∀ fs : FsState, fs.entries = entries inputs →
          post inputs { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                        signal := none,
                        stdout := outBytes inputs,
                        stderr := errBytes inputs,
                        fs := fs }⌝ ∗
        stdoutStream (outBytes inputs) ∗
        stderrStream (errBytes inputs) ∗
        fsEntries (dq inputs) (entries inputs)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  refine elfRunsTo_of_loadState_reaches_brk hparse hbrk hvalid (fun inputs s0 hpre hload => ?_)
  have hv := hvalid inputs hpre
  rw [hentry]
  refine Reaches.bupd_left
    (world_init_brk_of_carve_static (fun hp hl => hcarve hp hl)
      hparse hentry hphdr hphent hphnum hbrk hv hload) ?_
  have hprops := loadState_state_props hv hbrk hload
  have hsp : s0.sp = execveInitialSp inputs := hprops.2.2.2.1
  have hheadroom : 0x5ff000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hprops.2.2.2.2.2.2.1
  have hcap :
      max 480 (48 + max 48 (mainSpec inputs).stackNeed) ≤
        s0.sp.toNat - execveStackBaseNat inputs :=
    Nat.le_trans (hstack inputs hpre hv) hheadroom
  have hctx_dup : LoadedCtx ⊢ LoadedCtx ∗ ptsTo phdrVaddr .discarded phdrBytes :=
    Entails.trans (Entails.of_eq (pers_dup LoadedCtx))
      (sepConj_mono_right LoadedCtx (Entails.trans hctx (sepConj_elim_right _ _)))
  have hctx_crt : LoadedCtx ⊢ MuslCrtCtx pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  refine Reaches.mono_pre
    (P' := LoadedCtx ∗
      regsOwn (initMachineRegs s0.sp) ∗
      ExecveStackLayout s0.sp inputs phdrVaddr 56 phnum (pl.atomAddr startAtom.id) ∗
      StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
      ptsTo phdrVaddr .discarded phdrBytes ∗
      MuslCrtGlobalsInit pl ∗
      tpidrOwn .full 0#64 ∗
      MuslCrtInitialResourcesBrk img.brkStart inputs AppWritableInit)
    (by
      sep_rw [hctx_dup]
      sep_rw [hwritable]
      dsimp only [MuslCrtInitialResourcesBrk]
      sep_cancel)
    ?_
  exact musl_crt_execve_start_reaches
    (R := MuslCrtInitialResourcesBrk img.brkStart inputs AppWritableInit)
    (R_main := R_main inputs)
    (outBytes := outBytes inputs)
    (errBytes := errBytes inputs)
    (dq := dq inputs)
    (entries := entries inputs)
    hpl hctx_crt hcap hphnum_lt hphdr_len hphdr_bound hno_tls
    (hmain inputs hpre hv)
    (hmain_x30 inputs hpre hv)
    (fun rb_in hv' hx0 hx1 hx2 => hmain_pre inputs s0.sp rb_in hpre hv' hsp hx0 hx1 hx2)
    (fun rb_in rb_main hcs hv' hx0 hx1 hx2 =>
      hmain_post inputs s0.sp rb_in rb_main hpre hv' hsp hcs hx0 hx1 hx2)

end VerifiedLibraries.Musl

end
