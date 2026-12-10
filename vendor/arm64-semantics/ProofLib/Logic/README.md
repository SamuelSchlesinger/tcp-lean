# `ProofLib/Logic`: Sealed Separation Logic, World Resources, Hoare Judgments, & Syscalls

[`ProofLib/Logic.lean`](../Logic.lean) re-exports the core program-logic surface (`namespace AtomSep`):
- [`Core.lean`](Core.lean): strictly sealed `SepProp`, `Qp` & `Dfrac` ownership, `SepPersistent`, ghost state, machine/OS resource assertions, `ExecAt`, `Reaches`, and orthogonal effect-trace resources & judgments (`effectsOwn`/`effectsIgnored`, `ctTraceOwn`/`ctTraceIgnored`, `syscallTraceOwn`/`syscallTraceIgnored`, `ditOwn`, `memBoundCap`/`memCredits`/`memCreditsUnbounded`/`memSpent`, `EffStep`, `EffExitObs`, `ExecAtEff`, `ReachesEff`).
- [`SepProp.lean`](SepProp.lean): derived BI lemmas (`bupd_bind`, `bupd_frame_mid`, `bupd_sep_pair`, `bupd_sepBig`, `sepImp_refl`/`trans`, `sepExists_mono`/`congr`) and reflected `sepBig : List SepProp → SepProp`.
- [`World.lean`](World.lean): typed little-endian `ptsToU8`..`ptsToU128`, byte-slice & uninit splitting (`ptsTo_split3`, `ptsTo_split_prefix`, `ptsTo_split_byte`, `ptsToU64_pair_eq`, `ptsTo_u64_pair_eq`, `ptsToUninit_split`, `ptsToUninit_split_at`, `ptsToU64_split32`, `ptsToU128_split64`), `codeWordAt`, `codeWordsAt`, and `StackBelow`.
- [`Hoare.lean`](Hoare.lean): fixed-exit `ReachesAt`, register-binding helper `Reaches.with_cur_regs`, and pure/memory/`TPIDR_EL0` `Reaches` steppers in persistent code contexts.
- [`ABI.lean`](ABI.lean): AAPCS64 `AbiSpec`, `AbiFlavor`, `FrameX16`, `FrameX30`, `FrameX18`, `AbiLoopPreserved` / `AbiLoopPreservedFor`, `AbiCallOk`, direct/indirect/tail-call rules, and `x16` linker veneers.
- [`Syscalls.lean`](Syscalls.lean) & [`SyscallsFs.lean`](SyscallsFs.lean): Linux AArch64 `SVC #0` rules in persistent code contexts (paired with [`../Core/SyscallDefs.lean`](../Core/SyscallDefs.lean) and [`../Core/SyscallFsDefs.lean`](../Core/SyscallFsDefs.lean)).
- [`Generic.lean`](Generic.lean): sealed OS-portable separation logic (`SepPropFor`, `ReachesFor`, `ReachesOrRunsForever`, `SafeForHorizon`, `SafeForever`, `AbiSpecFor`, `AbiCallOkFor`) and the Linux instantiation (`linuxWorldModel`, `linuxMachineModel`).

Opt-in ground-DSL bridge modules in `ProofLib/Logic/` (not re-exported by `Logic.lean`):
- [`DslBridge.lean`](DslBridge.lean) (`namespace AtomSep.DslBridge`): exact `Specs.Dsl.Heap` ↔ `GroundHeap` bijection (`toGroundHeap`, `ofGroundHeap`), embeddings (`toDslExact`, `toDslAt`, `GroundPeel`), and `AbiCallOk` adequacy bridges (`abiCallOk_to_subroutine_ok`, `abiCallOk_to_elfLib_subroutineOk`, `abiCallOk_to_elfLib_uniqueSubroutineOk`, `abiCallOk_to_elfLib_rustSubroutineOk`, `abiCallOk_to_subroutine_ok_with`).
- [`DslSymbolLookup.lean`](DslSymbolLookup.lean) (`namespace AtomSep.DslBridge`): fast byte-level kernel checkers for `Specs.Dsl` ELF queries (`fastCheckSymbol` / `findSymbolAddr_of_fastCheckSymbol`, `fastCheckUniqueSym` / `findUniqueSymAddr_of_fastCheckUniqueSym`, `fastCheckRustSym` / `findRustSymAddr_of_fastCheckRustSym`, `fastHasRoSegment` / `elfFrozenDom_of_fastHasRoSegment`, `fastAllFrozenBelow` / `frozenSegments_below_of_fastAllFrozenBelow`).

---

## 1. Sealed `SepProp`, Connectives, & Fractional Ownership (`Qp`, `Dfrac`)

### Strict Iris Sealing (`SepProp`)

```lean
structure SepProp where
  private mk ::
  private raw : Iris.UPred WorldUR
```

`Iris` is imported **privately** inside [`Core.lean`](Core.lean). User modules have zero `Iris` imports and **cannot** `unfold SepProp` (attempting `unfold SepProp` fails immediately). Always reason through `AtomSep` (`ProofLib`) lemmas and [`Sep/`](../Sep/README.md) tactics.

### Separation-Logic Notations & Connectives (`open AtomSep`)

| Syntax | Underlying Constant | Meaning & Notes |
|---|---|---|
| `emp` | `AtomSep.emp` | Empty spatial assertion (`emp ∗ P = P`) |
| `⌜φ⌝` | `AtomSep.pure φ` | Affine pure `Prop` lifted to `SepProp` (`⌜True⌝ = emp`, `(⌜φ⌝ ∗ ⌜ψ⌝) = ⌜φ ∧ ψ⌝`) |
| `P ∗ Q` | `AtomSep.sepConj P Q` | Separating conjunction (`infixr:60`, AC instances registered; prefer `by sep_perm` over `ac_rfl`) |
| `P -∗ Q` | `AtomSep.sepImp P Q` | Magic wand (`infixr:55`; `sepImp_intro`, `sepImp_elim`, `sepImp_mp`, `reframe_wand_ac`) |
| `P ∧ₛ Q` | `AtomSep.sepAnd P Q` | Non-separating conjunction (`infixr:62`) |
| `P ∨ₛ Q` | `AtomSep.sepOr P Q` | Disjunction (`infixr:58`; step via `sym_split_or`, `sym_or_left`, `sym_or_right`) |
| `∃ₛ x y, P` | `AtomSep.sepExists` | Existential quantifier (`sepExists_intro Φ wit` takes motive `Φ : α → SepProp` **first**, then witness `wit`!) |
| `∀ₛ x y, P` | `AtomSep.sepForall` | Universal quantifier (`sepForall_intro`, `sepForall_elim`) |
| `□ P` | `AtomSep.pers P` | Persistence modality (`pers_dup : [SepPersistent P] → P = (P ∗ P)`) |
| `\|==> P` | `AtomSep.bupd P` | Frame-preserving basic update modality (`prefix:70`, absorbed into `ExecAt` / `Reaches` via `Reaches.bupd_left`, `Reaches.bupd_in_pre`, `Reaches.bupd_elim_pre`, `ExecAt.bupd_in_pre`, or interactively via `sym_bupd`) |
| `P ⊢ Q` | `AtomSep.Entails P Q` | Separation-logic entailment (`Prop`, `infix:50`; `Entails.rfl`, `Entails.trans`, `Entails.antisymm`, `Entails.of_eq`) |

**Persistent assertions (`SepPersistent P`)**: `emp`, `⌜φ⌝`, `□ P`, `codeAt`, `codeWordAt`, `codeWordsAt`, `CodeAtomLoaded`, `RODataAtomLoaded`, `GotSlotFrozen`, `VeneerLoaded`, `ptsTo addr .discarded bs`, `tpidrOwn .discarded tp`, `fdOwn fd .discarded e`, `fsEntries .discarded m`, `ghostAgreeBytes`, and `∗`-products of persistent assertions (`sep_perm`, `sep_cancel`, and `sep_rw` duplicate `[SepPersistent]` atoms automatically).

### Positive Fractions (`Qp`) & Discardable Ownership (`Dfrac`)

> **Exact spelling & constructor warning:** Write **`Dfrac`** (lowercase `f`, **never** `DFrac`) and **`Qp.full`** (**never** `Qp.one`). `Dfrac` has **only two constructors**: `.own (q : Qp)` and `.discarded` (there is **no** `.frac` constructor; `Dfrac.full` is an `abbrev` for `Dfrac.own Qp.full`).

```lean
structure Qp where
  val : Rat
  pos : 0 < val

-- Key Qp constants & lemmas:
Qp.full : Qp                        -- 1
Qp.half : Qp                        -- 1/2
Qp.add (q1 q2 : Qp) : Qp            -- q1 + q2 (HAdd instance)
Qp.div2 (q : Qp) : Qp               -- q / 2
Qp.full_eq_half_add_half : Qp.full = Qp.half + Qp.half
Qp.eq_div2_add_div2 (q : Qp) : q = q.div2 + q.div2

inductive Dfrac where
  | own (q : Qp)                    -- Exclusive when q = Qp.full; shared read-only for 0 < q < 1
  | discarded                       -- Permanently frozen read-only ([SepPersistent])

abbrev Dfrac.full : Dfrac := Dfrac.own Qp.full
```

**Splitting, joining, & freezing fractions cleanly:**
- Split any `.own q` into two equal halves: `rw [ptsTo_halve addr q bs]` (`ptsTo addr (.own q) bs = (ptsTo addr (.own q.div2) bs ∗ ptsTo addr (.own q.div2) bs)`), or split `.full` into halves via `rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half, ptsTo_split_own]`.
- Rejoin matching halves: `rw [← ptsTo_split_own]` (after proving `bs1 = bs2` via `ptsTo_agree` if needed).
- Permanently freeze read-only data: `sep_apply (ptsTo_persist addr dq bs)` (`ptsTo addr dq bs ⊢ |==> ptsTo addr .discarded bs`).
- Reclaim exclusive initialized bytes back to uninitialized memory: `sym_bupd (ptsTo_uninit_of_full addr bs)` (or `sep_apply (ptsTo_uninit_of_full addr bs)`):
  ```lean
  theorem ptsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
      ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length
  ```
- **VA bounds, disjointness, & non-null (`≠ 0#64`) on `ptsTo` / `ptsToUninit`**:
  ```lean
  theorem ptsTo_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
      ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝
  theorem ptsToUninit_va_bound {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
      ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ USER_VA_LIMIT⌝
  ```
  Extract directly in `Reaches` via `apply Reaches_ptsTo_va_bound hne; intro hva` / `apply Reaches_ptsToUninit_va_bound hpos; intro hva` (and non-overlap via `ptsToUninit_disjoint_{ptsTo,uninit,protNone}` / `ptsTo_disjoint_protNone`). **Non-null warning:** `ptsTo` and `ptsToUninit` guarantee `addr.toNat + len ≤ USER_VA_LIMIT` (`2^48`), **not** `addr ≠ 0#64` (there is no `ptsTo_ne_zero` / `ptsToUninit_ne_zero` lemma in [`Core.lean`](Core.lean)) — carry `⌜ptr ≠ 0#64⌝` explicitly from `mallocAbiSpec`, `mmap`, or caller preconditions.

---

## 2. Complete `World` Resource Table

| Resource / Type | Signature (`namespace AtomSep`) | Ownership & Purpose |
|---|---|---|
| `SimdRegs` | `structure SimdRegs` (`v0 .. v31 : BitVec 128`) | 32-entry 128-bit SIMD/FP register bank ([`../BV/Regs.lean`](../BV/Regs.lean)) |
| `MachineRegs` | `structure MachineRegs` (`x0..x30`, `sp`, `pstate`, `fpsr`, `simd`) | Architectural register bank (excluding `pc`, which is external in `ExecAt`/`Reaches`) |
| `regsOwn` | `regsOwn (rb : MachineRegs) : SepProp` | Exclusive ownership of all GPRs, `sp`, `pstate` (`NZCV`), `fpsr`, and `simd` |
| `tpidrOwn` | `tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepProp` | Thread pointer `TPIDR_EL0` (`MRS`/`MSR`; TLS `errno` lives in `ptsTo` at an offset from `tp`) |
| `ptsTo` | `ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp` | Mapped `Perm.rw` (or `.ro`/`.rw` when `.discarded`) byte slice `[addr, addr + bs.length)` |
| `ptsToU8`..`ptsToU128` | `ptsToU8/U16/U32/U64/U128 addr dq v : SepProp` | `@[expose]` little-endian wrappers around `ptsTo addr dq (leBytes* v)` ([`World.lean`](World.lean)) |
| `ptsToUninit` | `ptsToUninit (addr : BitVec 64) (len : Nat) : SepProp` | Exclusive writable `Perm.rw` range with arbitrary unspecified bytes |
| `ptsToLazyFree` | `ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepProp` | Exclusive `Perm.rw` range after `madvise(MADV_FREE)` (must be written before deterministic read) |
| `protNoneRange` | `protNoneRange (addr : BitVec 64) (len : Nat) : SepProp` | Reserved `Perm.protNone` VMA address range (`mmap` guard / uncommitted arena pages) |
| `anonRange` | `anonRange (addr : BitVec 64) (len : Nat) : SepProp` | Anonymous `mmap` VMA provenance token required by `mremap` / `madvise(MADV_DONTNEED\|MADV_FREE\|MADV_WIPEONFORK)` |
| `codeAt` / `codeWordAt` | `codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp` | Persistent `Perm.rx` executable instruction bytes (`codeWordAt`, `codeWordsAt`) |
| `StackBelow` | `StackBelow (sp : BitVec 64) (cap : Nat) : SepProp` | `@[expose]` `⌜cap ≤ sp.toNat⌝ ∗ ptsToUninit (sp - cap) cap` downward stack capacity |
| `CalleeSavedAt` | `CalleeSavedAt (base : BitVec 64) (vals : List (BitVec 64)) : SepProp` | Contiguous spilled 64-bit register slots on stack ([`../Sep/StackFrame.lean`](../Sep/StackFrame.lean)) |
| `memPool` | `memPool (m : Memory) (dom : BitVec 64 → Bool) : SepProp` | Initial raw memory pool carved into atoms during `ElfInit` / `StaticCarve` |
| `physMem` | `physMem (bytes : Nat) : SepProp` | Additive physical RAM budget token consumed by `brk`/`mmap`/`mprotect` and refunded by `munmap`/`MADV_DONTNEED` (`physMem_add`) |
| `vaSlotsAt` / `vaSlots` | `vaSlotsAt (g : VaGranularity) (k : Nat) : SepProp` | Supply of free anonymous-`mmap` VA slots (`VaGranularity`: `.gib64` = 64 GiB / `2^36` default `vaSlots`, `.gib2` = 2 GiB / `2^31`, `.gib1` = 1 GiB / `2^30`, `.mib512` = 512 MiB / `2^29`, `.mib256` = 256 MiB / `2^28`, `.mib64` = 64 MiB / `2^26`; `vaSlotsAt_add`) |
| `vmaTokenAt` / `vmaToken` | `vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : SepProp` | Active VMA slot token returned by `mmap_anon_*_vma` and reclaimed into `vaSlotsAt` on full `munmap` |
| `brkOwn` | `brkOwn (brkStart brk : BitVec 64) : SepProp` | Exclusive ownership of current program break `(s.brkStart, s.brk)` |
| `brkUnmapped` | `brkUnmapped (lo hi : Nat) : SepProp` | Exclusive unmapped `[lo, hi)` gap above `brk` for deterministic `SYS_brk` growth ([`../Process/Brk.lean`](../Process/Brk.lean)) |
| `exclFuel` | `exclFuel (k : Nat) : SepProp` | Spurious-failure fuel for `STXR*`/`STLXR*` loops (introduced anywhere via `Reaches.intro_exclFuel`) |
| `fdOwn` | `fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepProp` | Open file descriptor table entry (`fd ≥ 3` dynamic files) |
| `fdCredit` | `fdCredit (k : Nat) : SepProp` | Free dynamic FD slot supply consumed by `openat` and refunded by `close` (`fdCredit_add`) |
| `stdinStream` | `stdinStream (bs : List (BitVec 8)) : SepProp` | Remaining unread bytes on FD `0` |
| `stdoutStream` / `stderrStream` | `stdoutStream` / `stderrStream (bs : List (BitVec 8)) : SepProp` | Bytes appended so far to FD `1` / FD `2` |
| `fsEntries` | `fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepProp` | In-memory filesystem path table (`fsEntries_split_own`, `fsEntries_persist`) |
| `sigActionsOwn` / `sigAltStackOwn` | `sigActionsOwn acts` / `sigAltStackOwn sas : SepProp` | Signal handler table (`BitVec 32 → SigAction`) and alternate signal stack |
| `sigMaskOwn` / `sigPendingOwn` | `sigMaskOwn (mask : BitVec 64)` / `sigPendingOwn (pend : BitVec 64) : SepProp` | Blocked signal mask (`rt_sigprocmask`) and pending signal bitmask (`tkill` / `SIGABRT` delivery) |
| `effectsOwn` | `effectsOwn (eff : List Effect) : SepProp` | Exclusive ownership of the emitted effect trace so far for `ExecAtEff` / `ReachesEff` proofs |
| `stopAllowed` | `stopAllowed (onStop : State → Prop) : SepProp` | Persistent excused-stop / partial-correctness token (`ExecAt.stop_here`, `ExecAt.stop_regs`, `ExecAt.stop_ptsTo`, `Reaches.stop_diverge_loop_*`, and partial-correctness loops `Reaches.partial_loop_here` / `Reaches.partial_loop_here_partialStop` under `partialStop onExit`; `[SepNoStop P]` intentionally has **no** instance for `stopAllowed`) |
| Ghost state | `ghostExclNat`, `ghostExclBytes`, `ghostAgreeBytes`, `ghostDfracNat`, `ghostDfracBytes`, `ghostNatMapAuth`, `ghostNatMapFrag` | Ghost tokens indexed by `γ : GName` (`Nat`), allocated/updated via `\|==>` (`ghost*_alloc`, `ghost*_update`) |

> **Common name redirects (do not guess non-existent names):**
> - Virtual-address slot credit is **`vaSlots`** / **`vaSlotsAt`** (not `vmCredit`).
> - Program-break state is **`brkOwn brkStart brk`** + **`brkUnmapped lo hi`** (not `brkStartAt` / `brkAt`).
> - Filesystem state is whole-map **`fsEntries dq entries`** (not per-path `fsEntryAt`).
> - There is **no** `AtomSep.ErrnoOwn` primitive; C/Rust TLS `errno` is an ordinary `ptsToU32` slot at a runtime-specific offset from `tp` (`tpidrOwn`).

---

## 3. Program Logic: `ExecAt`, `Reaches`, `ReachesAt`, & `AbiCallOk`

### Continuation-Passing Total Correctness (`ExecAt`, `Reaches`, `ReachesAt`)

```lean
def ExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : SepProp

def Reaches (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  (P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc

@[expose] def ReachesAt (onExit : ProcessOutcome → Prop) (pc nextPc : BitVec 64)
    (P Q : SepProp) : Prop :=
  Reaches onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)
```

`Reaches onExit pc P post` is total correctness with built-in framing and continuation exit: starting from `pc` in any state satisfying `P`, execution under `Program.pureMem` (with relational non-deterministic Linux syscalls) either **terminates the process cleanly** satisfying `onExit` (e.g., via `SYS_exit_group` or expected `SIGABRT`), or **reaches some `pc'`** in a state satisfying `post pc'` with all framed spatial resources intact.

**Essential `Reaches` Structural Combinators:**
- **Reflexivity & Cuts**: `Reaches.refl`, `Reaches.refl_post`, `Reaches.bind`, `Reaches.bind_at`, `Reaches.trans`, `Reaches.cut_at`, `Reaches.cut_at_off`
- **Framing & Consequence**: `Reaches.frame`, `Reaches.frame_left`, `Reaches.mono_pre`, `Reaches.mono_post`, `Reaches.conseq`, `Reaches.dupl_pers`
- **Pure, Existential, Disjunctive, & `bupd`**: `Reaches.pure_left`, `Reaches.assert_pure`, `Reaches.exists_left`, `Reaches.false_left`, `Reaches.or_left`, `Reaches.bupd_left`, `Reaches.bupd_in_pre` (`_left`), `Reaches.bupd_elim`, `Reaches.bupd_elim_pre` (`_right`), `Reaches.bupd_post` (with matching `ExecAt.bupd_left`, `ExecAt.bupd_in_pre` (`_left`), `ExecAt.bupd_elim`, `ExecAt.bupd_elim_pre` (`_right`); use `sym_bupd` in [`../SymExec/README.md`](../SymExec/README.md) interactively), `Reaches.materialize_uninit`, `Reaches.intro_exclFuel`
- **Loops & Whole-Process Exit**: `Reaches.loop (measure : α → Nat)`, `Reaches.loop_wf`, `Reaches.of_execAt`, `Reaches.to_execAt`, `Reaches.ret`

### Effect-Trace Judgments (`effectsOwn`, `ExecAtEff`, `ReachesEff`)

For specifications that constrain the emitted `List Effect` trace (`ElfRunsTo ... (tracePost := ...)`, `ElfConstantTime`, `ElfSyscallEquiv`), [`Core.lean`](Core.lean) provides trace-tracking counterparts of `ExecAt` and `Reaches`:
- **Assertions & Judgments**: `effectsOwn (eff : List Effect) : SepProp`, `ditOwn (dq : Dfrac) (dit : Bool) : SepProp` (`ditOwn_persist`, `ditOwn_agree`, `SepPersistent (ditOwn .discarded b)`), `ExecAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) : SepProp`, and `ReachesEff onExit pc P post : Prop`.
- **Structural & Step Rules**: `ExecAtEff.{bupd, bupd_left, mono, pure_left, exists_left, frame_drop, step_sys_exit}` and `ReachesEff.{of_exec, to_exec, refl, conseq, frame, frame_l, bind, bind_at, pure_left, exists_left, bupd_left, step_msr_dit_imm, step_pure_instr, step_pure_instr_no_syscall, step_mem_read, step_mem_write, step_sys_write_stdout, step_sys_read_stdin, step_sys_read_stdin_ptsTo}`.
- **Whole-ELF Adequacy**: `elf_loadState_adequacy_eff` (default `.gib64` VA slots) and `elf_loadState_adequacy_eff_at (g : VaGranularity)` seed `fullStateWorldAt g s0 ∗ ditOwn .full false ∗ effectsOwn []` (`PSTATE.DIT = 0` at `execve`) and discharge `ProcessRunsTo` with an arbitrary `tracePost : ProcessOutcome → List Effect → Prop`.

### Materializing Uninitialized Memory (`materialize_uninit`) & `ptsTo_uninit_of_full`

Use `materialize_uninit` whenever machine code reads or partially overwrites a `ptsToUninit` slice (e.g., sub-word store, struct padding read, or `memcpy` source), and `ptsTo_uninit_of_full` to forget concrete bytes back to `ptsToUninit` before `free` or `sym_stack_free`:

```lean
theorem Reaches.materialize_uninit {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ R) post

theorem ExecAt.materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ ExecAt onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAt onExit pc
```

- **1-line `Reaches` usage**: `apply Reaches.materialize_uninit addr len; intro bs hbs` (after `sep_perm`-pulling `ptsToUninit addr len` to the front of `pre`).
- **1-line `ExecAt` usage**: `apply ExecAt.materialize_uninit addr len; intro bs hbs`.
- **Reclaim initialized bytes**: `sym_bupd (ptsTo_uninit_of_full addr bs)` (for `ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length`), or typed scalar helpers `AtomSep.IPM.ptsToU{8,16,32,64,128}_to_uninit` in [`../IPM/Memory.lean`](../IPM/Memory.lean). Combine two updates across `∗` with `bupd_sep_pair` (`SepProp.lean`), and split multi-part byte slices with `ptsTo_split3`, `ptsTo_split_prefix`, and `ptsToU64_pair_eq` (`World.lean`).
- **Extract upper VA bound in `Reaches`**: `apply Reaches_ptsToUninit_va_bound hpos; intro hva` (or `Reaches_ptsTo_va_bound hne`); remember non-null `addr ≠ 0#64` must be carried as a pure fact rather than derived from `ptsTo`/`ptsToUninit`.

### AAPCS64 Subroutine Contracts (`AbiSpec`, `AbiCallOk`, `CalleeSavedPreserved`)

```lean
structure AbiSpec where
  stackNeed : Nat := 0
  pre       : MachineRegs → SepProp
  post      : MachineRegs → MachineRegs → SepProp

@[expose] def AbiSpec.FrameX16 (spec : AbiSpec) : Prop :=
  (∀ rb v, spec.pre { rb with x16 := v } = spec.pre rb) ∧
  (∀ rb rb' v, spec.post { rb with x16 := v } rb' = spec.post rb rb')

@[expose] def AbiSpec.FrameX30 (spec : AbiSpec) : Prop :=
  (∀ rb v, spec.pre { rb with x30 := v } = spec.pre rb) ∧
  (∀ rb rb' v, spec.post { rb with x30 := v } rb' = spec.post rb rb')

@[expose] def AbiCallOk (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) (spec : AbiSpec) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat),
    rb.spAligned = true →
    spec.stackNeed ≤ cap →
    Reaches onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp cap ∗
          spec.post rb rb')
```

- **Always prove `FrameX16` and `FrameX30`** (`⟨fun _ _ => rfl, fun _ _ _ => rfl⟩`, or synthesize in bulk with `#derive_abi_frames` from [`../ABI/FrameAuto.lean`](../ABI/FrameAuto.lean)) alongside every `AbiSpec`: `BL` mutates `x30` before reaching `entry` (`FrameX30`), and linker veneers clobber `x16` (`FrameX16`). For platforms or binaries that reserve `x18` as a fixed platform register, [`ABI.lean`](ABI.lean) also provides **`AbiSpec.FrameX18`** and parameterizes callee-saved preservation by **`AbiFlavor`** (`.sysv` default vs. `.fixedX18`, via `CalleeSavedPreservedFor` and **`AbiLoopPreservedFor`**).
- **Standard proof entry**: `apply AbiCallOk.of_exact_stack; intro rb0 hsp` reduces universal `∀ cap ≥ spec.stackNeed` to exact `StackBelow rb0.sp spec.stackNeed` (or use `sym_open_inv`).
- **`x8` indirect-result (`sret`) contracts**: `AbiCallOkSret`, `AbiSpec.sretUninit`, and `AbiSpec.sretBytes` live in [`../ABI/Sret.lean`](../ABI/Sret.lean) (see [`../ABI/README.md`](../ABI/README.md)).

### `CalleeSavedPreserved` (20 Fields — `x30` Is Excluded!)

```lean
structure CalleeSavedPreserved (pre post : MachineRegs) : Prop where
  x19_eq .. x29_eq : post.x19 = pre.x19 := by rfl  -- 11 GPRs (note: x29 is FP!)
  sp_eq            : post.sp  = pre.sp  := by rfl  -- 1 stack pointer
  d8_eq  .. d15_eq : post.simd.v8.truncate 64 = pre.simd.v8.truncate 64 := by rfl -- 8 low-64 SIMD regs
```

- **Total fields: `11 + 1 + 8 = 20`** (`CalleeSavedPreserved.refl`, `CalleeSavedPreserved.trans`; flavor-parameterized via `CalleeSavedPreservedFor flavor`, which adds `post.x18 = pre.x18` when `flavor = .fixedX18`).
- **`x30` (`LR`) is NOT in `CalleeSavedPreserved`!** Non-leaf functions overwrite `x30` on every `BL` and restore it from the stack before `RET`; for leaf loops and mid-function `Reaches` helpers that return via `RET` without reloading `x30` from the stack, use **`AbiLoopPreserved pre post`** (`extends CalleeSavedPreserved pre post` with `x30_eq : post.x30 = pre.x30 := by rfl`; combinators `AbiLoopPreserved.refl`, `.trans`, `.of_cs_x30`, `.toCalleeSaved`, `abiLoopPreserved_with_x16_left`) or **`AbiLoopPreservedFor flavor pre post`** (`.refl`, `.trans`, `.of_cs_x30`, `.toCalleeSaved`, `.toSysv`, `.x18_eq`, `abiLoopPreservedFor_with_x16_left`), or carry the spilled stack slot holding `rb0.x30` explicitly.
- Upper 64-bit halves of `v8..v15`, all of `v0..v7` and `v16..v31`, and `x0..x18` (including `x8` `sret` and `x16`/`x17` IP0/IP1; except `x18` under `AbiFlavor.fixedX18`) are caller-saved.

---

## 4. Linux AArch64 `SVC #0` Syscall Rules

Syscall constants (`SYS_*`, `MAP_*`, `PROT_*`, `MADV_*`, `O_*`, `LINUX_SIG*`, `E*`) are defined in [`../Core/SyscallDefs.lean`](../Core/SyscallDefs.lean) and [`../Core/SyscallFsDefs.lean`](../Core/SyscallFsDefs.lean). Persistent-context `Reaches` steppers (`ctx ⊢ codeWordAt pc svc0InstrWord`) live in [`Core.lean`](Core.lean), [`Syscalls.lean`](Syscalls.lean), and [`SyscallsFs.lean`](SyscallsFs.lean):

| Syscall Family | Key Theorems (`AtomSep.ExecAt.*` / `AtomSep.Reaches.*`) | Required Spatial Resources |
|---|---|---|
| Process exit (`93`, `94`) | `ExecAt.step_sys_exit`, `Reaches.step_sys_exit` | `regsOwn`, `stdoutStream`, `stderrStream`, `fsEntries` |
| `SIGABRT` delivery (`130`, `135`) | `ExecAt.step_sys_tkill_sigabrt_deliver`, `ExecAt.step_sys_rt_sigprocmask_deliver_sigabrt` (`_old`) | `sigActionsOwn` (`SIG_DFL`), `sigMaskOwn` (`SIGABRT` unblocked), `sigPendingOwn`, `stdoutStream`, `stderrStream`, `fsEntries` |
| Signal mask & handlers (`132`, `134`, `135`) | `Reaches.step_sys_rt_sigaction_*_in_ctx`, `step_sys_rt_sigprocmask_*_in_ctx`, `step_sys_sigaltstack_*_in_ctx` | `sigActionsOwn`, `sigMaskOwn`, `sigPendingOwn`, `sigAltStackOwn` |
| `brk` (`214`) | `Reaches.step_sys_brk_query_in_ctx`, `step_sys_brk_in_ctx` (`_at`), plus deterministic growth in [`../Process/Brk.lean`](../Process/Brk.lean) | `brkOwn`, `physMem` (plus `brkUnmapped` for deterministic growth) |
| Anonymous `mmap` / `mprotect` / `munmap` / `mremap` / `madvise` | `Reaches.step_sys_mmap_anon_*_in_ctx`, `step_sys_mmap_anon_rw{,_zero}_vma_large_at_in_ctx`, `step_sys_mmap_fixed_*_in_ctx`, `step_sys_mprotect_*_in_ctx`, `step_sys_munmap_*_in_ctx`, `step_sys_munmap_vma_exact_at_in_ctx`, `step_sys_mremap_maymove_*_in_ctx`, `step_sys_mremap_maymove_vma_large_at_in_ctx`, `step_sys_mremap_shrink_zero_in_ctx`, plus [`../Process/MmapFixed.lean`](../Process/MmapFixed.lean) | `vaSlotsAt` / `vaSlots`, `vmaTokenAt` / `vmaToken`, `physMem`, `protNoneRange`, `anonRange`, `ptsToLazyFree` |
| Stdio & `writev` (`63`, `64`, `66`) | `Reaches.step_sys_read_stdin*`, `step_sys_write_stdout*`, `step_sys_write_stderr*`, `step_sys_writev_{stdout,stderr,file}_in_ctx` | `stdinStream`, `stdoutStream`, `stderrStream`, `ptsTo` / `ptsToUninit` |
| File I/O (`56`, `57`, `62`, `80`, `25`, `29`) | `Reaches.step_sys_openat_{rdonly,enoent,wronly_creat_trunc}_in_ctx`, `step_sys_close_in_ctx`, `step_sys_read_file*_in_ctx`, `step_sys_write_file_in_ctx`, `step_sys_lseek_*_in_ctx`, `step_sys_fstat_*_in_ctx`, `step_sys_fcntl_*_in_ctx`, `step_sys_ioctl_file_in_ctx` | `fsEntries`, `fdOwn`, `fdCredit`, `ptsTo` / `ptsToUninit` |
| Entropy, clock, poll, TID, futex (`278`, `113`, `73`, `98`, `172`, `178`) | `Reaches.step_sys_getrandom{,_uninit,_zero}_in_ctx`, `step_sys_clock_gettime*_in_ctx`, `step_sys_ppoll_*_in_ctx`, `step_sys_tid`, `step_sys_futex_wake_private{,_in_ctx}` | `ptsTo` / `ptsToUninit` (none beyond `regsOwn` for `_zero` / `_tid` / `_futex_wake_private`) |
