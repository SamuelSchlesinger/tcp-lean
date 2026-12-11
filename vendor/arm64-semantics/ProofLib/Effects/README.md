# `ProofLib/Effects`: Constant-Time, Memory-Access Bounds, & Syscall-Equivalence Proof Library

[`ProofLib/Effects.lean`](../Effects.lean) (`namespace AtomSep.Effects`) provides the untrusted verification infrastructure for proving effect-trace security and resource properties over `Arm64.Trusted.Process` (`ElfConstantTime`, `ElfSyscallEquiv`, and `ElfRunsTo` with `memAccessBytes` bounds).

## Module Map

| File | Purpose |
|---|---|
| [`Theory.lean`](Theory.lean) | Pure algebraic laws (`StepsTrace`, `ctTrace?`, `ctTraceEquiv`, `syscallTrace`, `memAccessBytes`), instruction-level classification (`isCtPureNoEff`, `isZeroMemNoSvc`), and whole-binary reduction theorems (`elfConstantTime_of_exists_ctTrace`, `elfSyscallEquiv_of_runsTo`, `loadState_public_eq`) |
| [`Hoare.lean`](Hoare.lean) | Weakest precondition `WpAtEff` (`ElimBupd` IPM integration), `ReachesEffAt`, persistent mode contexts (`ctModeCtx`, `ctUnboundedCtx`, `memOnlyCtx`, `syscOnlyCtx`), full-ISA pure/`UDIV`/`SDIV`/`MSR DIT`/`MRS TPIDR_EL0`/load/store/syscall steppers, and loop combinators (`ct_nat_loop`, `mem_nat_loop`, `ct_mem_nat_loop`) |
| [`ABI.lean`](ABI.lean) | Persistent traced procedure contracts (`FnSpecEffAt`, `SymFnSpecEff`), existential constant-time procedure contracts (`CtFnSpecAt`), `CallSpec` decorators (`withMemBound`, `withMemExact`, `withCt`, `withCtMemExact`), and direct `BL`/`RET` rules |
| [`Process.lean`](Process.lean) | Mode-specialized whole-ELF adequacy bridges (`elf_adequacy_ct_unbounded`, `elf_adequacy_ct_memBound`, `elf_adequacy_memBound`, `elf_adequacy_sysc`, `elfConstantTime_of_exec_ct`, `elfRunsTo_memBound_of_exec`, `elfRunsTo_memExact_of_exec`, `elfSyscallEquiv_of_exec`) |
| [`Tactics.lean`](Tactics.lean) | Persistent-`codeAt` region steppers (`*_ctx`) and pure evaluator normalization (`eff_eval`) |

## Orthogonal Effect-Channel Resources

Every traced proof starts from `ExecAtEff` / `ReachesEff` ([`../Logic/Core.lean`](../Logic/Core.lean)) with five orthogonal, sealed separation-logic channels:

| Channel | Exclusive / Linear Resource | Persistent / Ignored Resource | Purpose |
|---|---|---|---|
| Raw trace | `effectsOwn eff` | `effectsIgnored` | Exact `List Effect` prefix (discard when using projected channels) |
| Constant-time | `ctTraceOwn ct` | `ctTraceIgnored` | Projected `ctTrace? eff = some ct` (rules out `.varTime`) |
| Syscalls | `syscallTraceOwn st` | `syscallTraceIgnored` | Projected `syscallTrace eff = st` (non-syscall steps frame automatically) |
| `PSTATE.DIT` | `ditOwn (.own q) d` | `ditOwn .discarded d` | Architectural data-independent timing bit (splittable, persistable) |
| Memory bytes | `memCredits k`, `memSpent k` | `memBoundCap B`, `memCreditsUnbounded` | Splittable byte credits (`memCredits (a + b) = memCredits a ∗ memCredits b`), spent receipts (`k ≤ memAccessBytes eff`), and cap witness (`memAccessBytes eff ≤ B`) |

## Choosing a Proof Mode

- **Constant-time only (`ElfConstantTime`)**: enter `ctUnboundedCtx` (`elf_adequacy_ct_unbounded`), enable `PSTATE.DIT = 1` (`step_msr_dit_ct`), and compose loops with `ct_nat_loop` and subroutines with `CtFnSpecAt` (whose `∀ pub, ∃ ctDelta, ∀ sec ct0` quantifier order enforces secret-independence without manually writing shadow trace lists).
- **Memory-access upper or exact bounds (`memAccessBytes tr ≤ B` or `= B`)**: enter `memOnlyCtx` (`elf_adequacy_memBound`), pay `memCredits k` only on memory loads, stores, and memory-touching syscalls (pure ALU/branch steps spend 0 credits and require no `ditOwn`), drop `memSpent k` for upper bounds or accumulate it via `memSpent_add` alongside `memBoundCap B` for exact counts (`EffExitObs.memExact B`).
- **Joint constant-time + memory bounds**: enter `ctModeCtx` (`elf_adequacy_ct_memBound`), combine `ct_mem_nat_loop` / `CallSpec.withCtMemExact`, and observe both at exit via `(EffExitObs.ct ct).sep (EffExitObs.memExact B)`.
- **Syscall-trace equivalence (`ElfSyscallEquiv`)**: enter `syscOnlyCtx` (`elf_adequacy_sysc`); non-syscall instructions frame `syscallTraceOwn st` untouched, and `SVC #0` syscalls append to `st`.
