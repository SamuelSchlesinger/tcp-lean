# `CaseStudies/Hashbrown`: Rust `hashbrown` v0.17.1 Whole-Binary CLI Verification

Whole-binary CLI verification campaign for [`hashbrown` v0.17.1](../../../third_party/hashbrown-0.17.1)
under the `AtomSep` (`ProofLib`) plan
(Phase 3: Vertical Slices, Slice 3).

## Preserved Trusted & Implementation Files

- [`Spec/Top.lean`](Spec/Top.lean) (`Role::Spec`): Frozen whole-binary ELF specification
  (`HashbrownCliUniversalStmt`, `HashbrownCliPost`, `HashbrownStdinBudget`, `evalLines`,
  `parseCommand`, `splitLines`) over [`Implementation/hashbrown_cli.elf`](Implementation/hashbrown_cli.elf).
- [`Spec.lean`](Spec.lean) (`Role::Spec`): Specification barrel.
- [`SpecExamples.lean`](SpecExamples.lean): Kernel-checked (`:= by decide`) examples exercising
  command parsing, line splitting, and `HashbrownCliPost`.
- [`Implementation/`](Implementation): Static safe-Rust `std` + `musl` 1.2.5 `mallocng` CLI crate
  and `hashbrown_cli.elf` binary (`sha256: 9c0415743bb4bfd56f8166494597606ec6682f063f31acb02f27749c10089d92`).

<a id="phase-1"></a>
## Phase 1: Atom Export & Pure SwissTable/CLI Model

- Out-of-source relocatable object extraction (`Proofs/Build/{translation.toml,build_atoms.sh}`)
  and unified `place-elf` witness (`Generated/{HashbrownAtoms,HashbrownBinPlacement}.lean`)
  composing `VerifiedLibraries.{MuslRust,Mallocng,RustStd}` with `hashbrown` v0.17.1 and
  `hashbrown-cli` without modifying `Implementation/` or `Spec/`.
- Pure zero-ISA/zero-SepLogic mathematical models (`Proofs/Pure/`) for `FxHasher64`,
  8-byte NEON `ControlGroup` / `BitMask`, triangular `ProbeSeq`, `SwissTable` bucket/control
  representation invariants and `CliMap` refinement, and CLI command parsing / line splitting.

<a id="phase-2"></a>
## Phase 2: SwissTable Kernel, Grow/Rehash, & Remove Proofs

- Layout-generic `@[fn_spec]` machine-code proofs over `U64MapInv` for `hashbrown_new`,
  `hashbrown_len`, `hashbrown_is_empty`, `hashbrown_contains_key`, `hashbrown_get`,
  `hashbrown_remove`, `hashbrown_clear`, `hashbrown_with_capacity`, `hashbrown_drop`,
  `RawTable<(u64, u64)>::reserve_rehash`, and `hashbrown_insert`, parameterized over
  `MallocngIface` and `RustStdIface` allocator shims.

<a id="phase-3"></a>
## Phase 3: CLI Driver

- Layout-generic machine-code proofs for `hashbrown-cli` parsing/printing helpers, `Stderr::write_all`,
  `hashbrown_cli::main`, and C `main` composed against `RustStdIface` (`Stdin::read_to_end`,
  `Stdout` initialized and uninitialized cleanup paths, `lang_start_internal`).

<a id="phase-4"></a>
## Phase 4: Whole-Binary Link & Audit

- Layout-generic `execve` → `_start` → `__libc_start_main` → `main` → `exit_group` bridge
  (`Proofs/ExecveLink.lean`) parameterized over `HashbrownOpsIface` and `HashbrownHeapPoolInit`
  with zero `*Placement.lean` imports.
- Concrete ELF static-memory carving (`Proofs/Link.lean`, `elab_static_carve` +
  `muslRust_execve_start_reaches` + `elfRunsTo_universal_of_budgeted`) and end-to-end theorem
  `hashbrown_cli_universal : HashbrownCliUniversalStmt` in `Theorems/Top.lean`.
- `D16.A` whole-binary modularity check (`Testing/Perturbed/`, `Testing/PerturbedIsEmpty.lean`,
  `Testing/PerturbedLink.lean`) relinking a perturbed `hashbrown_is_empty` (`.rodata` 256-byte LUT +
  `.data`/`.bss` `AtomicU64` globals shifting `.text`/`.rodata`/`.data`/`.bss` addresses) with zero
  caller or sibling-operation instruction re-proof lines.
