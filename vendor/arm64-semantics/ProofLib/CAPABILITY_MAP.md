# `ProofLib` & Lean Stdlib Capability Pointer Map

Compact static pointer map (`<= 70` lines) of reusable theorem and tactic families. Consult this map and query `lean-ide search --pattern` before authoring any generic helper.

## 1. 3-Step Discovery Protocol

1. **Direct search (`< 50 ms`)**:
   - Structural type pattern: `lean-ide search --pattern 'MProgOk _ ((?A ∨ₛ ?B) ∗ ?R)'`
   - Name / dot-or-snake lookup (bridges `Foo.bar` ↔ `foo_bar` and searches Lean `Init`/`Std` automatically): `lean-ide search 'BitVec.extractLsb'`
   - Scoped or regex search: `lean-ide search '<query>' --module ProofLib/VDec/ --regex 'or_left|pure_left'`
2. **Goal-aware probe (`< 2 s`, non-mutating)**:
   - On a live proof hole or tactic line: `lean-ide suggest <File.lean> <line>` (runs `exact?` then `apply?` in memory without modifying disk).
3. **Read-only escalation**:
   - After 1 missed direct search, or before writing any generic `MProgOk`/`SepProp`/`BitVec`/`List`/`ByteArray` helper, delegate to the read-only `theorem-finder` subagent (`.agents/agents/theorem-finder/agent.md`).

## 2. Where Reusable Families Live

| Family | Primary Modules / Guides | Key Symbols & Tactics |
| --- | --- | --- |
| **VDec V2 WP & Entry Bridges** | [`VDec/V2/AGENT_MEMORY.md`](VDec/V2/AGENT_MEMORY.md), [`VDec/V2/COOKBOOK.md`](VDec/V2/COOKBOOK.md) | `v2_start`, `wp_steps`, `wp_branch`, `wp_switch`, `wp_call`, `wp_nat_loop`, `wp_loop`, `wp_ret`, `liftFn_{sound,abiCallOk}_decompiled*` |
| **Iris Proof Mode (IPM)** | [`IPM/README.md`](IPM/README.md) | `ipm enter`/`intro`/`have`/`update`/`goal`/`frame`/`ctx`, `IPM/Memory.lean` (`ptsTo_slice*`, `ptsTo_reclaim*`, `CombineSepAs`), plus legacy `iStart`/`iIntros`/`iFrame!`/`iFocus`/`iMod` |
| **`MProgOk` Monadic Combinators** | [`VDec/Extract/MonadicSound.lean`](VDec/Extract/MonadicSound.lean), [`VDec/Extract/MProgTheory.lean`](VDec/Extract/MProgTheory.lean) | `MProgOk.pure_left`, `MProgOk.or_left`, `mprog_pure_left_{sep,ent}`, `mprog_exists_left_{sep,ent}`, `mprog_or_left_{sep,ent}`, framed loads/stores, indirect calls |
| **ABI V2 Contracts & Rust Repr** | [`ABI/README.md`](ABI/README.md) | `CallSpec` (`fn0`–`fn8`, `sret0`–`sret4`, `fn_v*`, `ofAbiSpec`), `FnSpecAt`, `fnSpecAt_of_abiCallOk_{c,sret}`, `#derive_fn_specs`, `#derive_abi_frames`, `@[abi_struct_pack]`, `RustSliceOwn`, `RustVecOwn` |
| **Effect-Trace & Constant-Time** | [`Effects/README.md`](Effects/README.md) | `WpAtEff`, `FnSpecEffAt`, `CtFnSpecAt`, `ctTraceOwn`, `ditOwn`, `memCredits`/`memSpent`/`memBoundCap`, `syscallTraceOwn`, `ct_nat_loop`, `mem_nat_loop`, `elf_adequacy_*` |
| **Spatial `SepProp` & Framing** | [`Sep/README.md`](Sep/README.md) | `sep_perm`, `sep_cancel`, `sep_frame`, `sep_frame!`, `sep_rw`, `sep_apply`, `ptsTo_focus`, `ptsTo_array_focus`, `stack_frame split/join` |
| **Zero-TCB `BitVec` & SMT Solvers** | [`BV/README.md`](BV/README.md) | `bv_solve`, `bv_kernel`, `bv_addr`, `bv_smt`, `slice_smt`, `limb_smt`, `subPState`, `conditionHolds_*` |
| **Pure Algebraic & List Solvers** | [`Solvers/README.md`](Solvers/README.md) | `list_solve`, `list_norm`, `nat_ring`, `nat_divmod`, `cond_norm`, `cond_solve`, `list_sum_solve`, `enc_cursor_solve` |
| **Pure Bytes / BitOps / Limbs / SIMD** | [`Pure/README.md`](Pure/README.md) | `readSlice`/`writeSlice`, `leBytes*` ↔ `word*OfBytesLE`, `trunc32_zext64`, `beBytes*`/`bswap*`, `ctMask`/`ctSelect`, `adc64`/`umulh64`/`limbsVal`, `lane*`/`simd*`, `pageOf_add_lo12Of`, `encodeVarint`/`decodeVarint` |
| **Low-Level `sym_*` & Syscalls** | [`SymExec/README.md`](SymExec/README.md), [`Logic/README.md`](Logic/README.md) | `AbiCallOk.of_exact_stack`, `sym_open_inv`, `sym_steps`, `sym_branch`, `sym_call`, `sym_ret`, `Reaches.step_sys_*`, `Reaches.partial_loop_here` |
| **Whole-ELF Linking & Process** | [`Process/README.md`](Process/README.md), [`Object/README.md`](Object/README.md) | `elab_static_carve`, `extract_loaded_ctx`, `extract_writable_init`, `RODataAtomLoaded`, `elfRunsTo_oomTrue_of_budgeted` |
| **Lean 4 `Init` & `Std` Stdlib** | Indexed via `lean-ide search` (`--stdlib` / `--stdlib-only`) | `Init.Data.BitVec.*`, `Init.Data.List.*`, `Init.Data.ByteArray.*`, `Init.Data.Nat.*`, `Init.Data.UInt.*`, `Std.Data.*` |
