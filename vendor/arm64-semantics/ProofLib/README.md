# `ProofLib` (`AtomSep` & ProofLib V2): Program Logic, Verified Decompilation, & Static ELF Linking

`ProofLib` (organized under Lean namespaces `AtomSep.*` and `VDec.*`) is the untrusted verification library layered over `Arm64.Trusted.ISA` and `Arm64.Trusted.Process`.

- **Canonical default workflow (ProofLib V2):** Decompile atoms with `arm64-decompile --v2` (`v2 = true` in `decompile.toml`) and prove against `CallSpec` / `FnSpecAt` ([`ABI/README.md`](ABI/README.md#7-prooflib-v2-abi-abstract-contracts-v2lean-v2contractlean-v2fnspecatlean)) using deterministic Iris Proof Mode ([`IPM/README.md`](IPM/README.md)) and WP-direct verified decompilation ([`VDec/V2/README.md`](VDec/V2/README.md), [**`VDec/V2/COOKBOOK.md`**](VDec/V2/COOKBOOK.md), [`VDec/V2/AGENT_MEMORY.md`](VDec/V2/AGENT_MEMORY.md)). For a compact `<= 70`-line lemma/tactic discovery map, see [`CAPABILITY_MAP.md`](CAPABILITY_MAP.md).
- **Low-level / V1 layer (`AtomSep`):** Relocation-native AArch64 symbolic execution (`Reaches`, `AbiCallOk`, `sym_*`), reflected spatial frame tactics (`sep_*`, `ptsTo_focus`, `stack_frame`), ABI/wire-format representations, and $O(N)$ whole-ELF static carving (`elab_static_carve`) — used for `SVC #0` syscalls, tiny hand-written wrappers, non-decompilable atoms, and whole-ELF linking.

Trusted `Role::Spec` files (`CaseStudies/<Campaign>/Spec/Top.lean`) never import `ProofLib`; they state whole-process `Arm64.Process.ElfRunsTo` contracts, which untrusted `Proofs/` modules discharge using `ProofLib`.

---

## 1. 5-Minute Agent Quickstart

### Standard ProofLib V2 Module Header, Imports, & `open` Block

Keep `ProofLib.IPM`, `ProofLib.VDec.V2`, and generated `*Atoms`/`*Decomp` modules as **private** `import`s so downstream `.olean` cones stay small; only `public import` signature types (`ProofLib`, `ProofLib.ABI.V2`):

```lean
/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
-- Private proof-only imports (invisible to downstream .olean cones):
import ProofLib.IPM
import ProofLib.VDec.V2
import CaseStudies.Widget.Generated.WidgetAtoms
import CaseStudies.Widget.Generated.MyFnDecomp
-- Optional: add `public import ProofLib.Process` when using `Brk.lean` or `MmapFixed.lean`
-- Optional: add `public meta import ProofLib` when defining custom macros/tactics/elaborators

public section

set_option autoImplicit false

namespace CaseStudies.Widget.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
-- Optional subsystem opens:
-- open AtomSep.ABI.Rust      -- Rust slices, Vec, String, niche Option/Result, sym_br_table
-- open AtomSep.Codec.Prost   -- Protobuf/varint slice cursors and decode loop invariants
-- open AtomSep.Specs         -- AllocIface, mallocAbiSpec, freeAbiSpec, callocAbiSpec
```

### Which Top-Level `ProofLib` Module to Import

| Import | What It Provides | Included in `ProofLib`? |
|---|---|---:|
| `public import ProofLib.ABI.V2` ([`ABI/V2.lean`](ABI/V2.lean), [`ABI/README.md`](ABI/README.md)) | **ProofLib V2** ABI-abstract contracts (`CallSpec`, `fn0`–`fn8`, `fn0_void`–`fn8_void`, `fn0_pair`–`fn4_pair`, `sret0`–`sret4`, FP/SIMD `fn_v*`, `CallSpec.ofAbiSpec`, `FnSpecAt`, `fnSpecAt_of_abiCallOk_{c,sret,ofAbiSpec}`, `fnSpecAt_{mono,frame}`, `SymFnSpec`, `AtomVeneersLoaded`, `GotSlotsLoaded`) | **No** |
| `import ProofLib.IPM` ([`IPM.lean`](IPM.lean), [`IPM/README.md`](IPM/README.md)) | **ProofLib V2** deterministic Iris Proof Mode (`EnvsEntails`, structured `ipm <verb>` DSL: `ipm enter`/`intro`/`have`/`update`/`goal`/`frame`/`ctx`, domain memory library [`IPM/Memory.lean`](IPM/Memory.lean), plus legacy `iStart`/`iIntros`/`iFrame!`/`iFocus`/`iMod`) over sealed `SepProp` | **No** |
| `import ProofLib.VDec.V2` ([`VDec/V2.lean`](VDec/V2.lean), [`VDec/V2/README.md`](VDec/V2/README.md), [`VDec/V2/COOKBOOK.md`](VDec/V2/COOKBOOK.md), [`VDec/V2/AGENT_MEMORY.md`](VDec/V2/AGENT_MEMORY.md)) | **ProofLib V2** WP-direct verified decompilation (`v2_start [as pat]`, `wp_steps` across all 17 mem ops, FP/SIMD `v0..v7` calls/returns, `wp_call`, `wp_branch`, `wp_switch`, `wp_nat_loop`/`wp_loop`, `wp_ret`, `liftFn_{sound,abiCallOk}_decompiled*`) | **No** |
| `public import ProofLib` ([`ProofLib.lean`](../ProofLib.lean)) | Umbrella export of `Logic`, `Sep` (including `Sep.SpatialPlanner`), `SymExec`, `ABI` (including `ABI.FrameAuto`), `BV` (including `BV.Solve`, `BV.Addr`, `BV.SliceSmt`, `BV.LimbSmt`, and dev-only `BV.SmtOracle`), [`Solvers`](Solvers/README.md) (`list_solve`, `list_norm`, `nat_ring`, `nat_divmod`, `cond_norm`, `cond_solve`, `list_sum_solve`, `enc_cursor_solve`), `Object` / [`Core/ObjUnit`](Core/README.md), [`Pure`](Pure/README.md), `Codec`, [`Specs/Allocator`](Specs/README.md), `Process/ElfInit`, `Process/StaticCarve` (and transitive `Process/FastElf`), [`Meta/Compat`](Meta/README.md) | — |
| `public import ProofLib.Pure` ([`Pure.lean`](Pure.lean)) | Lightweight ISA-free pure byte/slice/BitOps/Limbs/alignment/ASCII/SIMD/Protobuf library ([`Pure/README.md`](Pure/README.md)) for `Proofs/Pure/` modules without separation logic | **Yes** |
| `public import ProofLib.Solvers` ([`Solvers.lean`](Solvers.lean)) | Standalone ISA-free, Mathlib-free deterministic pure solvers (`list_solve`, `list_norm`, `nat_ring`, `nat_divmod`, `cond_norm`, `cond_solve`, `list_sum_solve`, `enc_cursor_solve`) without pulling in `Logic`/`Sep`/`SymExec`/`BV` ([`Solvers/README.md`](Solvers/README.md)) | **Yes** |
| `public import ProofLib.Process` ([`Process.lean`](Process.lean)) | Adds `SYS_brk` growth/adequacy ([`Process/Brk.lean`](Process/Brk.lean)) and `SYS_madvise` / `MAP_FIXED` anonymous `SYS_mmap` ([`Process/MmapFixed.lean`](Process/MmapFixed.lean)) | **No** |
| `public import ProofLib.Effects` ([`Effects.lean`](Effects.lean), [`Effects/README.md`](Effects/README.md)) | Orthogonal effect-channel proof library for constant-time (`ctTraceOwn`, `CtFnSpecAt`, `ct_nat_loop`), memory-access bounds (`memCredits`, `memSpent`, `memBoundCap`, `mem_nat_loop`), and syscall equivalence (`syscallTraceOwn`, `syscOnlyCtx`) over `WpAtEff` / `FnSpecEffAt` | **No** |
| `public meta import ProofLib` | Exposes `ProofLib` tactic/command elaborators at meta phase when authoring new `macro`/`elab` helpers under `module` | Meta phase |
| `import ProofLib.TrustedClosure` ([`TrustedClosure.lean`](TrustedClosure.lean)) | Kernel-environment transitive declaration & axiom cone auditor (`#trusted_closure_modules!`) | **No** |
| `import ProofLib.VDec.IR.Tactics` / `ProofLib.VDec.Lift.AbiBridge` ([`VDec/README.md`](VDec/README.md), [`VDec/COOKBOOK.md`](VDec/COOKBOOK.md)) | V1 verified decompilation layer (`LowIR`, `FnCert` `decide +kernel` lifter, `ir_*` tactics, `MProg`, `AutoEquiv`, and `liftFnAtom_abi_sound`) | **No** |

### Mandatory `module` & `@[expose]` Hygiene Rules

1. **Always use plain `public section` + `set_option autoImplicit false` on `Proofs/*.lean` files.**
   - **NEVER** write file-wide `@[expose] public section` in proof modules: doing so exports every `theorem` proof term into public `.olean` headers instead of `.olean.private`, causing **`15–20 GiB` RSS** in downstream imports.
2. **Attach `@[expose]` ONLY to non-`private` `def` declarations whose bodies callers unfold** (such as `AbiSpec` definitions, spatial context bundles, and small pure helpers; write `@[expose, reducible] def` when typeclass/whnf reducibility is also desired).
   - Omitting `@[expose]` on `def mySpec : AbiSpec` inside `public section` leaves `mySpec.pre`, `mySpec.post`, and `mySpec.stackNeed` opaque in downstream modules (`#derive_fn_specs` emits a warning if an `AbiSpec` head lacks `@[expose]`).
3. **NEVER attach `@[expose]` to `abbrev`, `structure`, `inductive`, or `private def`** — under `-DwarningAsError=true`, Lean rejects redundant or invalid `@[expose]` attributes as hard errors.
4. **NEVER write an inline `match` expression inside an `@[expose] def`** — Lean compiles inline `match` into a `_private` auxiliary `myDef._match_1` that downstream modules cannot unfold. Use `if ... then ... else ...`, `Option.casesOn`, `Bool.casesOn`, or a separate `@[expose]` helper function.

---

## 2. Master Lookup Table: Which Module & Tactic for Which Goal Shape

| Goal Shape or Verification Task | Primary Tactics / Combinators | Subdirectory Guide & Source Modules |
|---|---|---|
| **ProofLib V2 (default)**: WP-direct verified decompilation, ABI-abstract contracts, & deterministic IPM | `v2_start [as pat]`, `wp_steps`/`wp_call`/`wp_branch`/`wp_switch`/`wp_nat_loop`/`wp_loop`/`wp_ret`, `liftFn_{abiCallOk,sound}_decompiled*`, `CallSpec` (`fn0`–`fn8`, `sret0`–`sret4`, `fn_v*`, `ofAbiSpec`), `FnSpecAt` (`fnSpecAt_of_abiCallOk_{c,sret}`), `ipm enter`/`intro`/`have`/`update`/`goal`/`frame`/`ctx` (and legacy `iStart`/`iIntros`/`iFrame!`/`iFocus`/`iMod`) | [`VDec/V2/COOKBOOK.md`](VDec/V2/COOKBOOK.md), [`VDec/V2/README.md`](VDec/V2/README.md), [`VDec/V2/AGENT_MEMORY.md`](VDec/V2/AGENT_MEMORY.md), [`IPM/README.md`](IPM/README.md), [`ABI/README.md`](ABI/README.md) |
| V1 subroutine contract `AbiCallOk onExit (pl.atomAddr fnAtom.id) ctx spec` (syscalls / tiny wrappers) | `apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [mySpec]` or `sym_open_inv` | [`Logic/README.md`](Logic/README.md), [`SymExec/README.md`](SymExec/README.md) |
| Straight-line AArch64 instructions, `ADRP+ADD`, `LDP`/`STP`, LSE atomics | `sym_steps`, `sym_steps!`, `sym_steps to 0x40`, `sym_block`, `sym_block!`, `sym_block to 0x40`, `sym_step`, `sym_stxr`, `norm_regs` | [`SymExec/README.md`](SymExec/README.md) ([`Stepper.lean`](SymExec/Stepper.lean)) |
| Long unrolled straight-line / SIMD / crypto blocks (`200–2,000` insns) | `sym_chunk_steps (chunk := 32)`, `sym_cuts [0x40, 0x80, ...]`, `sym_block_chunks`, `sym_latch_regs` | [`SymExec/README.md`](SymExec/README.md) ([`BlockChunk.lean`](SymExec/BlockChunk.lean)) |
| Conditional branch (`CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `B.cond`) | `sym_branch hbr` (+ `beq_iff_eq` / `bne_iff_ne`) | [`SymExec/README.md`](SymExec/README.md), [`BV/README.md`](BV/README.md) |
| Direct call (`BL`), tail call (`B`), indirect vtable/callback (`BLR`/`BR`) | `sym_call`, `sym_call (callee_sym_ok ...)`, `sym_jump`, `@[fn_spec]`, `#derive_fn_specs`, `#check_fn_specs` | [`SymExec/README.md`](SymExec/README.md), [`ABI/README.md`](ABI/README.md) |
| Automatic `AbiSpec.FrameX16` / `FrameX30` synthesis | `abi_frame_regs`, `#derive_abi_frames <spec>+`, `#derive_abi_frames <spec> as <base>` | [`ABI/README.md`](ABI/README.md) ([`FrameAuto.lean`](ABI/FrameAuto.lean)) |
| Subroutine `RET`, `∨ₛ` postcondition selection, or invariant packing | `sym_ret`, `sym_pack_post`, `sym_or_left`, `sym_or_right`, `sym_split_or` | [`SymExec/README.md`](SymExec/README.md) ([`InvFrame.lean`](SymExec/InvFrame.lean)) |
| Loop headers & large spatial frames in `Reaches` | `sym_frame_keep [...] as R`, `sym_generalize_regs rb keeping [...]`, `sym_bind_regs`, `AbiLoopPreserved`, `induction` | [`SymExec/README.md`](SymExec/README.md) ([`InvFrame.lean`](SymExec/InvFrame.lean)), [`Logic/README.md`](Logic/README.md) |
| Spatial permutation `P = Q`, entailment `P ⊢ Q`, framing `?R`, non-syntactic offsets / multi-chunk coalescing, or `\|==>` view-shift | `sep_perm`, `sep_cancel`, `sep_frame`, `sep_frame!`, `sep_rw [...]`, `sep_apply lem`, `sym_bupd`, `reframe_wand_ac` *(automatic `bv-smt --plan-spatial` fallback in `sep_frame`, `sep_frame!`, `ptsTo_focus`, `sym_step`, `sym_call`)* | [`Sep/README.md`](Sep/README.md) ([`Tactics.lean`](Sep/Tactics.lean), [`Focus.lean`](Sep/Focus.lean), [`SpatialPlanner.lean`](Sep/SpatialPlanner.lean)), [`SymExec/README.md`](SymExec/README.md) |
| Struct byte-field windows & `@[irreducible]` byte packers | `ptsTo_focus base off len`, `ptsTo_focus addr len`, `ptsTo_unfocus`, `@[abi_struct_pack]`, `#abi_struct_pack` | [`Sep/README.md`](Sep/README.md) ([`Focus.lean`](Sep/Focus.lean)), [`ABI/README.md`](ABI/README.md) ([`StructPack.lean`](ABI/StructPack.lean)) |
| Element `i` of strided upward/downward array (`PtsToArray`, `PtsToArrayBelow`) | `ptsTo_array_focus i base`, `ptsTo_array_unfocus` | [`Sep/README.md`](Sep/README.md) ([`Array.lean`](Sep/Array.lean)) |
| Prologue/epilogue stack frame, `CalleeSavedAt`, or AAPCS64 `x8` `sret` slots | `sym_stack_alloc N`, `stack_frame split base [s1, s2, ...]`, `stack_frame join`, `sym_stack_free` | [`Sep/README.md`](Sep/README.md) ([`StackFrame.lean`](Sep/StackFrame.lean)), [`ABI/README.md`](ABI/README.md) |
| Rust `&[u8]`, `Vec<u8>`, `String`, niche `Option`/`Result`, `drop_in_place`, jump tables | `RustSliceOwn`, `RustVecOwn`, `NicheOptionOwn`, `NicheResultAt`, `sym_br_table`, `case_br_table` | [`ABI/README.md`](ABI/README.md) ([`RustRepr.lean`](ABI/RustRepr.lean)) |
| General `BitVec` / overflow / mask / shift / SWAR / flag goals | `bv_solve` (default #1, Tiers 0–6 including `bv_smt` by default), `bv_solve_fast` (Tiers 0–4), `bv_kernel`, `bv_bits`, `bv_arith`, `bv_norm`, `bv_disjoint_or`; dev-only `bv_smt_check` / `bv_oracle` | [`BV/README.md`](BV/README.md) ([`Solve.lean`](BV/Solve.lean), [`BvSmt.lean`](BV/BvSmt.lean), [`KernelSat.lean`](BV/KernelSat.lean), [`SmtOracle.lean`](BV/SmtOracle.lean)) |
| Affine `BitVec` pointer/address arithmetic & modular `omega` translation | `bv_addr`, `bv_addr [t1, ...]`, `bv_omega_goal`, `bv_omega_goal [t1, ...]` | [`BV/README.md`](BV/README.md) ([`Addr.lean`](BV/Addr.lean)) |
| Mixed `BitVec`/`UInt*` + `Int`/`Nat` (`List.length`, `Fin.val`, `Min.min`, `Int.natAbs`) + `ite`/`AddWithCarry`/`PState` + EUF congruence, or fast non-Z3 SAT counterexample | Call `bv_smt` directly (skips Tiers 1–5; `proofLib.bv.smtTimeoutMs`, `proofLib.bv.smtMaxConflicts`) | [`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt) ([`BvSmt.lean`](BV/BvSmt.lean)) |
| Pure `List` / `take`/`drop`/`extract`/`++`/`replicate`/`map`/`set`/indexing goals (fast pure-Lean normalizer) | `list_solve`, `list_solve [def1, ...]`, `list_norm`, `@[list_solve_len]` | [`Solvers/README.md`](Solvers/README.md) ([`ListSlice.lean`](Solvers/ListSlice.lean), [`ListSliceLemmas.lean`](Solvers/ListSliceLemmas.lean)) |
| Deep `List (BitVec 8)` read-over-write equalities (`readSlice`/`writeSlice` nesting/stitching/commutation, `leBytes*`/`word*OfBytesLE`, symbolic `[base, base+len)` bounds & mixed `BitVec 64` offsets) | `slice_smt` (`proofLib.slice.timeoutMs`, `proofLib.slice.trace`; also auto-invoked by `sep_frame!` on hard slice residuals) | [`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt) ([`SliceSmt.lean`](BV/SliceSmt.lean)) |
| Mathlib-free `Nat`/`Int` polynomial ring, modular `lhs % m = rhs % m`, radix-`2^k` `div`/`mod`/shift/mask, `Nat.mod_eq_of_lt`, & alignment `e % d = 0` goals | `nat_ring`, `nat_divmod` | [`Solvers/README.md`](Solvers/README.md) ([`NatAlgebra.lean`](Solvers/NatAlgebra.lean), [`NatAlgebraLemmas.lean`](Solvers/NatAlgebraLemmas.lean)) |
| Multi-limb crypto/bignum arithmetic (`MUL`+`UMULH`, `ADDS`+`ADC`/`CINC` carry chains, radix-`2^64`/`2^52`/`2^51`/`2^26` limb sums, Montgomery/Barrett/Solinas reductions mod constant prime `p`) | `limb_smt`, `limb_smt [def1, ...]` (`proofLib.limb.timeoutMs`, `proofLib.limb.trace`) | [`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt) ([`LimbCert.lean`](BV/LimbCert.lean), [`LimbSmt.lean`](BV/LimbSmt.lean)) |
| Hypothesis-aware `ite`/`dite`/`cond` pruning, `Bool`↔`Prop` reflection (`==`/`!=`/`&&`/`decide`), & `Option`/`Except`/`Prod` `do`-block inversion | `cond_norm`, `cond_solve`, `cond_solve!` | [`Solvers/README.md`](Solvers/README.md) ([`CondNorm.lean`](Solvers/CondNorm.lean), [`CondNormLemmas.lean`](Solvers/CondNormLemmas.lean)) |
| Linear `Nat` functionals over `List.sum`, `map`, `filter`, `flatMap`, `take`/`drop`, & `length` (budget / partition bounds) | `list_sum_solve` | [`Solvers/README.md`](Solvers/README.md) ([`ListSum.lean`](Solvers/ListSum.lean), [`ListSumLemmas.lean`](Solvers/ListSumLemmas.lean)) |
| `Specs.Codec.Enc` combinator (`emit`/`check`/`pickCanon`/`capture`/`bind`) intro/inversion/uniqueness & prefix-cursor wire framing (`w₁ ++ r₁ = w₂ ++ r₂`, `take`/`drop`, cursor `>>=`) | `enc_cursor_solve`, `enc_cursor_solve [def1, ...]`, `cursor_solve`, `enc_cursor_norm`, `@[enc_cursor_simp]` | [`Solvers/README.md`](Solvers/README.md) ([`EncCursor.lean`](Solvers/EncCursor.lean), [`EncCursorLemmas.lean`](Solvers/EncCursorLemmas.lean)) |
| Pure evaluators (ALU/SIMD/scalar FP & Int↔FP), `AddWithCarry`/`subPState` flags, `BitVec.setWidth`, `Init` shims | `evalPureInstr?`, `EvalPureFp`, `SimdEval` (`narrowSimdLanes_*`, `zipSimdLanes_*`), `subPState`, `BitVec.toNat_setWidth`, `ite_eq_left`/`ite_eq_right` | [`BV/README.md`](BV/README.md) ([`EvalPureFp.lean`](BV/EvalPureFp.lean)), [`Meta/README.md`](Meta/README.md) ([`Compat.lean`](Meta/Compat.lean)) |
| Relocatable `CodeAtom`/`ObjDataAtom`, sub-atom ranges, placement transport/reification, `.rodata` tables | `CodeAtomLoaded`, `CodeAtomRangeLoaded`, `sliceRange_noReloc`, `sliceSubAtom_noReloc`, `slice_atom_bytes%`, `reify_gen_atom%`, `pullPlacement`, `CodeAtomLoaded.transport`, `rebindPlSym`, `RODataAtomLoaded`, `GotSlotFrozen`, `withNat` | [`Object/README.md`](Object/README.md), [`Core/README.md`](Core/README.md) ([`ObjUnit.lean`](Core/ObjUnit.lean), [`Object/Types.lean`](Object/Types.lean), [`Object/PlacementTransport.lean`](Object/PlacementTransport.lean), [`Object/ReifyAtom.lean`](Object/ReifyAtom.lean)) |
| Whole-ELF `ElfRunsTo` adequacy, static carving & dead-symbol masking, `brk`, `madvise` / `MAP_FIXED` | `elab_static_carve ... [masking [...]]`, `extract_loaded_ctx`, `extract_writable_init`, `elfRunsTo_oomTrue_of_budgeted` | [`Process/README.md`](Process/README.md) |
| Effect-trace judgments (`tracePost`, constant-time, memory-access bounds, syscall equivalence) | `WpAtEff`, `FnSpecEffAt`, `CtFnSpecAt`, `ctTraceOwn`, `ditOwn`, `memCredits`/`memSpent`/`memBoundCap`, `syscallTraceOwn`, `ct_nat_loop`, `mem_nat_loop`, `elf_adequacy_*`, `effectsOwn`, `ExecAtEff`, `ReachesEff` | [`Effects/README.md`](Effects/README.md), [`Logic/README.md`](Logic/README.md) ([`Core.lean`](Logic/Core.lean)) |
| Linux AArch64 `SVC #0` syscalls, excused-stop / divergence, & non-deterministic rejection loops (`stopAllowed`, `SepNoStop`) | `ExecAt.step_sys_exit`, `ExecAt.stop_regs`, `Reaches.stop_diverge_loop_here`, `Reaches.partial_loop_here`, `Reaches.step_sys_*_in_ctx` | [`Logic/README.md`](Logic/README.md), [`Core/README.md`](Core/README.md) ([`SyscallDefs.lean`](Core/SyscallDefs.lean), [`SyscallFsDefs.lean`](Core/SyscallFsDefs.lean)) |
| ISA-free pure byte/BitOps/Limbs/slice/align/ASCII/SIMD-lane/Protobuf helpers (`AtomSep.Pure`) | `readSlice`/`writeSlice`, `leBytes*` ↔ `word*OfBytesLE`, `trunc32_zext64`, `beBytes*`/`bswap*`, `ctMask`/`ctSelect`, `adc64`/`umulh64`/`limbsVal`/`magicDiv`, `mapPrefix`/`copyPrefix`/`fillPrefix`, `pageOf_add_lo12Of`, `asciiToUpper`, `lane*`/`simd*`/`sqdmulh*`, `WireType`/`encodeVarint`/`decodeVarint`/`skipField` | [`Pure/README.md`](Pure/README.md) |
| Protobuf / `prost` separation-logic cursors & existential heap allocator (`AllocIface`) | `SliceCursorOwn`, `SliceWindowOwn`, `ProtoDecodeLoopInv`, `AllocIface`, `mallocAbiSpec`, `freeAbiSpec`, `callocAbiSpec` | [`Codec/README.md`](Codec/README.md), [`Specs/README.md`](Specs/README.md) |
| Verified decompilation V1 (`LowIR` SSA / `MProg` / `AutoEquiv` lifted to `AbiCallOk`) | `checkFnDecompiled_of_perBlock`, `ir_enter`, `ir_steps`, `ir_bv`, `ir_branch_bv`, `liftFnAtom_abi_sound` | [`VDec/README.md`](VDec/README.md), [`VDec/COOKBOOK.md`](VDec/COOKBOOK.md) ([`Tactics.lean`](VDec/IR/Tactics.lean), [`AbiBridge.lean`](VDec/Lift/AbiBridge.lean)) |

*(See [`Core/README.md`](Core/README.md) for the boundary between the 5 user-facing non-Iris `Core/` modules — `ObjUnit`, `SyscallDefs`, `SyscallFsDefs`, `GroundDefs`, `MachineSemantics` — and the 16 sealed internal `Iris` model modules including `GenericModel` and `ModelEffects`, which are privately imported inside [`Logic/Core.lean`](Logic/Core.lean) and [`Logic/Generic.lean`](Logic/Generic.lean) and never imported by user proofs.)*

### Which Solver When?

All five zero-TCB solvers below construct kernel-checked proofs strictly over `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `bv_decide`):

| Goal Shape | Reach For | Boundary & Details |
|---|---|---|
| Any `BitVec`, AArch64 flag, mask, shift, overflow, alignment, or SWAR goal | **`bv_solve`** *(default #1)* | Runs Tiers 0–6 (incl. `bv_smt` by default); use **`bv_solve_fast`** for Tiers 0–4 only ([`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt)). |
| Mixed `BitVec`/`UInt*` + `Int`/`Nat` (`List.length`, `Fin.val`, `Min.min`, `Int.natAbs`) + `ite`/`cond` + `AddWithCarry`/`PState` + EUF | **`bv_smt`** *(direct)* | Skips Tiers 1–5 heartbeats; also gives fast non-Z3 SAT counterexamples ([`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt)). |
| Reassociated/subtracted offsets (`sp - 64 + 16`), shifted indices (`base + (i <<< 3)`), pointer aliases (`p = base + k`), or multi-chunk `ptsTo`/`ptsToUninit` coalescing | **Automatic spatial planner** *(zero new tactic)* | Fires transparently in `sep_frame`, `sep_frame!`, `ptsTo_focus`, `sym_step`, and `sym_call` when syntactic linear-offset matching misses (`proofLib.sep.useSpatialPlanner`; [`Sep/README.md`](Sep/README.md#automatic-spatial-carving--coalescing-planner-spatialplannerlean)). |
| General `List` / `take`/`drop`/`extract`/`++`/`replicate`/`map`/`set`/indexing vs. deep nested `readSlice`/`writeSlice` + `BitVec 64` offsets | **`list_solve`** vs. **`slice_smt`** | **`list_solve`** ([`Solvers/README.md`](Solvers/README.md)) is a fast pure-Lean normalizer (no subprocess). **`slice_smt`** ([`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt)) handles deep read-over-write stitching/disjointness/commutation/overlap, `leBytes*`/`word*OfBytesLE` splits, and symbolic `[base, base+len)` bounds (also auto-invoked by `sep_frame!`). |
| Pure `Nat`/`Int` polynomial rings & radix-`2^k` `div`/`mod`/alignment vs. multi-limb crypto/bignum arithmetic | **`nat_ring` / `nat_divmod`** vs. **`limb_smt`** | **`nat_ring` / `nat_divmod`** ([`Solvers/README.md`](Solvers/README.md)) handle pure `Nat`/`Int` rings, simple `lhs % m = rhs % m`, shifts/masks, and `e % d = 0`. **`limb_smt` / `limb_smt [def1, ...]`** ([`BV/README.md`](BV/README.md#when-to-reach-for-each-solver-bv_solve-bv_smt-slice_smt-limb_smt)) solves `MUL`+`UMULH`, `ADDS`+`ADC`/`CINC` carry chains, radix-`2^64`/`2^52`/`2^51`/`2^26` limb sums, and Montgomery/Barrett/Solinas reductions mod constant primes `p`. |

---

## 3. Disassembly & Inner-Loop Checking Cheat Sheet

Run `.agents/skills/lean-ide/lean-ide doctor --build` once per worktree to verify and build the release binaries (`lean-ide`, `arm64-dev`, `repo-lints`, `bv-smt`, `arm64-decompile`).

### Searching `ProofLib` & `VerifiedLibraries`

```bash
# BM25 + structural type-pattern search across .ilean/.olean metadata, Lean Init/Std stdlib, and Markdown guides:
.agents/skills/lean-ide/lean-ide search --pattern 'MProgOk _ ((?A ∨ₛ ?B) ∗ ?R)'
.agents/skills/lean-ide/lean-ide search "wand" --module ProofLib --docs
.agents/skills/lean-ide/lean-ide search --from ptsTo --to ptsToUninit
.agents/skills/lean-ide/lean-ide search --type "ptsTo" --kernel --limit 15
.agents/skills/lean-ide/lean-ide search ptsTo_uninit_of_full --module ProofLib
.agents/skills/lean-ide/lean-ide suggest <File.lean> <line>   # non-mutating exact?/apply? probe

# Outline a file's declarations without reading proof bodies:
.agents/skills/lean-ide/lean-ide outline ProofLib/ABI/Sret.lean --public-only --lines

# Look up the AtomSep tactic, guide README, and live public lemmas for an AArch64 mnemonic:
.agents/skills/lean-ide/arm64-dev rule SUBS
```

### Inspecting Generated Atoms & Disassembly (Never Read `Generated/` Directly)

```bash
# List or disassemble symbols from a generated *Atoms.lean file (prints +0xXX atom offsets and RelocSites):
.agents/skills/lean-ide/arm64-dev disasm <Path/To/Generated/TargetAtoms.lean> --list
.agents/skills/lean-ide/arm64-dev disasm <Path/To/Generated/TargetAtoms.lean> <sym>

# Look up an atom's exact Lean constant name or signature without reading huge *Atoms.lean files:
.agents/skills/lean-ide/lean-ide search <pattern> --module TargetAtoms
```

### Fast Inner-Loop Proof Checking

```bash
# Warm incremental LSP check (with --head/--tail slicing, preserving non-zero exit codes):
.agents/skills/lean-ide/lean-ide check <File.lean> --tail 40

# Isolate a single declaration (optionally stubbing earlier proofs with --stub-earlier):
.agents/skills/lean-ide/lean-ide check <File.lean> --decl <thm> --stub-earlier --tail 40

# Inspect the live tactic or term goal at a line/column, and apply deterministic LSP/linter fixes:
.agents/skills/lean-ide/lean-ide goal <File.lean> <line> [col]
.agents/skills/lean-ide/lean-ide fix <File.lean>

# Multi-file proof chains in a shared worktree using a private .olean overlay (merged base+overlay importArts):
export OV=".lake/overlays/lane1"
.agents/skills/lean-ide/lean-ide check <Upstream.lean> --emit-olean --overlay "$OV" --tail 60
.agents/skills/lean-ide/lean-ide check <File.lean> --overlay "$OV" --tail 60
.agents/skills/lean-ide/lean-ide axioms <File.lean> --overlay "$OV"

# Check transitive .olean freshness, workspace proof status, or run a contained lake build:
.agents/skills/lean-ide/lean-ide stale <File.lean>
.agents/skills/lean-ide/lean-ide status <Proofs/>
.agents/skills/lean-ide/lean-ide run -- timeout 600 lake build --no-ansi <Target>
```

**Mandatory CLI Guardrails:**
- **NEVER** pipe `lean-ide` or `lake build` into `| head` or `| tail` without `set -o pipefail` (masks non-zero exit codes); pass `--head <N>` or `--tail <N>` directly to `lean-ide check`.
- **NEVER** set `LEAN_NUM_THREADS=32` on single-file `lean-ide check` calls (causes severe thread contention; leave default `≤ 4`).
- **NEVER** run `lean-ide check --emit-olean` without `--overlay "$OV"` inside standalone packages with `srcDir := "../.."`, and always keep `--overlay` under `<worktree>/.lake/overlays/<lane>` (never `/tmp`, `.lake/build`, `.lake/packages`, or `~/.gemini/jetski/brain`).
- **NEVER** run `lake env lean` / `lake lean` directly on proof files.

---

## 4. 12 High-Frequency Pitfalls & Instant Fixes

| # | Pitfall / Symptom | Root Cause | Instant Fix |
|---:|---|---|---|
| **1** | `dsimp only` hangs for `60s+` or hits `maxHeartbeats` on `Reaches` / `AbiCallOk` | Bare `dsimp only` (with no `[...]`) unfolds **all** `@[expose]` definitions—including `CodeAtomLoaded`'s entire instruction byte list! | **Never** write bare `dsimp only`. Write `dsimp only [mySpec]` to unfold specific defs, or `dsimp only []` to zeta-reduce `let` bindings only. |
| **2** | `by ac_rfl` takes `2s+` per call or times out in `whnf` on `SepProp` | `ac_rfl` runs default-transparency `isDefEq`, unfolding `Nat.succ` chains on symbolic offsets (`2.07s` vs `0.05s`). | Always use **`by sep_perm`** for `SepProp` AC equalities and entailments (`40x` faster, safe open-term normalization). |
| **3** | `Invalid field 'nzcv'` / `'pc'` / `'v0'` on `rb : MachineRegs`, or giant goals after `cases rb` | Flags live at **`rb.pstate`** (`Arm64.PState`), SIMD registers live at **`rb.simd.v0`..`rb.simd.v31`**, and **`pc` is an external argument** of `Reaches onExit pc` (not in `MachineRegs`). `cases rb` explodes 36 fields. | Project `rb.pstate` and `rb.simd.v0`; use `norm_regs`, `sym_bind_regs`, `sym_latch_regs`, or `MachineRegs.eta_eq` instead of `cases rb`. |
| **4** | `sym_branch hbr` gives `==` instead of `=`, OR next `·` bullet fails with `No goals to be solved` | (a) Branch conditions simplify to boolean `(rb.x0 == 0#64) = true/false` (`!=`). (b) When a branch condition reduces to closed `true` or `false`, `sym_branch` **silently prunes the dead branch**, leaving **1 goal** instead of 2! | Convert `hbr` with `beq_iff_eq` / `bne_iff_ne` (or `decide_eq_true_eq`). On concrete-input calls where one branch is dead, do not write a second `·` bullet. |
| **5** | Loop or cut helper fails at `sym_ret` with `pc' = rb0.x30` unprovable, or `CalleeSavedPreserved.mk` fails with `12 vs 20 fields` | **`CalleeSavedPreserved` has 20 fields (`x19..x29`, `sp`, low-64 `d8..d15`) and deliberately EXCLUDES `x30` (`LR`)!** | Use **`AbiLoopPreserved rb0 rb`** (extends `CalleeSavedPreserved` with `x30_eq`) or carry spilled stack `x30` explicitly across loop invariants and mid-function `Reaches` helpers; heed `atomsep.symexec.lintX30` warnings in `sym_generalize_regs`/`sym_latch_regs`, and compose via `.refl` / `.trans`. |
| **6** | `sep_rw [h]` fails on `h : a + 8#64 = b`, OR `rw [ptsTo_append]` corrupts the postcondition | `sep_rw` accepts **only** `SepProp` `=` / `⊢` / `\|==>` lemmas (never pure `BitVec` `=`). Plain `rw` on `Reaches` rewrites matching terms in **both** `pre` and `post`! | Use `sep_rw` for spatial rewrites in `pre`; for pure address rewrites in `pre` only, rewrite via `conv` on `pre` or `ptsTo_focus` / `sep_perm` (which normalizes linear offsets automatically). |
| **7** | `sep_perm: could not derive RHS from LHS` when RHS contains `regsOwn ?m` | `sep_perm`'s internal matcher rejects unassigned metavariables inside atom arguments (`allowMVar := false`), though it supports a trailing `LHS = target ∗ ?R` frame MVar. | Instantiate inner metavariables (`regsOwn rb`) first, or use **`sep_frame`** when framing spatial entailments with `?frame` holes. |
| **8** | `sym_step` or `sym_call` slows to `30s+` or hits `whnf` timeout when `(rb.x1 + 0xf318#64).toNat` is in context | `omega` side-condition discharge scans local `.toNat` hypotheses and reduces `(0xf318#64).toNat` into `62,232` unary `Nat.succ` constructors on **every** step. | Never keep unreduced `(x + K#64).toNat` hypotheses across `sym_steps`/`sym_call`; state bounds in `Nat` (`x.toNat + 62232`) or introduce `.toNat` facts right where consumed. |
| **9** | `simp` / `sym_step` hits `maxHeartbeats` on a 15-field C/Rust struct byte packer `packWidget` | Leaving a multi-field `leBytes64 a ++ leBytes64 b ++ ...` packer transparent causes `simp`'s `DiscrTree` to WHNF-expand 20-way `++` trees inside `List.length`. | Attach **`@[abi_struct_pack]`** (or run `#abi_struct_pack packWidget` from [`ABI/StructPack.lean`](ABI/StructPack.lean)) to automatically generate `@[simp]` `<name>_length`, `<name>_readSlice_<off>`, and `<name>_writeSlice_<off>` lemmas and mark the packer `@[irreducible]`. |
| **10** | `sym_ret`, `sym_pack_post`, or `sym_or_left` fails to recognize `post` | Those tactics inspect `post` at reducible transparency and will not unfold a `semireducible` helper `def myExitPost : BitVec 64 → SepProp`. | Run `dsimp only [myExitPost]` before `sym_ret`/`sym_pack_post`/`sym_or_*`, or mark short continuation aliases `@[expose, reducible]`. |
| **11** | `sym_call` fails on `.call26`/`.jump26` veneer side goal, OR `Application type mismatch` passing `undefWeak = false` | Direct `BL` / tail `B` relocations require `pl.veneerAt callerAtom.id 0xXX = none` in scope. Conversely, non-weak `.sym "foo" false` reduces `pl.isUndefWeakTarget ... = false` to `false = false` by `rfl`! | Bundle `veneerAt ... = none` fields into a per-module `*Placement pl` `Prop` structure; pass **zero** `undefWeak` hypotheses for non-weak `.sym name false` calls. |
| **12** | `15+ GiB` RSS / `maxRecDepth` certifying multi-KiB `.rodata` tables with `by decide` | Naive `decide` / unary `Nat` list indexing builds millions of kernel WHNF thunks on `8–32 KiB` `.rodata` lookup tables. | Guard intermediate offsets/indices with `AtomSep.Process.withNat` + `Nat.beq` / `Nat.blt` (see [`Object/README.md`](Object/README.md#4-certifying-large-rodata-lookup-tables-in-low-rss)). |
