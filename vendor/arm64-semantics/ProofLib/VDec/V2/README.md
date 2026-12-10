# VDec V2 — Unified ABI-Abstract & IPM-Native Verification (`ProofLib/VDec/V2/`)

- **Layer / Role**: Untrusted proof automation (`Role::Proof`, `0` TCB edits). This is the **canonical default workflow** for proving compiled AArch64 functions. It reuses `LowIR` syntax and `FnCert` kernel-checked lifting certificates verbatim while eliminating manual `AbiSpec`, `FrameX16`/`FrameX30`, `veneerAt` boilerplate, `CalleeAbiEnv`, and manual `sep_perm` framing.
- **Start here:** Read the worked recipes in **[`COOKBOOK.md`](COOKBOOK.md)** and the concise cheatsheet in **[`AGENT_MEMORY.md`](AGENT_MEMORY.md)**, paired with [`ProofLib/IPM/README.md`](../../IPM/README.md), [`ProofLib/ABI/README.md`](../../ABI/README.md), and [`tools/arm64-decompile/README.md`](../../../tools/arm64-decompile/README.md).

## Files

| File | Key Exports | Role |
| :--- | :--- | :--- |
| [`WP.lean`](WP.lean) | `CallCfg`, `ArgsMatchSig`, `wpOp`, `wpTerm`, `wpBlock`, `FnV2Ok`, `wpOps_*`, `wpTerm_*`, `wpBlock_step`, `wpBlock_loop`, `wpBlock_nat_loop` | Direct `SepProp`-valued weakest preconditions over all 17 `LowIR.Op` memory ops (scalar, FP/SIMD, multi-vector, atomics), FP/SIMD (`v0..v7`) calls/returns, and built-in `|==>` / uninit modalities |
| [`Sound.lean`](Sound.lean) | `liftFn_sound_decompiled`, `liftFn_sound_decompiled_noRelocs`, `liftFn_sound_decompiled_noCallRelocs`, `liftFn_sound_decompiled_deadBlocks`, `liftFn_sound_decompiled_withMaxCalleeStack`, `liftFn_sound_decompiled_got`, `liftFn_abiCallOk_decompiled`, `liftFn_abiCallOk_decompiled_noRelocs`, `liftFn_abiCallOk_decompiled_noCallRelocs`, `liftFn_abiCallOk_decompiled_deadBlocks`, `liftFn_abiCallOk_decompiled_withMaxCalleeStack`, `liftFn_abiCallOk_decompiled_got`, `liftFn_sound`, `liftFn_abiCallOk`, `checkFnDecompiledGotAt_of_checkFnDecompiled`, `v2CalleeEnv`, `wpBlock_sound` | Single soundness bridge proving `CalleeAbiEnvTailSpOn`, `CalleeAddrOk`, and `FnAbiBridgeSp` once for all (including `v0..v7` callee args & returns, dead/unreachable blocks, GOT slots, and symbolic `maxCalleeStack`) |
| [`Tactics.lean`](Tactics.lean) | `v2_start [as pat]`, `wp_block`, `wp_pure`, `wp_undef`, `wp_step`, `wp_steps`, `wp_call`, `wp_jump`, `wp_branch`, `wp_switch`, `wp_ret`, `wp_ret_raw`, `wp_tail_call`, `wp_call_noret`, `wp_unreachable`, `wp_loop`, `wp_nat_loop` | IPM-native stepping (all 17 memory ops), call/branch/switch dispatch, and IPM-native loop tactics |
| [`COOKBOOK.md`](COOKBOOK.md) | 5 worked recipes | End-to-end `arm64-decompile --v2` + V1 interop, byte slicing/uninit/`.rodata`, loops/switches/dead blocks/GOT, FP/SIMD + hybrid `sym_*`, and V1 → V2 migration map |
| [`AGENT_MEMORY.md`](AGENT_MEMORY.md) | Engine-pinned agent craft memory (`<= 150` lines) | Decision tree, one-liners, loop recipes, and active sharp edges |
| [`../V2.lean`](../V2.lean) | Barrel import | `import ProofLib.VDec.V2` (keep as a private `import` in `Proofs/*.lean`) |

## Canonical Function Proof Shape

Generate `*Decomp.lean` with `v2 = true` in `decompile.toml` (or `arm64-decompile --v2 --emit-skeleton`) to produce a lean `checkFnDecompiled` certificate without unused V1 `VDec.Extract.*` bloat, then prove against `CallSpec` / `FnSpecAt`:

```lean
theorem foo_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fooAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded fooAtom pl)
    (hbar : ctx ⊢ FnSpecAt onExit (pl.symAddr "bar") barSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr fooAtom.id) fooSpec := by
  refine VDec.V2.liftFn_sound_decompiled fooAtom fooMachCFG fooHints fooIR fooSpec
    hcode hven foo_decompiled ?_
  v2_start as [#hctx hpre]
  iDestruct (hbar) with [#hctx] as #hbar'
  wp_steps
  wp_call barSpec
  wp_steps
  wp_ret
```

### Selecting the Soundness Bridge

| Function Shape | `FnSpecAt` Bridge | `AbiCallOk` Bridge |
| :--- | :--- | :--- |
| Relocation-free leaf (`atom.relocs = []`) | `liftFn_sound_decompiled_noRelocs` | `liftFn_abiCallOk_decompiled_noRelocs` |
| `.rodata`-only leaf (no `.call26`/`.jump26`) | `liftFn_sound_decompiled_noCallRelocs` | `liftFn_abiCallOk_decompiled_noCallRelocs` |
| Direct or tail caller | `liftFn_sound_decompiled` | `liftFn_abiCallOk_decompiled` |
| Cold/panic blocks pruned (`unreachable_blocks`) | `liftFn_sound_decompiled_deadBlocks` | `liftFn_abiCallOk_decompiled_deadBlocks` |
| Symbolic callee stack budget (`mcs : Nat`) | `liftFn_sound_decompiled_withMaxCalleeStack` | `liftFn_abiCallOk_decompiled_withMaxCalleeStack` |
| GOT-slot loads (`m.gotTargets ≠ []`) | `liftFn_sound_decompiled_got` | `liftFn_abiCallOk_decompiled_got` |

### Supported ABI & Memory Coverage

- **Full AAPCS64 GPR + FP/SIMD (`v0..v7`)**: Entry arguments, function returns (`retVRegs` on `FnHints`), and `BL` callee arguments/returns (`symSimdSigs` on `FnMachCFG`) follow canonical AAPCS64 ordering: args `[x8?] ++ x0..x(ac-1) ++ v0..v(vac-1)`, rets `x0..x(rc-1) ++ v0..v(vrc-1)`.
- **All 17 `LowIR.Op` memory operations stepped by `wp_step` / `wp_steps`**: scalar `load`/`store`, `loadD`/`storeD`, `loadQ`/`storeQ`, `loadPair64`/`storePair64`, `loadPairQ`/`storePairQ`, multi-vector `loadVecN`/`storeVecN`, and atomics `loadAtomic`/`storeAtomic`/`atomicRmw`/`cas`/`stxr`.
- **One-line V1 callee interop**: Bridge any V1 `AbiCallOk` (such as `VerifiedLibraries/*`) into `FnSpecAt` via `fnSpecAt_of_abiCallOk_c`, `fnSpecAt_of_abiCallOk_sret`, or `fnSpecAt_of_abiCallOk_ofAbiSpec` (`CallSpec.ofAbiSpec`).

## Ephemeral vs. Durable Porting Memory Convention

When porting an existing multi-file V1 proof campaign to VDec V2:

1. **Seed local ephemeral memory** in `<worktree-or-campaign>/proof-plan/PORTING_MEMORY.md` with target module dependency order, ABI/veneer mappings (`CallSpec` constructors + `FnSpecAt` bundles), and V1-to-V2 translation patterns.
2. **Maintain `proof-plan/PORTING_MEMORY.md` actively** across porting waves (recording recurring invariant idioms, slice-focusing shortcuts, and measured SLOC reductions).
3. **Distill and delete before merge**: summarize durable calling conventions, `*Wf`/`*Inv` invariants, and tactic idioms into committed `<Campaign>/Proofs/README.md`, then delete `proof-plan/` before opening/marking the PR ready.
