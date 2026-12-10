# ProofLib V2 Agent Craft Memory (`ProofLib/VDec/V2/`)

Compact, engine-pinned cheatsheet (`<= 150` lines) for authoring and porting proofs with `ProofLib.VDec.V2`, `ProofLib.ABI.V2`, and `ProofLib.IPM`. Read this before opening `ProofLib/VDec/V2/*.lean`; see [`COOKBOOK.md`](COOKBOOK.md) for 5 full worked recipes.

## 1. Fast Decision Tree (Check Before Writing Code)
1. Run `arm64-decompile --inspect --atoms <AtomsFile> --atom <sym>` (or `--list` / `--plan --emit-toml`) — prints inferred entry args/rets (GPR + FP/SIMD `v0..v7`), callees + ready-to-paste `call_sigs`, jump tables, cold/panic `unreachable_blocks`, and a ready-to-paste `v2 = true` `[[fn]]` stanza without writing files.
2. **Default to Full VDec V2** (`v2 = true` in `decompile.toml`, private `import ProofLib.VDec.V2` + `import <Generated.*Decomp>` inside `module` + plain `public section`). VDec V2 supports GPR + FP/SIMD `v0..v7` args/returns AND `BL` callees (`symSimdSigs`/`retVRegs`), all 17 `LowIR.Op` memory ops (scalar, FP/SIMD, `loadVecN`/`storeVecN`, atomics), `Term.switch`, `allocas`, GOT, and `unreachable_blocks`.
3. Skip VDec ONLY for `SVC #0` syscall stubs, tiny hand-written assembly wrappers (`< 20` insns), or per-atom unsupported instructions → use **Hybrid `ProofLib.IPM` + `ProofLib.ABI.V2` + `sym_*`**.

## 2. Entry & V1 Interop One-Liners
- **Relocation-free leaf** (`atom.relocs = []`): `VDec.V2.liftFn_abiCallOk_decompiled_noRelocs` (or `liftFn_sound_decompiled_noRelocs`).
- **ROData-only leaf** (no `.call26`/`.jump26`): `VDec.V2.liftFn_abiCallOk_decompiled_noCallRelocs` (zero veneer boilerplate).
- **Caller / tail-caller**: `VDec.V2.liftFn_abiCallOk_decompiled` + `atomVeneersLoaded_of_relocs`.
- **Dead/cold blocks, GOT, or symbolic stack budget**: `liftFn_abiCallOk_decompiled_deadBlocks`, `liftFn_abiCallOk_decompiled_got`, `liftFn_abiCallOk_decompiled_withMaxCalleeStack` (and `liftFn_sound_decompiled_*` siblings).
- **One-line V1 `AbiCallOk` → V2 `FnSpecAt` bridge**: `fnSpecAt_of_abiCallOk_c nArgs nRets hok`, `fnSpecAt_of_abiCallOk_sret nArgs hok`, or `fnSpecAt_of_abiCallOk_ofAbiSpec sig hok` (uses `CallSpec.ofAbiSpec`, zero duplicate spec boilerplate). Also direct `fnSpecAt_mono` and `fnSpecAt_frame`.
- **Typed `CallSpec` constructors**: `fn0`–`fn8`, `fn0_void`–`fn8_void`, `fn0_pair`–`fn4_pair`, `sret0`–`sret4`, and FP/SIMD `fn_v1`, `fn_v2`, `fn_x1_v1`, `fn_x2_v1`, `fn_x1_v1_pair`, `fn_v1_ret_v1`, `fn_v2_ret_v1`, `fn_x1_v1_ret_v1`, `fn_v1_void`, `fn_x1_v1_void` (always pass `pre :=` / `post :=` by name when `stackNeed` is set; accessors `a64`/`a128`; canonical AAPCS64 ordering: args `[x8?] ++ x0..x(ac-1) ++ v0..v(vac-1)`, rets `x0..x(rc-1) ++ v0..v(vrc-1)`). For callee specs inside `FnSpecAt`, prefer `private def` (not `abbrev`) so `FnSpecAt` stays syntactically folded during `iFrame!`.
- **Free variables in `hchkSpec`**: Pass `(hchkSpec := by dsimp only [myCallSpec, CallSpec.fnN]; decide)` (or `decide_eq_true` for symbolic `stackNeed`).

## 3. Core Tactic Quick Reference
- **VDec V2 stepping**:
  - `v2_start` / **`v2_start as pat`** (e.g. `v2_start as [#hctx [h1 h2]]`): introduces `allocaBase args hab hmatch`, unpacks `args` (`a0, a1, ...`), unfolds `@[reducible]` `CallSpec`s, expands `allocasUninit`, strips trailing `∗ emp`, enters IPM (`iStart`), and normalizes IR.
  - `wp_steps` / `wp_step`: steps `wpBlock`, `.pure`, `.undef64`, and **all 17 `LowIR.Op` memory ops**: scalar `load`/`store`, `loadD`/`storeD`, `loadQ`/`storeQ`, `loadPair64`/`storePair64`, `loadPairQ`/`storePairQ`, multi-vector `loadVecN`/`storeVecN`, and atomics `loadAtomic`/`storeAtomic`/`atomicRmw`/`cas`/`stxr` (auto-carving `ptsToUninit` and stopping cleanly on unrewritten symbolic addresses).
  - **`wp_branch hbr`** (auto-intros `hbr`, simplifies `evalCond`/`Val.as*`, reduces branch args), `wp_jump`, `wp_switch`, `wp_call spec`, `wp_tail_call spec`, `wp_call_noret spec`, `wp_unreachable`.
  - `wp_ret` (steps `Term.ret` + `try iFrame!`) vs. **`wp_ret_raw`** (no `iFrame!` — use when `post` is a folded user predicate).
- **IPM context, framing, & modalities**:
  - `iStart` / `iStart as pat` / `iStop`, `iIntros pat*`, `iDestruct h/(e) [with [h1 ...]] as pat` (pulls from both `Δp` and `Δs`), `iExists w1, ...`, `iPureIntro`, `iLeft`/`iRight`, **`iSplit`** (handles `P ∧ₛ Q`, pure `∗`, AND persistent-left `□ P ∗ Q` / persistent-right `Q ∗ □ P`!), `iSplitL [hs]` / `iSplitR [hs]`.
  - `iExact [#]h`, `iAssumption`, `iClear hs`, `iRename [#]h1 to [#]h2` (both `Δs` & `Δp`), **`iCombine h1 h2 ... hn as hOut`** (n-ary!), `iFrame [[hs]]`, **`iFrame!`** (persistent-right fixed; `trySolvePureGoal` discharges `List.length` & `leBytes`).
  - **`iApply h/(e)`** (auto-instantiates leading `∀ₛ` quantifiers before peeling `-∗`!), **`iSpecialize h with a1 a2 ...`** (multi-arg chains mixing terms, `%hp`, `hArg`, and `#hArg`!), **`iApplyWand [#]hw [#]ha as [#]ho`** (searches both `Δp` and `Δs`!), `iPure h with lem as %hp` (non-consuming).
  - `iModIntro`, `iMod h/(e) [with [h1 ...]] as pat` (pulls from `Δp` & `Δs`), `iMaterialize h as ⟨%bs, %hlen, h'⟩`, `iUnfold [Pred]`, `iNorm`.
- **Byte slicing & uninit focusing**:
  - **`iFocus h at off, len as [hSub hBack]`**: RW slice on `.full` `ptsTo` AND `ptsToUninit` (`off = 0` emits clean `bs.take len` / `bs' ++ bs.drop len`).
  - **`iFocusRo h at off, len as [hSub hBack]`** (spatial RO/fractional) and **`iFocusRo #h at off, len as #hSub`** (persistent `.rodata` projection directly into `Δp`, zero wand).

## 4. Loop & Decomposition Recipes
1. **Simple single loop**: Stay in IPM mode and call `wp_nat_loop Inv with measure` or `wp_loop R hwf Inv` (never `iStop; refine Entails.trans ...`, which collapses multi-leaf `Δs` into one opaque `(Env.node ...).interp` leaf).
2. **Nested or large loops**: Decompose each inner loop into a `private theorem my_loop : P ⊢ VDec.V2.wpBlock ...` proved by **plain structural recursion or `Nat.strongRecOn`** (avoid `termination_by` WF recursion on IPM goals), parameterized over `{cfg allocaBase post tailPost}` with CPS wand continuations (`ptsTo ... -∗ post ...`) so `iApply` + `iFrame` compose linearly.
3. **Aliasing-safe single-buffer load + store**: `wp_steps` → `iFocusRo` `src` → `wp_step` → `iApplyWand` → `wp_steps` → `iFocus` `dst` → `wp_step` → `iSpecialize` back wand.

## 5. Active Sharp Edges & 1-Line Fixes
- **Entry arg naming & substitution**: Prefer `v2_start as [#hctx [h1 h2]]` over auto-generated `H111` names. After destructing entry equalities, use `subst a0 a1` (not `rcases hx with ⟨rfl, rfl⟩`, which eliminates user parameters instead of IR args).
- **Opening predicates without unfolding `post`**: Write a 3-line `myOwn_open : MyOwn ... ⊢ ∃ₛ ...` lemma and use `iDestruct (myOwn_open ...) as ...` instead of `unfold MyOwn`.
- **Slow `rw` through `let`-bound slices**: Never `rw` directly through a `let`-bound slice inside a large `EnvsEntails` goal (`kabstract` stalls). Bind `have h : ... := ...` first, then `rw [h]`.
- **Flag decoding**: `AtomSep.conditionHolds_*_subPState` (`EQ`/`NE`/`CS`/`CC`/`HI`/`LS`/`GE`/`GT`/`LE`/`LT`) are `@[simp]`; combine with `BitVec.le_def`/`BitVec.lt_def`.
- **Concrete `symAddrOfSigs`**: `wp_call` / `wp_tail_call` reduce concrete `symAddrOfSigs` automatically; if needed manually, use `simp [VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, myMachCFG, LinkPlacement.targetBase]`.
- **ROData relocations in IPM**: Use `roDataAtomLoaded_realizes_bytes` + `iDestruct (hroBytes) with [#hctx] as #hro` + `iFocusRo #hro at off, len as #hSub`.
- **Hybrid `sym_open_inv` + `CallSpec`**: `sym_open_inv` natively opens `AbiCallOk` goals backed by `CallSpec.toAbiSpec`.

## 6. Theorem Discovery & Pre-Helper Gate
- **Search before proving**: Run `lean-ide search --pattern '<shape>'` (matches Unicode/ASCII operators, dot projections, and Lean `Init`/`Std` in `< 50 ms`) or `lean-ide suggest <file> <line>` (non-mutating warm-LSP `exact?`/`apply?`). See [`ProofLib/CAPABILITY_MAP.md`](../../CAPABILITY_MAP.md) for module pointers.
- **Escalate on miss**: After 1 missed direct search—or before authoring any generic `MProgOk`/`SepProp`/`BitVec`/`List` helper—delegate to the read-only `theorem-finder` subagent (`.agents/agents/theorem-finder/agent.md`).
