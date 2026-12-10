# Deterministic Iris Proof Mode (`ProofLib/IPM/`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB changes).
- **Overview**: Replaces manual AC permutation (`sep_perm`, `sep_step`, explicit `sepConj_mono_*`) with an `O(log n)` balanced hypothesis environment (`Env`, `EnvsEntails Δp Δs Q`) and a small, orthogonal, keyword-structured tactic DSL (`ipm <verb>`) over sealed `AtomSep.SepProp`. Forms the proof-mode core of **ProofLib V2** alongside [`ProofLib/ABI/README.md`](../ABI/README.md#7-prooflib-v2-abi-abstract-contracts-v2lean-v2contractlean-v2fnspecatlean) and [`ProofLib/VDec/V2/COOKBOOK.md`](../VDec/V2/COOKBOOK.md).

## Files

| File | Key Exports | Role |
| :--- | :--- | :--- |
| [`Core.lean`](Core.lean) | `ElimBupd`, `ElimUninit`, `ElimModal`, `CombineSepAs`, `WpAt`, `Env`, `EnvsEntails` | Balanced binary-tree contexts, `WpAt`/`Reaches` bridge, open typeclasses, and structural rules |
| [`Memory.lean`](Memory.lean) | `ptsTo_slice*`, `ptsTo_byte*`, `ptsTo_focus_byte`, `ptsTo_cons_eq`, `ptsToUninit_slice*`, `ptsTo_reclaim*`, `ptsTo_to_uninit`, `ptsToU{8,16,32,64,128}_to_uninit`, `ptsTo_freeze`, `ptsTo_va`, `ptsToUninit_merge`, `ptsTo_merge`, `ElimModal`/`CombineSepAs` instances | Domain memory lemmas & open typeclass instances (zero bespoke memory tactics) |
| [`Engine.lean`](Engine.lean) | `pullEnvBy?`, `frameStep`, `iFrameCore`, `@[app_delab EnvsEntails]` | Two-tier deterministic framing engine, pure side-goal solver, and Iris-style goal pretty-printer |
| [`CoreOps.lean`](CoreOps.lean) | `IPat`, `SpecArg`, `forwardLemmaCore`, `modLemmaCore`, `specializeHypCore`, `combineHypsCore` | Syntax-agnostic semantic operations with premise-directed lemma elaboration and auto `Prop` discharge |
| [`Dsl.lean`](Dsl.lean) | `ipm enter`/`exit`/`intro`, `ipm have`, `ipm update`, `ipm goal`, `ipm frame`, `ipm ctx` | Canonical structured keyword-clause IPM DSL (1 top-level prefix, 6 orthogonal verbs) |
| [`Tactics.lean`](Tactics.lean) | `iStart`, `iIntros`, `iDestruct`, `iFrame`, ... | Legacy `i*` tactics retained for backwards compatibility during incremental migration |

## Structured `ipm <verb>` DSL Reference (`Dsl.lean`)

- **Patterns (`ipmPat`)**: `h` (spatial), `pers h` (persistent), `pure x` / `pure _` (pure fact or binder), `mod p` (`ElimModal`), `drop` / `_` (clear), `[p1, p2]` (`∗`), `exists x, p` / `⟨x, p⟩` (`∃ₛ`), `(p1 | p2)` (`∨ₛ`). All pattern keywords are non-reserved and never shadow Lean identifiers.
- **1. Mode & Intros**: `ipm enter`, `ipm enter as <pat>`, `ipm exit`, `ipm intro <pat1>, <pat2>, ...`.
- **2. Forward Reasoning (`ipm have`)**:
  - Destruct: `ipm have <pat> from hyp <h>`
  - Multi-arg wand/forall application: `ipm have <pat> from hyp <h> with [val t, proof hp, hyp hArg, pers hRo]` (`proof _` auto-discharges via `omega`/`bv_omega`/`rfl`)
  - Lemma entailment (premise-directed implicit inference + auto `Prop` discharge): `ipm have <pat> consuming [h1, h2] by <lem>` (shorthand `consuming h` for 1 hyp, or bare `by <lem>` from `emp`/auto-match)
  - Non-consuming borrow (pure facts or persistent projections): `ipm have <pat> borrowing [h] by <lem>` (shorthand `borrowing h`)
  - Open merging (`CombineSepAs` auto-merges adjacent `ptsToUninit`/`ptsTo`, falls back to `∗`): `ipm have hOut := combine [h1, h2]`
- **3. Modalities (`ipm update`, via open `ElimModal`)**:
  - `ipm update intro` (introduces `|==>` or `□`)
  - `ipm update <pat> from hyp <h>` (eliminates `|==>` OR materializes `ptsToUninit` into `exists bs, [pure hlen, hbuf]`)
  - `ipm update <pat> consuming [h1, ...] by <lem>` (applies view-shifts such as `ptsTo_reclaim_len n`, `ptsToU{8,16,32,64,128}_to_uninit`, or `ptsTo_freeze`)
- **4. Goal Connectives & Backward Chaining (`ipm goal`)**:
  - `ipm goal split` (`∧ₛ`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, `□ P ∗ Q`), `ipm goal split left [hs]`, `ipm goal split right [hs]`
  - `ipm goal left`, `ipm goal right`, `ipm goal exists t1, ...`, `ipm goal pure`
  - `ipm goal apply hyp <h>`, `ipm goal apply by <lem>`, `ipm goal exact <h>`, `ipm goal assumption`
- **5. Deterministic Framing (`ipm frame`)**: `ipm frame`, `ipm frame [h1, h2]`, `ipm frame!`.
- **6. Context Housekeeping (`ipm ctx`)**: `ipm ctx clear [h1, h2]`, `ipm ctx rename h1 to h2`, `ipm ctx unfold [Pred1, Pred2]`, `ipm ctx norm`.

## Memory Operations Without Bespoke Tactics (`Memory.lean`)

All memory slicing, materialization, reclamation, and merging work uniformly through `ipm have` / `ipm update` using ordinary theorems in `ProofLib/IPM/Memory.lean`:

```lean
ipm enter as [hu, hr]
ipm have [huLo, huHi] consuming hu by ptsToUninit_slice0 8
ipm update exists bs, [pure hlen, hbuf] from hyp huLo
ipm have hbuf' consuming hbuf by hwrite bs hlen
ipm update huLo' consuming hbuf' by ptsTo_reclaim_len 8
ipm have huAll := combine [huLo', huHi]
ipm goal apply by hdone
ipm frame
```

## Legacy `i*` Tactics (`Tactics.lean`)

Existing `iStart` / `iIntros` / `iDestruct` / `iMod` / `iSplit*` / `iFrame*` / `iApply` / `iSpecialize` / `iApplyWand` / `iPure` / `iFocus*` tactics remain available in [`Tactics.lean`](Tactics.lean) during incremental migration of existing proofs and will be retired in a follow-up migration PR.
