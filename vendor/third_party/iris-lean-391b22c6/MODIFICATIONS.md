# Local Modifications to `iris-lean` (`391b22c69f63169c3b1c9dbb0ff736ebeef6514f`)

Out of **77** vendored `.lean` files in `third_party/iris-lean-391b22c6/`, **59** are byte-for-byte identical to upstream `https://github.com/leanprover-community/iris-lean` (`Iris/` subdirectory) at commit `391b22c69f63169c3b1c9dbb0ff736ebeef6514f`.

The **18** files below carry minimal decoupling edits so the `Algebra + BI + UPred` core builds standalone without `Batteries`, `Iris.ProofMode`, `Iris.ProgramLogic`, `Iris.HeapLang`, `Iris.Std.Rewrite` (`public import Lean.Elab.Tactic`), or `Qq`. Every listed file carries a `-- Modified by Google LLC: ...` marker directly below its upstream copyright header per Apache-2.0 §4(b), verified by `scripts/check_vendored_upstream.py`.

## Modified Files

| Path | Summary of Modification |
| --- | --- |
| `Iris.lean` | Trim umbrella imports to the vendored `Iris.Algebra`, `Iris.Algebra.Lib.{DFracAgree,ExclAuth,FracAuth,MonoNat}`, `Iris.BI`, and `Iris.Instances.UPred.Instance` modules. |
| `Iris/Init.lean` | Remove `public meta import Iris.Std.Linter` so upstream style linters and `Batteries.Tactic.Lint` are not pulled into the vendored core. |
| `Iris/Algebra.lean` | Trim umbrella imports to the 24 vendored OFE/CMRA camera modules. |
| `Iris/Algebra/BigOp.lean` | Remove unused `import Batteries.Data.List.Perm`. |
| `Iris/Algebra/IsOp.lean` | Replace `public import Iris.ProofMode.SynthInstanceAttr` with inline pure `InOut` / `semiOutParamIPM` definitions (6 lines), expose `IsOp.Direction.toInOut`, and drop `@[ipm_class]` / `@[ipm_backtrack]` attributes. |
| `Iris/BI.lean` | Trim umbrella imports to the 17 vendored BI modules (excluding `Embedding`, `MonPred`, and `SbiUnfold`, which import `Iris.ProofMode`). |
| `Iris/BI/BIBase.lean` | Remove `public import Iris.Std.Rewrite` so `Iris.BI` does not transitively `public import Lean.Elab.Tactic` into downstream proof files. |
| `Iris/BI/BI.lean` | Remove `@[rw_mono_rule]` attributes (defined in excluded `Iris.Std.Rewrite`). |
| `Iris/BI/BigOp/BigSepMap.lean` | Remove unused `import Batteries.Data.List.Perm`. |
| `Iris/BI/DerivedLaws.lean` | Remove `public import Iris.Std.Rewrite` and `@[rw_mono_rule]` attributes. |
| `Iris/BI/DerivedLawsLater.lean` | Remove `public import Iris.Std.Rewrite` and `@[rw_mono_rule]` attributes. |
| `Iris/Instances/UPred/Instance.lean` | Remove `public import Iris.BI.Lib.BUpdPlain` and the two `BUpdPlain_bupd*` compatibility lemmas so `UPred` does not pull in `Iris.ProofMode` and `Qq`. |
| `Iris/Std/FromMathlib.lean` | Remove `public import Batteries.Data.List.Basic`, drop unused `forall₂_zip`, and add `nodup_length_le_of_subset` using Lean `Init` list lemmas. |
| `Iris/Std/GenMultiSets.lean` | Remove unused `public import Batteries.Data.List.Perm`. |
| `Iris/Std/GenSets.lean` | Remove `import Batteries.Data.List.Perm` and use `FromMathlib.nodup_length_le_of_subset`. |
| `Iris/Std/Infinite.lean` | Remove `import Batteries.Data.List.Perm` and use `FromMathlib.nodup_length_le_of_subset`. |
| `Iris/Std/List.lean` | Remove `import Batteries.Data.List.{Basic,Perm}` and unused `List.Forall₂` lemmas. |
| `Iris/Std/PartialMap.lean` | Remove unused `import Batteries.Data.List.Perm`. |
