# Hashbrown Machine Proofs (`CaseStudies/Hashbrown/Proofs/`)

- **Layer / Role**: Untrusted verification proofs (`Role::Proof`, `0` TCB surface). Trusted whole-binary contracts live in [`../Spec/Top.lean`](../Spec/Top.lean) and closed end-to-end theorems in [`../Theorems/Top.lean`](../Theorems/Top.lean).

## Module Map & Invariants

- [`Base.lean`](Base.lean): `RawMapHdr`, `rawMapHdrOwn`, `TableBackingOwn`, `TableBucketsOwn`, and `U64MapOwn` tying the 32-byte `RawTable` header (`ctrl`, `bucketMask`, `growthLeft`, `items`) and backing allocation to `SwissTableInv` and `RefinesAssocMap`.
- [`MapSpecs.lean`](MapSpecs.lean): Shared AAPCS64 contracts (`hbNewSpec`, `hbLenSpec`, `hbIsEmptySpec`, `hbClearSpec`, `hbContainsKeySpec`, `hbGetSpec`, `hbRemoveSpec`, `hbDropSpec`, `hbWithCapacitySpec`, `hbInsertSpec`) and the `HashbrownMapOps` interface bundle consumed by [`RustMain.lean`](RustMain.lean) and [`Link.lean`](Link.lean).
- **VDec V2 + IPM + ABI V2 proofs** ([`Len.lean`](Len.lean), [`IsEmpty.lean`](IsEmpty.lean), [`Clear.lean`](Clear.lean), [`New.lean`](New.lean), [`Drop.lean`](Drop.lean), [`ContainsKey.lean`](ContainsKey.lean), [`Get.lean`](Get.lean)):
  - Decompiled via [`Build/decompile.toml`](Build/decompile.toml) (`LenDecomp`, `IsEmptyDecomp`, `ClearDecomp`, `NewDecomp`, `DropDecomp`, `ContainsKeyDecomp`, `GetDecomp`, `RemoveDecomp`) and lifted with `VDec.V2.liftFn_abiCallOk_decompiled*`.
  - Keep `import ProofLib.VDec.V2` and `import CaseStudies.Hashbrown.Generated.*Decomp` private inside plain `public section` (`module` isolation).
- **V1 VDec / AtomSep proofs**: [`Remove.lean`](Remove.lean), [`WithCapacity.lean`](WithCapacity.lean), [`Insert.lean`](Insert.lean), [`RehashInPlace.lean`](RehashInPlace.lean), [`ReserveRehash.lean`](ReserveRehash.lean), [`ReserveRehashTop.lean`](ReserveRehashTop.lean).

## VDec V2 + IPM Porting Idioms

1. **Zero-bridge `CallSpec` export**: `CallSpec.fn1` / `fn1_void` / `fn2` / `fn2_pair` / `sret0` are definitionally equal to `MapSpecs.lean`'s `hb*Spec`, so `liftFn_abiCallOk_decompiled*` discharges `AbiCallOk ... (hb*Spec ...)` directly.
2. **Free variables in `hchkSpec`**: Pass `(hchkSpec := by dsimp only [CallSpec.fn2]; decide)` (adjust constructor) when the `CallSpec` captures free parameters (`block`, `mapPtr`, `entries`, `m`).
3. **Opening `U64MapOwn` safely**: For simple functions (`Len`, `IsEmpty`, `Clear`), unfold `U64MapOwn rawMapHdrOwn ptsToU64` + `iDestruct`. For probe/loop functions where `U64MapOwn` also stays folded in `post` (`ContainsKey`, `Get`), define a 3-line `u64MapOwn_open` lemma + `iDestruct (u64MapOwn_open ...)` and finish returns with `wp_ret_raw`.
4. **SwissTable NEON probe loops (`ContainsKey`, `Get`)**: Decompose into `inner_loop` + `outer_loop` helpers proving `P ⊢ wpBlock ...` by **plain structural recursion** on `rem : Nat` (parameterized over `{cfg allocaBase post tailPost} {Frame}` and return continuations `hret0`/`hret1`), using `iFocusRo` + `iApplyWand` for read-only ctrl-group slices and an inductive `tableBucketsOwn_focus_key` wand for key/value slot reads.
5. **Callees, tail calls, & veneers (`Clear`, `Drop`)**:
   - ROData-only leaves (`New`): use `liftFn_abiCallOk_decompiled_noCallRelocs` (zero veneer proof) + `roDataAtomLoaded_realizes_bytes` + `wp_steps` (`loadPairQ`/`storePairQ` built in).
   - Call/tail-call atoms (`Clear`, `Drop`): discharge `AtomVeneersLoaded` via `atomVeneersLoaded_of_relocs` + `*_relocs_eq`, import V1 callees via `fnSpecAt_of_abiCallOk_conseq`, rewrite `CallCfg.ofFn ... .symAddr idx` to `pl.symAddr "<name>"`, and step with `wp_call <spec>` or `wp_tail_call <spec>`.
   - Apply bucket ghost updates directly inside IPM with `iMod (tableBucketsOwn_to_empty h.ctrl entries)`.
6. **Post-load normalization**: Rewrite loaded 64-bit header fields via `simp only [word64OfBytesLE_leBytes64]` and flags via the `@[simp]` `AtomSep.conditionHolds_*_subPState` family.
