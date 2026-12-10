# `ProofLib/ABI`: `#derive_fn_specs`, `x8` `sret`, `.rodata` Vtables, & Rust Layouts

`ProofLib/ABI/` bridges relocatable atom proofs to symbol-level `@[fn_spec]` contracts, automatic `FrameX16`/`FrameX30` synthesis, AAPCS64 indirect-result (`x8` `sret`) buffers, relocated `.rodata` / `.data.rel.ro` pointer tables, `rustc` memory/niche representations, PC-relative jump tables, and ProofLib V2 ABI-abstract contracts:
- [`DeriveFnSpecs.lean`](DeriveFnSpecs.lean) (`namespace AtomSep`): `#derive_fn_specs` (`sym`, `alias`, `unit`).
- [`FrameAuto.lean`](FrameAuto.lean) (`namespace AtomSep.FrameAuto`): `abi_frame_regs` tactic and `#derive_abi_frames` command for `AbiSpec.FrameX16` / `AbiSpec.FrameX30`.
- [`Sret.lean`](Sret.lean) (`namespace AtomSep`): `AbiSpec.sretUninit`, `AbiSpec.sretBytes`, `AbiCallOkSret`.
- [`StructPack.lean`](StructPack.lean) (`namespace AtomSep.StructPack`): `@[abi_struct_pack]` and `#abi_struct_pack` automatic `@[irreducible]` byte-packer generator.
- [`RodataReloc.lean`](RodataReloc.lean) (`namespace AtomSep.ObjLink`): `checkRODataRelocs`, `realizeRODataBytes`.
- [`RustRepr.lean`](RustRepr.lean) (`namespace AtomSep.ABI.Rust`): slices, `Vec<u8>`, `String`, niche `Option`/`Result`, `dropInPlaceSpec`, and `sym_br_table`.
- [`V2.lean`](V2.lean), [`V2/Contract.lean`](V2/Contract.lean), & [`V2/FnSpecAt.lean`](V2/FnSpecAt.lean) (`namespace AtomSep.ABI.V2`, canonical V2 contracts): ABI-abstract `CallSpec` (`fn0`–`fn8`, `fn0_void`–`fn8_void`, `fn0_pair`–`fn4_pair`, `sret0`–`sret4`, FP/SIMD `fn_v*`, `CallSpec.ofAbiSpec`), `FnSpecAt` (with `fnSpecAt_of_abiCallOk_c`/`sret`/`ofAbiSpec`, `fnSpecAt_mono`, `fnSpecAt_frame`), `SymFnSpec`, `AtomVeneersLoaded`, and `GotSlotsLoaded`.

---

## 1. `#derive_fn_specs` Symbol & Trampoline Synthesis ([`DeriveFnSpecs.lean`](DeriveFnSpecs.lean))

Always prove `<fn>_atom_ok` at `pl.atomAddr <fn>Atom.id` first, then synthesize the `@[fn_spec]` symbol contract in one line instead of writing boilerplate `hsym` wrapper theorems by hand:

| Exact Command Syntax | Generated Theorem(s) & Behavior |
|---|---|
| `[private] #derive_fn_specs sym "fn_sym" from <fn_atom_ok> [as <fn_sym_ok>]` | Synthesizes `@[fn_spec "fn_sym"] theorem <fn_sym_ok>` concluding `AbiCallOk onExit (pl.symAddr "fn_sym") ctx spec`, automatically inserting `(hsym : pl.symAddr "fn_sym" = pl.atomAddr fnAtom.id)`. Emits a warning if `spec`'s head constant lacks `@[expose]`. |
| `[private] #derive_fn_specs alias "alias_sym" atom <aliasAtom> [to <callee_sym_ok>] [as <base>] [using <hx16>]` | Verifies a 1-instruction `.jump26` tail-call trampoline `CodeAtom` (`b callee`) against `<callee_sym_ok>` (or `@[fn_spec]` lookup), emitting **both** `<base>_atom_ok` (with optional linker veneer support) and `@[fn_spec "alias_sym"] <base>_sym_ok`. Discharges `FrameX16` via `<hx16>` or `by intro _ _; rfl`. |
| `[private] #derive_fn_specs unit <myObjUnit>` | Scans all strong zero-offset `ExportDef`s of `<myObjUnit> : ObjUnit`, deriving `@[fn_spec]` symbol contracts for proved atoms and both `*_atom_ok` + `*_sym_ok` for 1-instruction `.jump26` alias trampolines. |

---

## 2. AAPCS64 `x8` Indirect-Result (`sret`) Combinators ([`Sret.lean`](Sret.lean))

In AAPCS64, C and Rust subroutines returning structs larger than 16 bytes (such as `Vec<u8>`, `String`, `Option<Vec<u8>>`, or 24+-byte structs) receive a caller-allocated output pointer in **`rb.x8`**. Note that `x8` is **caller-saved** (`rb'.x8` need not equal `rb.x8`), so postconditions must index the output buffer at **`rb.x8`** (the entry register state), never `rb'.x8`!

| Combinator (`AtomSep.AbiSpec` / `AtomSep.AbiCallOk`) | Signature & Usage |
|---|---|
| `AbiSpec.sretUninit stackNeed outSize argPre sretPost (frame := emp)` | `@[expose]` `AbiSpec` requiring `ptsToUninit rb.x8 outSize ∗ argPre rb ∗ frame` and establishing `sretPost rb.x8 rb rb' ∗ frame`. |
| `AbiSpec.sretBytes stackNeed outSize argPre outBytes (extraPost := ...) (frame := emp)` | `@[expose]` `AbiSpec` initializing `ptsToUninit rb.x8 outSize` to `ptsTo rb.x8 .full (outBytes rb rb') ∗ extraPost rb rb' ∗ frame`. |
| `AbiSpec.withSretUninit base outSize sretPost`<br>`AbiSpec.withSretPtsTo base oldBytes sretPost` | Augments an existing `base : AbiSpec` with an uninitialized or initialized `rb.x8` buffer. |
| `AbiCallOkSret onExit entry ctx stackNeed outSize argPre sretPost` | Shorthand for `AbiCallOk onExit entry ctx (AbiSpec.sretUninit ...)`. |
| `AbiCallOk.of_sret_exact_stack` / `AbiCallOk.of_sretBytes_exact_stack` | Callee entry rules reducing `∀ cap ≥ stackNeed` to exact `StackBelow rb.sp stackNeed` with `ptsToUninit rb.x8 outSize` ready for `stack_frame split rb.x8 [...]`. |
| `sretUninit_frameX16` / `_frameX30`, `sretBytes_frameX16` / `_frameX30` | Automatic `FrameX16` and `FrameX30` preservation lemmas (default auto-params `by intro _ _; rfl`). |

**Caller side**: Allocate the stack frame (`sym_stack_alloc N`), carve out the `outSize`-byte `x8` slot via `stack_frame split (rb0.sp - N#64) [..., outSize, ...]`, step up to `BL`, and run `sym_call` — `sym_call` matches `ptsToUninit rb.x8 outSize` automatically!

---

## 3. `.rodata` / `.data.rel.ro` Pointer-Table Realization ([`RodataReloc.lean`](RodataReloc.lean))

Read-only data atoms containing `.abs64` function/data pointers (Rust trait/drop vtables, static slices, C dispatch tables) or `.abs32` words live in `AtomSep.ObjLink`:

- **Automatic stepper integration (`zero` manual lemmas for `.abs64` loads!)**: Whenever `RODataAtomLoaded vtableAtom pl` is in the persistent context `ctx`, **`sym_step` and `sym_block` automatically resolve 8-byte `LDR`s from `.abs64` relocation slots** directly to `pl.resolveTarget r.target r.addend` (e.g., `pl.symAddr "my_drop_fn"`), ready for an immediate `sym_call` on the following `BLR`!
- **Explicit byte-spine realization** (when slicing mixed static bytes + `.abs64`/`.abs32` entries):
  - `checkRODataRelocs (atom : ObjDataAtom) : Bool` — placement-independent check (`by decide` on any concrete `atom`, even over symbolic `pl`!).
  - `realizeRODataBytes (atom : ObjDataAtom) (pl : LinkPlacement) : List (BitVec 8)` — `@[expose]` right-associated `++` spine of static byte slices and `leBytes64 (pl.resolveTarget ...)` chunks.
  - `roDataAtomLoaded_realizes_bytes`, `rwDataAtomInit_realizes_bytes`, `roDataAtomLoaded_extract_subslice`.

---

## 4. `rustc` Memory Layouts, Niche Types, & Jump Tables ([`RustRepr.lean`](RustRepr.lean))

Open with `open AtomSep.ABI.Rust`:

### Canonical `rustc` AArch64 Representations

| Category | Key Predicates & Helpers (`AtomSep.ABI.Rust`) | Layout & Invariant Invariants |
|---|---|---|
| Slices (`&[u8]`, `&mut [u8]`) | `rustFatPtrBytes ptr len`, `RustSliceOwn dq ptr len bs`, `RustSliceAt dq slotAddr bs slotDq` | 16-byte `[ptr, len]`. Handles `len = 0` dangling non-null `ptr ≠ 0#64` (`1#64`) cleanly without requiring mapped bytes, and `0 < ptr.toNat < 2^63` (`ptr.toNat + len ≤ USER_VA_LIMIT`). |
| `Vec<u8>` & `String` | `rustVecBytes cap ptr len`, `RustVecBufOwn block cap ptr bs`, `RustVecOwn`, `RustVecAtPtr`, `RustVecAt`, `RustVecAnyCapAt`, `IsValidUtf8Bytes`, `RustStringBufOwn`, `RustStringOwn`, `RustStringAt` | **24-byte `[cap (+0), ptr (+8), len (+16)]`** (`rustc` standard field order!). `cap = 0` holds zero heap allocation with non-null dangling `ptr` (`0 < ptr.toNat < 2^63`); `0 < cap` owns `block ptr cap ∗ ptsTo ptr .full bs ∗ ptsToUninit (ptr + bs.length) (cap - bs.length)` with `cap < 2^63`. |
| Niche `Option<T>` | `NicheNoneSlotAt`, `NicheOptionOwn`, `NicheOptionTagAt`, `NicheOptionPtrAt`, `NicheOptionVecPtrAt`, `NicheOptionVecCapMaxAt` | Supports both pointer-zero niche (`ptr = 0#64` at `+8`, discriminated by `cbz` or signed `cmp ptr, #0; b.le` via `user_va_lt_two_pow_63`) and `usize::MAX` capacity niche (`cap = -1` at `+0`, `cmn cap, #1; b.eq`). |
| Cascading Niche `Result<T, E>` | `negNicheTag`, `NicheTagEntry`, `nicheErrUnit`, `NicheResultAt`, `NicheResultReg` | Table-driven negative niche tags (`-1`, `-2`, ...) at configurable `tagOff` or in `(x0, x1)`, with `extract_tag_u64`, `is_ok_of_tag_not_in_errs`, and `is_err_of_tag_eq`. |
| `sret` & `drop_in_place` | `SretSlotOwn` (`SretOwn`), `sretSlotSpec`, `dropInPlaceSpec`, `drop_noop_spec`, `drop_option_vec_spec` | Connects `sret` slots with Rust drop glue, returning `ptsToUninit slotPtr sz` + updated `HeapInv` so the caller can run `stack_frame join` and `sym_stack_free`. |

### PC-Relative `.rodata` Jump-Table Dispatch (`sym_br_table`)

LLVM compiles dense `match` / `switch` blocks on AArch64 into `ADRP + ADD :lo12: + LDRB/LDRSB/LDRH/LDRSH/LDRSW + ADR + ADD lsl #2 + BR` backed by a `.rodata` offset table `RODataAtomLoaded tableAtom pl`:

- **`case_br_table <idxTerm> <hLtTerm>`**: Given `<idxTerm> : BitVec 64` and `<hLtTerm> : <idxTerm>.toNat < N` (for closed literal `N`), splits the goal into `N` subgoals substituting `<idxTerm> = 0#64`, ..., `(N - 1)#64`.
- **`sym_br_table <idxTerm> <hLtTerm>`** (or bare **`sym_br_table`** when `<idxTerm>` is already a concrete literal): Runs `case_br_table` (if given), steps the entire 5–6 instruction table-load + `BR` sequence in each arm against `RODataAtomLoaded tableAtom pl`, and canonicalizes every landing PC to `pl.atomAddr codeAtom.id + armOff#64`!
  - **Tip**: Run **`norm_regs`** right before `sym_br_table` if `regsOwn rb` has not yet been expanded into `MachineRegs.mk`.

---

## 5. Automatic `@[irreducible]` Struct Byte Packers ([`StructPack.lean`](StructPack.lean))

Instead of manually marking wide `List (BitVec 8)` struct packers `@[irreducible]` and hand-proving `.length`, `readSlice`, and `writeSlice` lemmas for every field, annotate the packer with **`@[abi_struct_pack]`** (global attribute, never `local`/`scoped`) or run **`[private] #abi_struct_pack <defName>`** right after the definition:

| Syntax | Generated `@[simp]` Theorems & Effect |
|---|---|
| `@[abi_struct_pack] def packWidget ... : List (BitVec 8) := ...` | Proves and registers `<name>_length`, `<name>_readSlice_<off>` (for every fixed-width chunk at byte offset `<off>`), and `<name>_writeSlice_<off>` (field updaters for curried parameters and non-dependent structure fields `{ s with f := v }`), then marks `<name>` **`@[irreducible]`**. |
| `[private] #abi_struct_pack <defName>` | Same derivation for an existing `def`; honors surrounding `public section` / `private` visibility (always emits private lemmas when `<defName>` itself is `private`). |

Supports little-endian encoders (`leBytes16`/`32`/`64`/`128`, `bytesOfWordLE`, `bytesLE`, single-byte `[b]`), padding/constant `List.replicate k v`, and nested `@[abi_struct_pack]` packers:

```lean
structure WidgetHeader where
  tag   : BitVec 32
  flags : BitVec 32
  ptr   : BitVec 64

@[abi_struct_pack] def packWidgetHeader (h : WidgetHeader) : List (BitVec 8) :=
  leBytes32 h.tag ++ leBytes32 h.flags ++ leBytes64 h.ptr
-- Automatically registers @[simp] packWidgetHeader_length (= 16),
-- packWidgetHeader_readSlice_{0,4,8}, packWidgetHeader_writeSlice_{0,4,8},
-- and marks `packWidgetHeader` `@[irreducible]`.
```

---

## 6. Automatic `FrameX16` / `FrameX30` Synthesis ([`FrameAuto.lean`](FrameAuto.lean))

Instead of writing repetitive `FrameX16` and `FrameX30` boilerplate for each `AbiSpec`, use `abi_frame_regs` or `#derive_abi_frames` (re-exported by `ProofLib`):

| Syntax | Generated Theorem(s) & Behavior |
|---|---|
| `by abi_frame_regs` | Closes a `spec.FrameX16` or `spec.FrameX30` goal automatically by unfolding the spec head and discharging `{ rb with x16/x30 := v }` invariance. |
| `[private] #derive_abi_frames <specIdent>+` | Derives and registers `@[simp]` `<specName>_frameX16` and `<specName>_frameX30` for one or more `AbiSpec` declarations in one command. |
| `[private] #derive_abi_frames <specIdent> as <baseName>` | Same derivation using an explicit theorem name prefix `<baseName>_frameX16` and `<baseName>_frameX30`. |

---

## 7. ProofLib V2 ABI-Abstract Contracts ([`V2.lean`](V2.lean), [`V2/Contract.lean`](V2/Contract.lean), [`V2/FnSpecAt.lean`](V2/FnSpecAt.lean))

Import `ProofLib.ABI.V2` (`namespace AtomSep.ABI.V2`) for ABI-abstract, IPM-native function contracts used with [`ProofLib/IPM/`](../IPM/README.md) and [`ProofLib/VDec/V2/`](../VDec/V2/README.md) (see [`ProofLib/VDec/V2/COOKBOOK.md`](../VDec/V2/COOKBOOK.md) for worked end-to-end recipes).

### `CallSpec` Constructors ([`V2/Contract.lean`](V2/Contract.lean))

`CallSpec` binds logical arguments and return values to architectural locations without exposing `x16`, `x30`, or `x18` directly (giving `toAbiSpec_frameX16`, `toAbiSpec_frameX30`, and `toAbiSpec_frameX18` universally with zero per-spec boilerplate):

| Declaration | Role |
|---|---|
| `AbiVal`, `RegLoc` (`RegLoc.gprs`, `RegLoc.simds`, `RegLoc.v`), `a64`, `a128` | Typed 64-bit GPR and 128-bit FP/SIMD values, register locations, and list accessors |
| `CallSig` (`CallSig.c`, `CallSig.sret`, `CallSig.mixed`), `CallSpec` (`toAbiSpec`, `frame`, `ofAbiSpec`) | Calling-convention signature and structured contract with `stackNeed` and `AbiFlavor` |
| `fn0`–`fn8`, `fn0_void`–`fn8_void`, `fn0_pair`–`fn4_pair` | 0–8 GPR-argument functions returning `x0`, void, or `(x0, x1)` pair |
| `sret0`–`sret4` | 0–4 GPR-argument functions returning via AAPCS64 `x8` indirect result (`sret`) |
| `fn_v1`, `fn_v2`, `fn_x1_v1`, `fn_x2_v1`, `fn_x1_v1_pair`, `fn_v1_ret_v1`, `fn_v2_ret_v1`, `fn_x1_v1_ret_v1`, `fn_v1_void`, `fn_x1_v1_void` | FP/SIMD (`v0..v7` via `CallSig.mixed` + `RegLoc.v` / `a128`) constructors in canonical AAPCS64 order: args `[x8?] ++ x0..x(ac-1) ++ v0..v(vac-1)`, rets `x0..x(rc-1) ++ v0..v(vrc-1)` |

```lean
open AtomSep.ABI.V2

-- GPR contract (`x0, x1 → x0`), auto-satisfying FrameX16/FrameX30/FrameX18:
@[expose] def checksumSpec (dq : Dfrac) (bs : List (BitVec 8)) : CallSpec :=
  .fn2 (stackNeed := 32)
    (pre := fun ptr len => ⌜len.toNat = bs.length⌝ ∗ ptsTo ptr dq bs)
    (post := fun ptr _ ret => ⌜ret = computeChecksum bs⌝ ∗ ptsTo ptr dq bs)

-- Mixed GPR + FP/SIMD contract (`x0, v0 → x0`):
@[expose] def formatF64Spec : CallSpec :=
  .fn_x1_v1 (stackNeed := 32)
    (pre := fun dst v0 => ptsToUninit dst 32)
    (post := fun dst v0 len => ∃ₛ bs, ⌜len.toNat = bs.length⌝ ∗ ptsTo dst .full bs)
```

### Persistent Contracts, 1-Line V1 Interop, & Veneer/GOT Bundles ([`V2/FnSpecAt.lean`](V2/FnSpecAt.lean))

| Declaration | Role |
|---|---|
| `FnSpecAt onExit entry spec` | Persistent `SepProp` asserting `entry` satisfies `spec : CallSpec` (`fnSpecAt_iff_abiCallOk`, `abiCallOk_of_fnSpecAt`, `fnSpecAt_of_abiCallOk`, `*_conseq`) |
| `CallSpec.ofAbiSpec`, `fnSpecAt_of_abiCallOk_ofAbiSpec`, `fnSpecAt_of_abiCallOk_c`, `fnSpecAt_of_abiCallOk_sret` | **1-line V1 `AbiCallOk` → V2 `FnSpecAt` bridges** eliminating manual parallel `CallSpec` duplication when calling V1-verified libraries (`rfl`-discharged whenever `abi` inspects only `sig.argLocs`/`sig.retLocs`) |
| `fnSpecAt_mono`, `fnSpecAt_frame` | Direct consequence (strengthen `pre`, weaken `post`, relax `stackNeed`) and resource framing on `FnSpecAt` without round-tripping through `AbiCallOk` |
| `SymFnSpec onExit pl sym spec` | Symbol-addressed persistent contract (`SymFnSpec.fnSpecAt`, `SymFnSpec.of_atom`) |
| `AtomVeneersLoaded atom pl` | Compact persistent bundle of all call/jump linker veneers referenced by `atom` (`atomVeneersLoaded_of_relocs`, `_of_noRelocs`, `_of_noCallRelocs`, `_of_noVeneers`, `AtomVeneersLoaded.get`, `atomVeneersLoaded_callTargetAddend`) |
| `GotSlotsLoaded targets pl` | Compact persistent bundle of frozen GOT slots for `targets : List TargetRef` (`GotSlotsLoaded.get`) |

```lean
-- Lift any V1 `AbiCallOk` (e.g. from `VerifiedLibraries/*`) into V2 `FnSpecAt` in one line:
have hCopyV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "my_copy")
    (CallSpec.ofAbiSpec (.c 3 1 (myCopySpec dq bs).stackNeed .sysv) (myCopySpec dq bs)) :=
  fnSpecAt_of_abiCallOk_c 3 1 hCopyV1

-- Strengthen/weaken or frame directly on `FnSpecAt`:
have hFramed : FnSpecAt onExit entry spec ⊢ FnSpecAt onExit entry (spec.frame R) :=
  fnSpecAt_frame spec R
```
