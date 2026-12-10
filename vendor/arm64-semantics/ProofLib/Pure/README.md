# `ProofLib/Pure`: ISA-Free Byte, Slice, Alignment, ASCII, SIMD, & Protobuf Theory

[`ProofLib/Pure.lean`](../Pure.lean) re-exports `Arm64.Trusted.Pure` together with all eight modules below (automatically included in `public import ProofLib`). `ProofLib/Pure/` depends **only** on `Init` and `Arm64.Trusted.Pure` — zero `Iris`, machine-state, or separation-logic imports (`pure-import-boundary`) — so pure functional model files (`**/Proofs/Pure/**`) can `public import ProofLib.Pure` with minimal `.olean` overhead.

| Module | Namespace | Purpose |
|---|---|---|
| [`Bytes.lean`](Bytes.lean) | `AtomSep.Pure` | `readSlice` / `writeSlice`, `Arm64.leBytes*` ↔ `word*OfBytesLE` round-trips, 128-bit/64-bit pair bridges, ELF prefix invariance |
| [`BitOps.lean`](BitOps.lean) ([`Arith`](BitOps/Arith.lean), [`Endian`](BitOps/Endian.lean), [`Rotate`](BitOps/Rotate.lean), [`Mask`](BitOps/Mask.lean)) | `AtomSep.Pure` | 8/16/32/64-bit width casts & `ofNat` offset arithmetic (`trunc8_zext64`, `trunc16_zext64`, `trunc8_zext32`, `trunc32_zext64`, `trunc32_ofNat64`, `mov_w_orr_wzr_eq`, `bv64_add_ofNat`, `bv64_sub_ofNat`), big-endian byte codecs (`beBytes*` / `word*OfBytesBE`), `bswap{16,32,64}`, `rotateLeft`/`rotateRight` & `EXTR` idioms, SWAR bit-reversal, constant-time `ctMask`/`ctSelect`/`ctSwap` |
| [`Slice.lean`](Slice.lean) | `AtomSep.Pure` | Prefix-loop functional models (`mapPrefix`, `copyPrefix`, `fillPrefix`) and 1-step slice update lemmas |
| [`Align.lean`](Align.lean) | `AtomSep.Pure` | Page & `:lo12:` bitvector algebra, scaled `:lo12:` shift round-trips, and `Nat` alignment helpers |
| [`Ascii.lean`](Ascii.lean) | `AtomSep.Pure` | `asciiToUpper`, unsigned-subtraction range checks, `0xdf` bitmask case-clearing, and 256-entry LUT bridge |
| [`SimdLanes.lean`](SimdLanes.lean) ([`Core`](SimdLanes/Core.lean), [`Ops`](SimdLanes/Ops.lean), [`Permute`](SimdLanes/Permute.lean), [`Arith`](SimdLanes/Arith.lean)) | `AtomSep.Pure` | 128-bit AdvSIMD lane extraction, packing, lane combinators, permutes, `TBL`/`TBX`, and fixed-point `SQDMULH`/`SQRDMULH` arithmetic |
| [`Limbs.lean`](Limbs.lean) ([`Word`](Limbs/Word.lean), [`MultiLimb`](Limbs/MultiLimb.lean)) | `AtomSep.Pure` | `adc64`/`sbb64` carry chains, `umulh64`/`mulWide64`/`mac64`, magic-multiplier unsigned division, Barrett reduction, abstract-base `limbsVal`/`limbs64Val`, multi-limb ops, arbitrary-length LE/BE codecs, radix-`2^r` carry chains |
| [`Protobuf.lean`](Protobuf.lean) ([`Varint`](Protobuf/Varint.lean), [`Fields`](Protobuf/Fields.lean)) | `AtomSep.Pure.Protobuf` | `WireType`, canonical `encodeVarint` / permissive `decodeVarint`, field keys, length-delimited payloads, and `skipField` |

> **Namespace reminder:** Little-endian packers `leBytes16`, `leBytes32`, `leBytes64`, `leBytes128` and decoders `word16OfBytesLE`, `word32OfBytesLE`, `word64OfBytesLE`, `word128OfBytesLE` live in **`Arm64`** (`open Arm64`). All combinators and lemmas in this directory live in **`AtomSep.Pure`** (or **`AtomSep.Pure.Protobuf`** for `Protobuf.lean`).

---

## 1. Byte-Buffer Slicing & Little-Endian Round-Trips ([`Bytes.lean`](Bytes.lean))

- **Length `@[simp]` lemmas**: `bytesLE_length`, `bytesOfWordLE_length`, `leBytes16_length` (`= 2`), `leBytes32_length` (`= 4`; non-`@[simp]` alias `leBytes32_len`), `leBytes64_length` (`= 8`; non-`@[simp]` alias `leBytes64_len`), `leBytes128_length` (`= 16`).
- **Trusted encoding unification**: `leBytes16_eq_bytesLE`, `leBytes32_eq_bytesLE`, `leBytes64_eq_bytesLE`, `bytesOfWordLE_eq_leBytes32`, `wordOfBytesLE_eq_word32OfBytesLE`.
- **Encode/decode round-trips (`@[simp]` forward + reverse)**:
  - `word16OfBytesLE_leBytes16`, `word32OfBytesLE_leBytes32`, `wordOfBytesLE_bytesOfWordLE`, `word64OfBytesLE_leBytes64`, `word128OfBytesLE_leBytes128`
  - `leBytes16_word16OfBytesLE`, `leBytes32_word32OfBytesLE`, `bytesOfWordLE_wordOfBytesLE`, `leBytes64_word64OfBytesLE`, `leBytes128_word128OfBytesLE` (each yielding `(xs.drop off).take N`)
- **Subslice combinators & laws** (used directly by `ptsTo_focus` / `ptsTo_unfocus` and `@[abi_struct_pack]`):
  - `readSlice (bs : List (BitVec 8)) (off len : Nat) := (bs.drop off).take len`
  - `writeSlice (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) := bs.take off ++ patch ++ bs.drop (off + patch.length)`
  - Core laws: `readSlice_length`, `writeSlice_length`, `readSlice_writeSlice_same`, `readSlice_writeSlice_disjoint`, `writeSlice_writeSlice_same`, `writeSlice_singleton_eq_set`, `split_slice_three`
  - `++`-spine decomposition: `readSlice_append_left`, `readSlice_append_right`, `readSlice_append_span`, `readSlice_zero_exact`, `readSlice_zero_append_two`, `writeSlice_append_left`, `writeSlice_append_right`, `writeSlice_zero_append_two`
- **128-bit / paired 64-bit bridge (`LDP`/`STP` ↔ `LDR Q`/`STR Q`)**: `leBytes128_eq_append_leBytes64`, `leBytes128_append64` (and `leBytes128_append`), `word128OfBytesLE_leBytes64_pair` (`_exact`, `_assoc`), `word64OfBytesLE_leBytes128_{lo,hi}` (`_append_lo`, `_append_hi`).
- **ELF header prefix invariance**: `listGetByte_take`, `listReadU16LE_take`, `listReadU32LE_take`, `listReadU64LE_take`.

---

## 2. Prefix-Loop Slice Combinators ([`Slice.lean`](Slice.lean))

Functional loop-invariant models for byte-by-byte memory loops (each supports both `List.set` and `writeSlice` single-byte updates):

| Combinator | Definition | Key Lemmas |
|---|---|---|
| `mapPrefix f i bs` | `(bs.take i).map f ++ bs.drop i` | `mapPrefix_zero`, `mapPrefix_length`, `mapPrefix_of_ge`, `mapPrefix_getElem_of_lt`, `mapPrefix_getElem_of_ge`, `mapPrefix_set_step`, `mapPrefix_writeSlice_step` |
| `copyPrefix src dst i` | `src.take i ++ dst.drop i` | `copyPrefix_zero`, `copyPrefix_length`, `copyPrefix_set_step`, `copyPrefix_writeSlice_step`, `copyPrefix_full` |
| `fillPrefix b i dst` | `List.replicate (min i dst.length) b ++ dst.drop i` | `fillPrefix_zero`, `fillPrefix_length`, `fillPrefix_set_step`, `fillPrefix_writeSlice_step`, `fillPrefix_of_ge`, `fillPrefix_full` |

---

## 3. Page, `:lo12:`, & Alignment Algebra ([`Align.lean`](Align.lean))

- **Page / `:lo12:` decomposition (`Arm64.Obj.pageOf`, `Arm64.Obj.lo12Of`)**: `pageOf_and_lo12Of`, `pageOf_or_lo12Of`, `pageOf_add_lo12Of`, `lo12Of_add_pageOf`, `lo12Of_toNat_lt` (`< 4096`), `lo12Of_toNat_lt_pageSize`, `lo12Of_pageOf`, `pageOf_lo12Of`, `pageOf_idem`, `lo12Of_idem`.
- **Scaled `:lo12:` shift & 32→64 zero-extend round-trips** (for `ADRP` + scaled `LDR`/`STR` relocations):
  - `zeroExtend64_and_0xfff32_setWidth32`, `and_0xfff_ushiftRight_and_0xfff`, `ushiftRight_shiftLeft_eq_and_allOnes`
  - `lo12_scale{0,1,2,3,4}_roundtrip` and `lo12_scale{0,1,2,3,4}_zeroExtend32_roundtrip` (requiring `x &&& (2^k - 1) = 0#64` for scale `k ∈ {1..4}`).
- **`Nat` alignment bounds (`Arm64.Process.*`)**: `pageAlignDown_le`, `pageAlignDown_mod`, `le_pageAlignUp`, `pageAlignUp_mod`, `le_alignUp16`, `alignUp16_mod`.

---

## 4. ASCII Range, Case-Mapping, & LUT Bridges ([`Ascii.lean`](Ascii.lean))

- **Case conversion**: `asciiToUpper (b : BitVec 8)` (`'a'..'z' → 'A'..'Z'`), `asciiToUpper_of_lower`, `asciiToUpper_of_not_lower`, `asciiToUpper_idem`.
- **Unsigned-subtraction range idioms** (compiled `SUB` + `CMP` checks): `sub_0x61_ule_0x19_iff_8`, `sub_0x61_ult_0x1a_iff_8`, `sub_0x61_ule_0x19_iff_32`, `sub_0x61_ult_0x1a_iff_32`.
- **32-bit truncate & `0xdf` bit-clear**: `truncate8_zeroExtend32_sub_0x20`, `and_0xdf_eq_sub_0x20_of_lower`, `truncate8_zeroExtend32_and_0xdf_of_lower`.
- **256-entry lookup table equivalence**: `lut256_lookup_eq` (`lut.length = 256` and pointwise match implies `lut[b.toNat] = f b`).

---

## 5. 128-Bit AdvSIMD Lane Algebra ([`SimdLanes.lean`](SimdLanes.lean))

All operations are `@[expose]` over `BitVec 128` with `@[simp]` lane-indexing laws (`lane{8,16,32,64}_*`):

- **Extraction & extensionality ([`SimdLanes/Core.lean`](SimdLanes/Core.lean))**: `lane{8,16,32,64}`, signed `sLane{8,16,32,64}` (`sLane*_bounds`), `getLsbD_lane*`, `lane*_eq_extractLsb'`, `lane*_of_ge`, cross-width `lane16_eq_append_lane8` / `lane32_eq_append_lane16` / `lane64_eq_append_lane32` / `append_lane64`, and extensionality `eq_of_lane{8,16,32,64}_eq`.
- **Packing & 16-byte LE memory bridge ([`SimdLanes/Core.lean`](SimdLanes/Core.lean))**: `ofFn{8,16,32,64}`, `lanes{8,16,32,64}`, `ofLanes{8,16,32,64}`, `ofFn*_lane*`, `lanes*_length`, `lane*_ofLanes*`, `leBytes128_eq_lanes8`, `word128OfBytesLE_eq_ofFn8`, `ofLanes8_eq_word128OfBytesLE`, `lane{8,16,32,64}_word128OfBytesLE`, `word{16,32,64}OfBytesLE_leBytes128`.
- **Broadcast, map, bitwise, modular arithmetic, & shifts ([`SimdLanes/Ops.lean`](SimdLanes/Ops.lean))**: `simdDup{8,16,32,64}`, `simdMap1_{8,16,32,64}`, `simdMap2_{8,16,32,64}`, `simdAnd`/`simdOrr`/`simdEor`/`simdBic`/`simdNot`, `simdAdd*`/`simdSub*`/`simdMul*`, `simdShl*`/`simdUshr*`/`simdSshr*`.
- **Permutes, byte lookup, & slides ([`SimdLanes/Permute.lean`](SimdLanes/Permute.lean))**: `simdZip{1,2}_{8,16,32,64}`, `simdUzp{1,2}_{8,16,32,64}`, `simdTrn{1,2}_{8,16,32,64}` (plus `ZIP`/`UZP` 16-bit inverses `simdUzp{1,2}_16_zip1_zip2`, `simdZip{1,2}_16_uzp1_uzp2`), `simdTbl1..4`, `simdTbx1..4`, `simdRev64_{8,16,32}`, `simdExt`.
- **Fixed-point `SQDMULH` / `SQRDMULH` ([`SimdLanes/Arith.lean`](SimdLanes/Arith.lean))**: `signedSat{16,32}`, `sqdmulh{16,32}`, `sqrdmulh{16,32}`, `sqdmulh{16,32}Sat`, `sqrdmulh{16,32}Sat`, `simdSqdmulh{16,32}`, `simdSqrdmulh{16,32}`, plus non-saturation integer bridges (`sqdmulh{16,32}_toInt_of_not_min`, `sqrdmulh{16,32}_toInt_of_not_min`, `sqdmulh{16,32}_of_abs_lt`, `sLane{16,32}_simdSqdmulh{16,32}_of_abs_lt`, `sLane{16,32}_simdSqrdmulh{16,32}_of_abs_lt`).
- **Multiply/shift-accumulate, narrowing, select, & rotate idioms ([`SimdLanes/Arith.lean`](SimdLanes/Arith.lean))**: `simdMla{8,16,32}`, `simdMls{8,16,32}`, `simdUsra{8,16,32,64}`, `simdSsra{8,16,32,64}`, `simdXtn{8,16,32}`, `simdXtn2_{8,16,32}`, `simdShrn{8,16,32}`, `simdShrn2_{8,16,32}`, `simdBsl`/`simdBit`/`simdBif` (`*_xor_eq`), `shl_add_ushr_eq_rotateLeft`, `add_self_add_ushr63_eq_rotateLeft1`.

---

## 6. Pure Protobuf Wire Format ([`Protobuf.lean`](Protobuf.lean))

Lives in `namespace AtomSep.Pure.Protobuf` (paired with separation-logic cursor contracts in [`../Codec/README.md`](../Codec/README.md)):

- **Wire types ([`Protobuf/Varint.lean`](Protobuf/Varint.lean))**: `inductive WireType` (`.varint`, `.sixtyFourBit`, `.lengthDelimited`, `.startGroup`, `.endGroup`, `.thirtyTwoBit`), `WireType.toCode`, `WireType.toUInt8`, `WireType.ofLow3?` (`ofLow3?_toCode`, `toCode_lt_6`, `toCode_injective`, `ofLow3?_eq_some_iff`).
- **Varints (1–10 byte LEB128, [`Protobuf/Varint.lean`](Protobuf/Varint.lean))**: `encodeVarint`, `decodeVarint` (`decodeVarintLoop`, `decodeVarintAux`), `IsCanonicalVarint`, with `encodeVarint_length_bounds`, `decodeVarint_encodeVarint{,_append}`, `encodeVarint_prefix_injective`, `decodeVarint_eq_some_consumed`, `decodeVarint_prefix`, `decodeVarint_length_{bounds,lt}`, `isCanonicalVarint_encodeVarint`, `isCanonicalVarint_iff_eq_encodeVarint`, `decodeVarint_overlong_ne_encodeVarint`.
- **Field keys & length-delimited slices ([`Protobuf/Fields.lean`](Protobuf/Fields.lean))**: `minTag` (`1`), `maxTag` (`0x1fffffff`), `ValidTag`, `encodeKey`, `decodeKey`, `encodeLenDelim`, `decodeLenDelim`, with `decodeKey_encodeKey{,_append}`, `encodeKey_prefix_injective`, `decodeKey_length_{bounds,lt}`, `decodeKey_validTag`, `decodeLenDelim_encodeLenDelim{,_append}`, `encodeLenDelim_prefix_injective`, `decodeLenDelim_length_lt`.
- **Bounded-depth field skipping ([`Protobuf/Fields.lean`](Protobuf/Fields.lean))**: `recursionLimit` (`100`), `skipField`, `skipFieldWithTag` (enforces matching `(tag, .endGroup)` on `.startGroup`), `skipField_zero`, `skipField_endGroup`, `skipFieldWithTag_eq_skipField_of_ne_startGroup`, `skipField_length_{lt,le}`, `skipFieldWithTag_length_{lt,le}`, `skipFieldWithTag_startGroup_unfold`, and encoded-field round-trips `skipField_encode{Varint,Fixed64,Fixed32,LenDelim}_append` / `skipFieldWithTag_emptyGroup_append`.

---

## 7. Scalar Bit-Operations, Width Casts, Big-Endian Codecs, & Constant-Time Primitives ([`BitOps.lean`](BitOps.lean))

- **8/16/32/64-bit width casts & `ofNat` offset arithmetic ([`BitOps/Arith.lean`](BitOps/Arith.lean))**: `@[simp]` round-trips `trunc8_zext64`, `trunc16_zext64`, `trunc8_zext32`, plus `trunc32_zext64`, `trunc32_ofNat64`, `mov_w_orr_wzr_eq` (AArch64 `MOV Wd, Wm` / `ORR Wd, WZR, Wm` collapse), `bv64_add_ofNat` (`(a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n)`), `bv64_sub_ofNat` / `bv64_ofNat_sub` (`b ≤ a → BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b)`).
- **Big-endian codecs ([`BitOps/Endian.lean`](BitOps/Endian.lean))**: `beBytes{16,32,64,128}`, `word{16,32,64,128}OfBytesBE`, length `@[simp]` lemmas, `beBytes*_eq_reverse_leBytes*` bridges, forward/reverse round-trips, and `beBytes{64,128}_append`.
- **Byte-swaps (`bswap{16,32,64}`, [`BitOps/Endian.lean`](BitOps/Endian.lean))**: involutions, `leBytes*_bswap*` / `beBytes*_bswap*` endianness bridges, `bswap64_eq_reverse_bytes`, and bitwise homomorphisms (`xor`/`and`/`or`/`not`).
- **Rotations & bit-reversal ([`BitOps/Rotate.lean`](BitOps/Rotate.lean))**: `BitVec.rotateLeft`/`rotateRight` group laws, shift-OR/shift-ADD/`EXTR` idioms (`ushr_or_shl_eq_rotateRight*`, `shl_or_ushr_eq_rotateLeft*`, `extr_self_eq_rotateRight`), `BitVec.reverse` algebra, and `swarBitRev{8,32,64}_eq_reverse`.
- **Constant-time masking ([`BitOps/Mask.lean`](BitOps/Mask.lean))**: `ctMask`, `ctSelect`, `ctSelectXor`, `ctSwap`, `ctSelect_eq_ctSelectXor`, `ctMask_eq_neg_bool`, and `ctSwap_involutive`.

---

## 8. Multi-Limb Arithmetic, Magic Division, & Arbitrary-Length Codecs ([`Limbs.lean`](Limbs.lean))

- **Single-word carry/borrow & widening MAC ([`Limbs/Word.lean`](Limbs/Word.lean))**: `adc64`/`sbb64` (`adc64_val`, `sbb64_val`, `adc64_not_eq_sbb64`), `umulh64`, `mulWide64`, `mac64`, `macCarry64`.
- **Division & reduction ([`Limbs/Word.lean`](Limbs/Word.lean))**: Granlund–Montgomery magic-multiplier unsigned division (`magicDiv_eq`, `magicDiv_umulh64`, `magicDiv_addShift_umulh64`) and Barrett reduction (`barrettRed_spec`, `barrettRed_exact`).
- **Abstract-base `N`-limb arithmetic & codecs ([`Limbs/MultiLimb.lean`](Limbs/MultiLimb.lean))**: `limbsVal B`, `limbs64Val`, `addLimbs64`, `subLimbs64`, `mulScalarLimbs64`, `mulAddLimbs64`, arbitrary-length `natOfBytes{LE,BE}`/`bytes{LE,BE}OfNat`, and radix-`2^r` `carryChainRadix`.
