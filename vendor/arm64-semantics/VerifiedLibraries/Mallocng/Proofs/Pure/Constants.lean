/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure `mallocng` Constants, Offsets, & Lookup Tables (`VerifiedLibraries.Mallocng.Proofs.Pure.Constants`)

Pure layout constants, bitfield encodings, and read-only lookup tables (`size_classes`,
`debruijn32`, `small_cnt_tab`, `med_cnt_tab`) for musl 1.2.5's `mallocng` allocator.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-- Fundamental `mallocng` allocation quantum (`UNIT = 16` bytes) and in-band header size (`IB = 4` bytes). -/
def UNIT : Nat := 16
def IB : Nat := 4

/-- Threshold (`MMAP_THRESHOLD = 131052 = 0x1ffec`) above which `malloc(n)` uses individual `mmap` (`sc = 63`). -/
def MMAP_THRESHOLD : Nat := 131052

/-- Exact 64-bit threshold loaded by `mov x1, #-0x1002; movk x1, #0x7fff, lsl #48`
    (`0x7fffffffffffeffe = 9223372036854771710 = PTRDIFF_MAX - 4097`). -/
def mallocMaxReq : BitVec 64 := 0x7fffffffffffeffe#64

/-- Number of slotted size classes (`48`, indices `0..47`); `sc = 63` denotes an individual `mmap` group. -/
def NUM_SIZE_CLASSES : Nat := 48
def MMAP_SC : Nat := 63

/-- Byte size and slot count of a 4096-byte `struct meta_area` page (`24`-byte header + `101 × 40`-byte `meta` slots + `32`-byte tail). -/
def META_AREA_PAGE_BYTES : Nat := 4096
def META_AREA_HDR_BYTES : Nat := 24
def META_STRIDE_BYTES : Nat := 40
def META_AREA_NSLOTS : Nat := 101
def META_AREA_TAIL_BYTES : Nat := 32

/-- Byte size of `struct malloc_context` (`__malloc_context`, `928 = 0x3a0` bytes). -/
def MALLOC_CONTEXT_BYTES : Nat := 928

/-- Field offsets within `struct malloc_context` (`928` bytes). -/
def CTX_OFF_SECRET : Nat := 0x00
def CTX_OFF_INIT_DONE : Nat := 0x08
def CTX_OFF_MMAP_COUNTER : Nat := 0x0c
def CTX_OFF_FREE_META_HEAD : Nat := 0x10
def CTX_OFF_AVAIL_META : Nat := 0x18
def CTX_OFF_AVAIL_META_COUNT : Nat := 0x20
def CTX_OFF_AVAIL_META_AREAS : Nat := 0x28
def CTX_OFF_META_ALLOC_SHIFT : Nat := 0x30
def CTX_OFF_META_AREA_HEAD : Nat := 0x38
def CTX_OFF_META_AREA_TAIL : Nat := 0x40
def CTX_OFF_AVAIL_META_AREA_BRK : Nat := 0x48
def CTX_OFF_ACTIVE : Nat := 0x50
def CTX_OFF_USAGE_BY_CLASS : Nat := 0x1d0
def CTX_OFF_UNMAP_SEQ : Nat := 0x350
def CTX_OFF_BOUNCES : Nat := 0x370
def CTX_OFF_SEQ : Nat := 0x390
def CTX_OFF_BRK : Nat := 0x398

/-- Field offsets within `struct meta` (`40` bytes). -/
def META_OFF_PREV : Nat := 0x00
def META_OFF_NEXT : Nat := 0x08
def META_OFF_MEM : Nat := 0x10
def META_OFF_AVAIL_MASK : Nat := 0x18
def META_OFF_FREED_MASK : Nat := 0x1c
def META_OFF_FLAGS : Nat := 0x20

/-- The 48 `uint16_t` unit counts in `__malloc_size_classes` (stride in bytes is `u * 16`). -/
def sizeClassUnitsList : List Nat :=
  [ 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 12, 15, 18, 20, 25, 31,
    36, 42, 50, 63, 72, 84, 102, 127,
    146, 170, 204, 255, 292, 340, 409, 511,
    584, 682, 818, 1023, 1169, 1364, 1637, 2047,
    2340, 2730, 3276, 4095, 4680, 5460, 6552, 8191 ]

/-- De Bruijn 32-entry bit-index table (`debruijn32`, multiplier `0x076be629`). -/
def debruijn32Bytes : List (BitVec 8) :=
  [ 0x00#8, 0x01#8, 0x17#8, 0x02#8, 0x1d#8, 0x18#8, 0x13#8, 0x03#8,
    0x1e#8, 0x1b#8, 0x19#8, 0x0b#8, 0x14#8, 0x08#8, 0x04#8, 0x0d#8,
    0x1f#8, 0x16#8, 0x1c#8, 0x12#8, 0x1a#8, 0x0a#8, 0x07#8, 0x0c#8,
    0x15#8, 0x11#8, 0x09#8, 0x06#8, 0x10#8, 0x05#8, 0x0f#8, 0x0e#8 ]

/-- `med_cnt_tab[4]` (`[28, 24, 20, 32]`). -/
def medCntTabBytes : List (BitVec 8) :=
  [ 0x1c#8, 0x18#8, 0x14#8, 0x20#8 ]

/-- `small_cnt_tab[9][3]` (`27` bytes). -/
def smallCntTabBytes : List (BitVec 8) :=
  [ 0x1e#8, 0x1e#8, 0x1e#8,
    0x1f#8, 0x0f#8, 0x0f#8,
    0x14#8, 0x0a#8, 0x0a#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x19#8, 0x0c#8, 0x06#8,
    0x15#8, 0x0a#8, 0x05#8,
    0x12#8, 0x08#8, 0x04#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x1c#8, 0x0e#8, 0x06#8 ]

/-- Unit count for size class `sc < 48` (`0` out of range). -/
def sizeClassUnits (sc : Nat) : Nat :=
  sizeClassUnitsList.getD sc 0

/-- Slot stride in bytes (`u * 16`) for size class `sc < 48`. -/
def sizeClassStride (sc : Nat) : Nat :=
  sizeClassUnits sc * UNIT

/-- Exact 96-byte little-endian `.rodata` image of `__malloc_size_classes[48]`. -/
def sizeClassBytes : List (BitVec 8) :=
  sizeClassUnitsList.flatMap fun u => Arm64.leBytes16 (BitVec.ofNat 16 u)

/-- Pack `lastIdx < 32`, `freeable : Bool`, `sc < 64`, and `mapPages < 2^52` into the 64-bit word
    at `meta + 0x20`. -/
def packMetaFlags (lastIdx : Nat) (freeable : Bool) (sc : Nat) (mapPages : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (lastIdx % 32) |||
  (if freeable then 0x20#64 else 0#64) |||
  (BitVec.ofNat 64 (sc % 64) <<< 6) |||
  (BitVec.ofNat 64 mapPages <<< 12)

/-- Unpack fields from the 64-bit `meta + 0x20` flags word. -/
def metaFlagsLastIdx (w : BitVec 64) : Nat := (w &&& 0x1f#64).toNat
def metaFlagsFreeable (w : BitVec 64) : Bool := (w &&& 0x20#64) != 0#64
def metaFlagsSc (w : BitVec 64) : Nat := ((w >>> 6) &&& 0x3f#64).toNat
def metaFlagsMapPages (w : BitVec 64) : Nat := (w >>> 12).toNat

@[simp] theorem sizeClassUnitsList_length : sizeClassUnitsList.length = 48 := rfl
@[simp] theorem sizeClassBytes_length : sizeClassBytes.length = 96 := rfl
@[simp] theorem debruijn32Bytes_length : debruijn32Bytes.length = 32 := rfl
@[simp] theorem medCntTabBytes_length : medCntTabBytes.length = 4 := rfl
@[simp] theorem smallCntTabBytes_length : smallCntTabBytes.length = 27 := rfl

private theorem sizeClassUnits_bounds_fin (i : Fin 48) :
    1 ≤ sizeClassUnits i.val ∧ sizeClassUnits i.val ≤ 8191 := by
  revert i; decide

theorem sizeClassUnits_pos {sc : Nat} (hsc : sc < 48) : 1 ≤ sizeClassUnits sc :=
  (sizeClassUnits_bounds_fin ⟨sc, hsc⟩).1

theorem sizeClassUnits_le {sc : Nat} (hsc : sc < 48) : sizeClassUnits sc ≤ 8191 :=
  (sizeClassUnits_bounds_fin ⟨sc, hsc⟩).2

theorem sizeClassStride_bounds {sc : Nat} (hsc : sc < 48) :
    16 ≤ sizeClassStride sc ∧ sizeClassStride sc ≤ 131056 := by
  have h1 := sizeClassUnits_pos hsc
  have h2 := sizeClassUnits_le hsc
  unfold sizeClassStride UNIT
  omega

private theorem word16_sizeClassBytes_fin (i : Fin 48) :
    Arm64.word16OfBytesLE sizeClassBytes (2 * i.val) =
      BitVec.ofNat 16 (sizeClassUnits i.val) := by
  revert i; decide

theorem word16_sizeClassBytes {sc : Nat} (hsc : sc < 48) :
    Arm64.word16OfBytesLE sizeClassBytes (2 * sc) = BitVec.ofNat 16 (sizeClassUnits sc) :=
  word16_sizeClassBytes_fin ⟨sc, hsc⟩

private theorem debruijn32_ctz_fin (i : Fin 32) :
    let bit : BitVec 32 := 1#32 <<< i.val
    let idx := ((bit * 0x076be629#32) >>> 27).toNat
    debruijn32Bytes.getD idx 0xff#8 = BitVec.ofNat 8 i.val := by
  revert i; decide

theorem debruijn32_ctz {k : Nat} (hk : k < 32) :
    debruijn32Bytes.getD (((((1#32 : BitVec 32) <<< k) * 0x076be629#32) >>> 27).toNat) 0xff#8 =
      BitVec.ofNat 8 k :=
  debruijn32_ctz_fin ⟨k, hk⟩

end VerifiedLibraries.Mallocng.Pure
end
