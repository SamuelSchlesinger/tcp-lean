/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure SSO & Long-Mode Layout Model for LLVM `libc++` `basic_string<char>`

Pure functional and byte-layout model of LLVM `22.1.8` `libc++` 24-byte
`std::__1::basic_string<char>` (`_LIBCPP_ABI_VERSION = 1`, little-endian AArch64):
- Short-string optimization (SSO) layout: 1-byte header `(size << 1) | 0` followed by up to 22
  payload bytes and a NUL terminator (`__min_cap = 23`, `sizeof = 24`).
- Long-mode layout: 3 little-endian 64-bit words `(cap | 1, size, data_ptr)` where `cap` is even,
  `cap ≥ 24`, and usable character capacity is `cap - 1`.
- Capacity alignment (`recommendCap` / `alignAllocSize`) and byte-list algebra for `push_back`,
  `append`, `resize`, `erase`, and `assign`.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. ABI Layout Constants (`_LIBCPP_ABI_VERSION = 1`, Little-Endian AArch64) -/

/-- Maximum character count storable in SSO mode (excluding trailing NUL). -/
@[expose] def SSO_MAX_LEN : Nat := 22

/-- Total byte slots in the SSO inline buffer (`__min_cap = 23`: 22 chars + NUL). -/
@[expose] def SSO_MIN_CAP : Nat := 23

/-- Total size in bytes of `std::__1::basic_string<char>`. -/
@[expose] def STRING_OBJ_SIZE : Nat := 24

/-- Bit 0 mask on byte 0 distinguishing long mode (`1`) from SSO mode (`0`). -/
@[expose] def LONG_MASK_BIT : BitVec 8 := 1#8

/-- Bit 0 mask on word 0 distinguishing long mode (`1`) from SSO mode (`0`). -/
@[expose] def LONG_MASK_U64 : BitVec 64 := 1#64

/-- Byte offset of the SSO header byte (`{ __is_long_ : 1; __size_ : 7 }`). -/
@[expose] def SSO_OFF_HEADER : Nat := 0

/-- Byte offset of the inline SSO character array `__data_[23]`. -/
@[expose] def SSO_OFF_DATA : Nat := 1

/-- Byte offset of the long-mode capacity/tag word (`{ __is_long_ : 1; __cap_ : 63 }`). -/
@[expose] def LONG_OFF_CAP : Nat := 0

/-- Byte offset of the long-mode `__size_` field. -/
@[expose] def LONG_OFF_SIZE : Nat := 8

/-- Byte offset of the long-mode `__data_` heap pointer field. -/
@[expose] def LONG_OFF_DATA : Nat := 16

/-! ## 2. Long/Short Discriminator Tag & Byte-0 Equivalence -/

/-- Whether byte 0 of a `basic_string` object selects long (heap) mode. -/
@[expose] def isLongTag (b0 : BitVec 8) : Bool :=
  (b0 &&& LONG_MASK_BIT) != 0#8

/-- Whether word 0 of a `basic_string` object selects long (heap) mode. -/
@[expose] def isLongWord (w0 : BitVec 64) : Bool :=
  (w0 &&& LONG_MASK_U64) != 0#64

private theorem getLsbD_one_succ {w : Nat} (k : Nat) :
    (1#(w)).getLsbD (k + 1) = false := by
  simp only [BitVec.getLsbD_ofNat]
  by_cases hlt : k + 1 < w
  · simp [hlt, Nat.testBit_succ]
  · simp [hlt]

private theorem getLsbD_not_one_succ {w : Nat} {k : Nat} (hk : k + 1 < w) :
    (~~~1#(w)).getLsbD (k + 1) = true := by
  rw [BitVec.getLsbD_not, decide_eq_true hk, getLsbD_one_succ]
  rfl

theorem isLongTag_eq_getLsbD (b0 : BitVec 8) :
    isLongTag b0 = b0.getLsbD 0 := by
  unfold isLongTag LONG_MASK_BIT
  cases h : b0.getLsbD 0
  · suffices hzero : b0 &&& 1#8 = 0#8 by simp [hzero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero => rw [h]; rfl
    | succ k => rw [getLsbD_one_succ]; simp
  · suffices hne : b0 &&& 1#8 ≠ 0#8 by simp [hne]
    intro heq
    have h0 := congrArg (fun v => v.getLsbD 0) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
    rw [h] at h0
    exact Bool.noConfusion h0

theorem isLongWord_eq_getLsbD (w0 : BitVec 64) :
    isLongWord w0 = w0.getLsbD 0 := by
  unfold isLongWord LONG_MASK_U64
  cases h : w0.getLsbD 0
  · suffices hzero : w0 &&& 1#64 = 0#64 by simp [hzero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero => rw [h]; rfl
    | succ k => rw [getLsbD_one_succ]; simp
  · suffices hne : w0 &&& 1#64 ≠ 0#64 by simp [hne]
    intro heq
    have h0 := congrArg (fun v => v.getLsbD 0) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
    rw [h] at h0
    exact Bool.noConfusion h0

@[simp] theorem leBytes64_byte0 (w0 : BitVec 64) :
    (Arm64.leBytes64 w0)[0]'(by simp) = w0.extractLsb' 0 8 := rfl

/-- Byte 0 of `leBytes64 w0` has the exact same long-mode tag bit as the 64-bit word `w0`. -/
theorem isLongTag_leBytes64_byte0 (w0 : BitVec 64) :
    isLongTag ((Arm64.leBytes64 w0)[0]'(by simp)) = isLongWord w0 := by
  rw [leBytes64_byte0, isLongTag_eq_getLsbD, isLongWord_eq_getLsbD]
  simp

/-- Reading word 0 from an 8+-byte little-endian buffer preserves the byte-0 long-mode tag. -/
theorem isLongWord_word64OfBytesLE {bs : List (BitVec 8)} (h : 8 ≤ bs.length) :
    isLongWord (Arm64.word64OfBytesLE bs 0) = isLongTag (bs[0]'(by omega)) := by
  rw [← isLongTag_leBytes64_byte0]
  congr 1
  have hbytes : Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) = bs.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simp [hbytes]

/-! ## 3. SSO Header Byte Encoding & Round-Trip -/

/-- Encode an SSO length (`0..22`) into the header byte `len << 1` (LSB `0` = short). -/
@[expose] def ssoHeaderByte (len : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (len * 2)

/-- Decode the SSO length from the header byte (`b0 >>> 1`). -/
@[expose] def ssoLenOfHeader (b0 : BitVec 8) : Nat :=
  (b0 >>> 1).toNat

@[simp] theorem ssoHeaderByte_zero : ssoHeaderByte 0 = 0#8 := rfl

theorem ssoHeaderByte_toNat {len : Nat} (h : len ≤ SSO_MAX_LEN) :
    (ssoHeaderByte len).toNat = len * 2 := by
  unfold ssoHeaderByte SSO_MAX_LEN at *
  simp only [BitVec.toNat_ofNat]
  omega

@[simp] theorem isLongTag_ssoHeaderByte (len : Nat) :
    isLongTag (ssoHeaderByte len) = false := by
  rw [isLongTag_eq_getLsbD]
  unfold ssoHeaderByte
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  have hmod : (len * 2) % 2 = 0 := by omega
  simp [hmod]

theorem ssoLenOfHeader_ssoHeaderByte {len : Nat} (h : len ≤ SSO_MAX_LEN) :
    ssoLenOfHeader (ssoHeaderByte len) = len := by
  unfold ssoLenOfHeader
  rw [BitVec.toNat_ushiftRight, ssoHeaderByte_toNat h]
  omega

theorem ssoHeaderByte_ssoLenOfHeader {b0 : BitVec 8} (hshort : isLongTag b0 = false) :
    ssoHeaderByte (ssoLenOfHeader b0) = b0 := by
  rw [isLongTag_eq_getLsbD] at hshort
  unfold ssoHeaderByte ssoLenOfHeader
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
  have hmod2 : b0.toNat % 2 = 0 := by
    have hbit : b0.toNat.testBit 0 = false := by
      simpa [BitVec.getLsbD] using hshort
    rw [Nat.testBit_zero] at hbit
    simp only [decide_eq_false_iff_not] at hbit
    omega
  have hlt : b0.toNat < 256 := b0.isLt
  have hdiv : 2 * (b0.toNat / 2) + b0.toNat % 2 = b0.toNat := Nat.div_add_mod b0.toNat 2
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hmul : (b0.toNat / 2) * 2 = b0.toNat := by omega
  rw [hmul, Nat.mod_eq_of_lt (by omega)]

/-! ## 4. 24-Byte SSO Object Encoding & Extraction -/

/-- Exact 24-byte memory image of an SSO `std::string` holding payload `bs` (`bs.length ≤ 22`),
with zeroed trailing padding after the mandatory NUL terminator. -/
@[expose] def encodeSsoBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  [ssoHeaderByte bs.length] ++ bs ++ [0#8] ++ List.replicate (SSO_MAX_LEN - bs.length) 0#8

theorem encodeSsoBytes_length {bs : List (BitVec 8)} (h : bs.length ≤ SSO_MAX_LEN) :
    (encodeSsoBytes bs).length = STRING_OBJ_SIZE := by
  unfold encodeSsoBytes STRING_OBJ_SIZE SSO_MAX_LEN at *
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem encodeSsoBytes_byte0 (bs : List (BitVec 8)) :
    (encodeSsoBytes bs)[0]'(by simp [encodeSsoBytes]) = ssoHeaderByte bs.length := by
  simp [encodeSsoBytes]

theorem isLongTag_encodeSsoBytes_byte0 (bs : List (BitVec 8)) :
    isLongTag ((encodeSsoBytes bs)[0]'(by simp [encodeSsoBytes])) = false := by
  rw [encodeSsoBytes_byte0]
  exact isLongTag_ssoHeaderByte bs.length

theorem encodeSsoBytes_data_slice {bs : List (BitVec 8)} :
    ((encodeSsoBytes bs).drop 1).take bs.length = bs := by
  unfold encodeSsoBytes
  simp [List.append_assoc]

theorem encodeSsoBytes_data_getElem {bs : List (BitVec 8)} {i : Nat}
    (hi : i < bs.length) (h : bs.length ≤ SSO_MAX_LEN) :
    (encodeSsoBytes bs)[1 + i]'(by
      rw [encodeSsoBytes_length h]; unfold STRING_OBJ_SIZE SSO_MAX_LEN at *; omega) =
      bs[i] := by
  have hslice := encodeSsoBytes_data_slice (bs := bs)
  have hget : (((encodeSsoBytes bs).drop 1).take bs.length)[i]'(by rw [hslice]; exact hi) = bs[i] := by
    simp only [hslice]
  simp only [List.getElem_take, List.getElem_drop] at hget
  exact hget

theorem encodeSsoBytes_nul_byte {bs : List (BitVec 8)} (h : bs.length ≤ SSO_MAX_LEN) :
    (encodeSsoBytes bs)[1 + bs.length]'(by
      rw [encodeSsoBytes_length h]; unfold STRING_OBJ_SIZE SSO_MAX_LEN at *; omega) = 0#8 := by
  unfold encodeSsoBytes
  have hrew :
      ([ssoHeaderByte bs.length] ++ bs ++ [0#8] ++ List.replicate (SSO_MAX_LEN - bs.length) 0#8) =
        ([ssoHeaderByte bs.length] ++ bs) ++ ([0#8] ++ List.replicate (SSO_MAX_LEN - bs.length) 0#8) := by
    simp [List.append_assoc]
  have hlen : ([ssoHeaderByte bs.length] ++ bs).length = 1 + bs.length := by
    simp; omega
  simp only [hrew]
  rw [List.getElem_append_right (by omega)]
  have hsub : 1 + bs.length - (bs.length + 1) = 0 := by omega
  simp [hsub]

theorem encodeSsoBytes_pad_getElem {bs : List (BitVec 8)} {i : Nat}
    (_h : bs.length ≤ SSO_MAX_LEN) (hgt : 1 + bs.length < i)
    (hi : i < (encodeSsoBytes bs).length) :
    (encodeSsoBytes bs)[i]'hi = 0#8 := by
  unfold encodeSsoBytes at hi ⊢
  have hpre : ([ssoHeaderByte bs.length] ++ bs ++ [0#8]).length = 2 + bs.length := by
    simp; omega
  rw [List.getElem_append_right (by omega)]
  exact List.getElem_replicate ..

theorem encodeSsoBytes_empty :
    encodeSsoBytes [] = List.replicate STRING_OBJ_SIZE 0#8 := by
  decide

/-- Updating header byte, payload byte `1 + bs.length`, and NUL byte `2 + bs.length` in place
transforms `encodeSsoBytes bs` into `encodeSsoBytes (bs ++ [c])`. -/
theorem encodeSsoBytes_pushBack_set {bs : List (BitVec 8)} (c : BitVec 8)
    (h : bs.length < SSO_MAX_LEN) :
    (((encodeSsoBytes bs).set 0 (ssoHeaderByte (bs.length + 1))).set (1 + bs.length) c).set
      (2 + bs.length) 0#8 = encodeSsoBytes (bs ++ [c]) := by
  have hle : bs.length ≤ SSO_MAX_LEN := by omega
  have hle' : (bs ++ [c]).length ≤ SSO_MAX_LEN := by simp; omega
  apply List.ext_getElem
  · simp [encodeSsoBytes_length hle, encodeSsoBytes_length hle']
  · intro i hi₁ hi₂
    by_cases h0 : i = 0
    · subst h0
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
      simpa using (encodeSsoBytes_byte0 (bs ++ [c])).symm
    · by_cases h1 : i = 1 + bs.length
      · subst h1
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
        have hget := encodeSsoBytes_data_getElem (bs := bs ++ [c]) (i := bs.length)
          (by simp) hle'
        simpa using hget.symm
      · by_cases h2 : i = 2 + bs.length
        · subst h2
          rw [List.getElem_set_self]
          have hnul := encodeSsoBytes_nul_byte (bs := bs ++ [c]) hle'
          have hidx : 1 + (bs ++ [c]).length = 2 + bs.length := by simp; omega
          simp only [hidx] at hnul
          exact hnul.symm
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_set_ne (by omega)]
          by_cases hlt : i < 1 + bs.length
          · have hi' : i - 1 < bs.length := by omega
            have hidx : 1 + (i - 1) = i := by omega
            have hl := encodeSsoBytes_data_getElem (bs := bs) hi' hle
            have hr := encodeSsoBytes_data_getElem (bs := bs ++ [c]) (i := i - 1)
              (by simp; omega) hle'
            simp only [hidx] at hl hr
            rw [hl, hr, List.getElem_append_left hi']
          · rw [encodeSsoBytes_pad_getElem hle (by omega),
                encodeSsoBytes_pad_getElem hle' (by simp; omega)]

/-! ## 5. Long-Mode Capacity Word Encoding & Round-Trip -/

/-- Pack an even allocated byte capacity `cap` into long-mode word 0 (`cap ||| 1#64`). -/
@[expose] def longCapWord (cap : Nat) : BitVec 64 :=
  BitVec.ofNat 64 cap ||| LONG_MASK_U64

/-- Recover the allocated byte capacity from long-mode word 0 (`w0 &&& ~~~1#64`). -/
@[expose] def decodeLongCap (w0 : BitVec 64) : Nat :=
  (w0 &&& ~~~LONG_MASK_U64).toNat

/-- Usable character capacity (excluding the mandatory NUL terminator) for a long-mode word 0. -/
@[expose] def usableLongCap (w0 : BitVec 64) : Nat :=
  decodeLongCap w0 - 1

/-- Exact 24-byte memory image of a long-mode `std::string` header `(cap | 1, size, dataPtr)`. -/
@[expose] def encodeLongWords (cap size : Nat) (dataPtr : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes64 (longCapWord cap) ++
    Arm64.leBytes64 (BitVec.ofNat 64 size) ++
    Arm64.leBytes64 dataPtr

@[simp] theorem isLongWord_longCapWord (cap : Nat) :
    isLongWord (longCapWord cap) = true := by
  rw [isLongWord_eq_getLsbD]
  unfold longCapWord LONG_MASK_U64
  simp

theorem decodeLongCap_eq_shift_mul2 (w0 : BitVec 64) :
    (w0 >>> 1).toNat * 2 = decodeLongCap w0 := by
  unfold decodeLongCap LONG_MASK_U64
  have hbit : w0 &&& ~~~1#64 = (w0 >>> 1) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp
    | succ k =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      rw [getLsbD_not_one_succ hi]
      have hge : ¬ k + 1 < 1 := by omega
      have hsub : k + 1 - 1 = k := by omega
      have hadd : 1 + k = k + 1 := by omega
      simp [hi, hge, hsub, hadd]
  rw [hbit, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hlt : w0.toNat < 2 ^ 64 := w0.isLt
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

theorem decodeLongCap_even (w0 : BitVec 64) :
    decodeLongCap w0 % 2 = 0 := by
  rw [← decodeLongCap_eq_shift_mul2]
  omega

theorem longCapWord_ushiftRight_one {cap : Nat} (hlt : cap < 2 ^ 64) :
    longCapWord cap >>> 1 = BitVec.ofNat 64 (cap / 2) := by
  unfold longCapWord LONG_MASK_U64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  have h1 : (1#64).getLsbD (1 + i) = false := by
    rw [Nat.add_comm]
    exact getLsbD_one_succ (w := 64) i
  rw [h1, Bool.or_false]
  simp only [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  by_cases hlt' : 1 + i < 64
  · rw [decide_eq_true hlt', Bool.true_and, Nat.add_comm]
    exact Nat.testBit_succ cap i
  · rw [decide_eq_false hlt', Bool.false_and]
    have hhi : i = 63 := by omega
    subst hhi
    symm
    apply Nat.testBit_lt_two_pow
    omega

theorem decodeLongCap_longCapWord {cap : Nat} (heven : cap % 2 = 0) (hlt : cap < 2 ^ 64) :
    decodeLongCap (longCapWord cap) = cap := by
  rw [← decodeLongCap_eq_shift_mul2, longCapWord_ushiftRight_one hlt, BitVec.toNat_ofNat]
  omega

theorem longCapWord_decodeLongCap {w0 : BitVec 64} (hlong : isLongWord w0 = true) :
    longCapWord (decodeLongCap w0) = w0 := by
  rw [isLongWord_eq_getLsbD] at hlong
  unfold longCapWord decodeLongCap LONG_MASK_U64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp [hlong]
  | succ k =>
    simp only [BitVec.getLsbD_or]
    rw [getLsbD_one_succ, Bool.or_false, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    change (w0 &&& ~~~1#64).getLsbD (k + 1) = w0.getLsbD (k + 1)
    rw [BitVec.getLsbD_and, getLsbD_not_one_succ hi, Bool.and_true]

theorem usableLongCap_longCapWord {cap : Nat} (heven : cap % 2 = 0) (_hge : 24 ≤ cap)
    (hlt : cap < 2 ^ 64) :
    usableLongCap (longCapWord cap) = cap - 1 := by
  unfold usableLongCap
  rw [decodeLongCap_longCapWord heven hlt]

theorem encodeLongWords_length (cap size : Nat) (dataPtr : BitVec 64) :
    (encodeLongWords cap size dataPtr).length = STRING_OBJ_SIZE := by
  unfold encodeLongWords STRING_OBJ_SIZE
  simp

theorem isLongTag_encodeLongWords_byte0 (cap size : Nat) (dataPtr : BitVec 64) :
    isLongTag ((encodeLongWords cap size dataPtr)[0]'(by simp [encodeLongWords])) = true := by
  have h0 :
      (encodeLongWords cap size dataPtr)[0]'(by simp [encodeLongWords]) =
        (Arm64.leBytes64 (longCapWord cap))[0]'(by simp) := by
    simp only [encodeLongWords, List.append_assoc]
    rw [List.getElem_append_left (by simp)]
  rw [h0]
  exact (isLongTag_leBytes64_byte0 (longCapWord cap)).trans (isLongWord_longCapWord cap)

/-! ## 6. Capacity Recommendation & Allocation Alignment -/

/-- Classical `libc++` `__recommend(s)` capacity alignment to 16-byte multiples (including room
for the trailing NUL byte). -/
@[expose] def recommendCap (newSize : Nat) : Nat :=
  Arm64.Process.alignUp16 (newSize + 1)

theorem recommendCap_ge (newSize : Nat) :
    newSize + 1 ≤ recommendCap newSize :=
  AtomSep.Pure.le_alignUp16 (newSize + 1)

theorem recommendCap_mod16 (newSize : Nat) :
    recommendCap newSize % 16 = 0 :=
  AtomSep.Pure.alignUp16_mod (newSize + 1)

theorem recommendCap_even (newSize : Nat) :
    recommendCap newSize % 2 = 0 := by
  have h := recommendCap_mod16 newSize
  omega

theorem recommendCap_ge_24 {newSize : Nat} (h : SSO_MAX_LEN < newSize) :
    24 ≤ recommendCap newSize := by
  have hge := recommendCap_ge newSize
  unfold SSO_MAX_LEN at h
  omega

theorem recommendCap_ge_32 {newSize : Nat} (h : SSO_MAX_LEN < newSize) :
    32 ≤ recommendCap newSize := by
  have hge := recommendCap_ge newSize
  have hmod := recommendCap_mod16 newSize
  unfold SSO_MAX_LEN at h
  omega

/-- Round `n` up to a multiple of `8`. -/
@[expose] def alignUp8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- LLVM `22.1.8` `libc++` `__align_allocation_size(newSize)` for `char` (`__alignment = 8`,
`__endian_factor = 2`, bumping `24 → 26` so long capacity strictly exceeds `__min_cap + 1`). -/
@[expose] def alignAllocSize (newSize : Nat) : Nat :=
  if alignUp8 (newSize + 1) = 24 then 26 else alignUp8 (newSize + 1)

theorem alignAllocSize_ge (newSize : Nat) :
    newSize + 1 ≤ alignAllocSize newSize := by
  unfold alignAllocSize alignUp8
  split <;> omega

theorem alignAllocSize_even (newSize : Nat) :
    alignAllocSize newSize % 2 = 0 := by
  unfold alignAllocSize alignUp8
  split <;> omega

theorem alignAllocSize_gt_24 {newSize : Nat} (h : SSO_MAX_LEN < newSize) :
    24 < alignAllocSize newSize := by
  unfold alignAllocSize alignUp8 SSO_MAX_LEN at *
  split <;> omega

/-! ## 7. Pure Byte-List Algebra for String Mutators -/

/-- Pure model of `std::string::push_back`. -/
@[expose] def strPushBack (bs : List (BitVec 8)) (c : BitVec 8) : List (BitVec 8) :=
  bs ++ [c]

/-- Pure model of `std::string::append`. -/
@[expose] def strAppend (bs suffix : List (BitVec 8)) : List (BitVec 8) :=
  bs ++ suffix

/-- Pure model of `std::string::resize(n, fill)`. -/
@[expose] def strResize (bs : List (BitVec 8)) (n : Nat) (fill : BitVec 8 := 0#8) :
    List (BitVec 8) :=
  bs.take n ++ List.replicate (n - bs.length) fill

/-- Pure model of `std::string::erase(pos, count)`. -/
@[expose] def strErase (bs : List (BitVec 8)) (pos count : Nat) : List (BitVec 8) :=
  bs.take pos ++ bs.drop (pos + count)

/-- Pure model of `std::string::assign(src)`. -/
@[expose] def strAssign (src : List (BitVec 8)) : List (BitVec 8) :=
  src

@[simp] theorem strPushBack_length (bs : List (BitVec 8)) (c : BitVec 8) :
    (strPushBack bs c).length = bs.length + 1 := by
  simp [strPushBack]

theorem strPushBack_getLast (bs : List (BitVec 8)) (c : BitVec 8) :
    (strPushBack bs c)[bs.length]'(by simp) = c := by
  simp [strPushBack]

theorem strPushBack_getElem_lt {bs : List (BitVec 8)} {i : Nat} (c : BitVec 8)
    (hi : i < bs.length) :
    (strPushBack bs c)[i]'(by simp; omega) = bs[i] := by
  simp [strPushBack, List.getElem_append_left hi]

@[simp] theorem strAppend_length (bs suffix : List (BitVec 8)) :
    (strAppend bs suffix).length = bs.length + suffix.length := by
  simp [strAppend]

@[simp] theorem strAppend_nil_right (bs : List (BitVec 8)) :
    strAppend bs [] = bs := by
  simp [strAppend]

@[simp] theorem strAppend_nil_left (bs : List (BitVec 8)) :
    strAppend [] bs = bs := by
  simp [strAppend]

theorem strAppend_assoc (a b c : List (BitVec 8)) :
    strAppend (strAppend a b) c = strAppend a (strAppend b c) := by
  simp [strAppend, List.append_assoc]

theorem strAppend_singleton (bs : List (BitVec 8)) (c : BitVec 8) :
    strAppend bs [c] = strPushBack bs c := rfl

@[simp] theorem strResize_length (bs : List (BitVec 8)) (n : Nat) (fill : BitVec 8) :
    (strResize bs n fill).length = n := by
  unfold strResize
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

theorem strResize_of_le {bs : List (BitVec 8)} {n : Nat} (fill : BitVec 8)
    (h : n ≤ bs.length) :
    strResize bs n fill = bs.take n := by
  unfold strResize
  have hsub : n - bs.length = 0 := by omega
  simp [hsub]

theorem strResize_of_ge {bs : List (BitVec 8)} {n : Nat} (fill : BitVec 8)
    (h : bs.length ≤ n) :
    strResize bs n fill = bs ++ List.replicate (n - bs.length) fill := by
  unfold strResize
  rw [List.take_of_length_le h]

@[simp] theorem strResize_same (bs : List (BitVec 8)) (fill : BitVec 8) :
    strResize bs bs.length fill = bs := by
  rw [strResize_of_le fill (Nat.le_refl _), List.take_length]

@[simp] theorem strResize_zero (bs : List (BitVec 8)) (fill : BitVec 8) :
    strResize bs 0 fill = [] := by
  simp [strResize]

theorem strErase_length {bs : List (BitVec 8)} {pos count : Nat} (hpos : pos ≤ bs.length) :
    (strErase bs pos count).length = bs.length - min count (bs.length - pos) := by
  unfold strErase
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

@[simp] theorem strErase_zero_count (bs : List (BitVec 8)) (pos : Nat) :
    strErase bs pos 0 = bs := by
  simp [strErase]

theorem strErase_suffix {bs : List (BitVec 8)} {pos count : Nat}
    (hge : bs.length ≤ pos + count) :
    strErase bs pos count = bs.take pos := by
  unfold strErase
  rw [List.drop_eq_nil_of_le hge, List.append_nil]

@[simp] theorem strErase_all (bs : List (BitVec 8)) :
    strErase bs 0 bs.length = [] := by
  simp [strErase]

@[simp] theorem strAssign_eq (src : List (BitVec 8)) :
    strAssign src = src := rfl

@[simp] theorem strAssign_length (src : List (BitVec 8)) :
    (strAssign src).length = src.length := rfl

end VerifiedLibraries.Libcxx.Pure
