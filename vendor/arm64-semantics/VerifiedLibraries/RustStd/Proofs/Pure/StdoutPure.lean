/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import Arm64.Trusted.Pure.Ascii
public import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal

/-!
# Pure `LineWriter<StdoutRaw>`, `memrchr('\n')` Split/Flush, & UTF-8 Char Encoding (`Pure.StdoutPure`)

Pure mathematical model and invariants for `VerifiedLibraries/RustStd` `Stdout` & `stdio::_print`:
1. `LineWriter` buffer capacity (`STDOUT_BUF_CAP = 1024`), newline constant (`NEWLINE_BYTE = 0x0a#8`),
   and newline-free buffer invariant `LineWriterBufInv` (with `LineWriterBufInv_init` witness).
2. `lineWriterStep`: pure state transition `(outBytes, bufBytes) -> (outBytes', bufBytes')` driven by
   `findLastByte bs NEWLINE_BYTE` (`memrchr('\n')`), plus preservation of `LineWriterBufInv` and
   exact split identities for `take (idx + 1)` / `drop (idx + 1)`.
3. Specialization to `Arm64.formatDecimalNat` (no `0x0a#8` in decimal ASCII digits) followed by
   `[0x0a#8]` (`"\n"`), proving the exact flush equation
   `(outBytes, []) -> (outBytes, formatDecimalNat n) -> (outBytes ++ (formatDecimalNat n ++ [0x0a#8]), [])`.
4. Exact 1–4 byte UTF-8 scalar encoding `encodeUtf8Char` matching
   `<Adapter<StdoutLock> as core::fmt::Write>::write_char`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

open Arm64

/-! ## 1. `LineWriter` Constants & Buffer Invariant -/

/-- Default heap capacity (`1024` bytes) allocated by `OnceLock<Stdout>::initialize`. -/
def STDOUT_BUF_CAP : Nat := 1024

/-- ASCII newline byte `'\n'` (`0x0a#8`) scanned by `LineWriter::write_all` via `memrchr`. -/
def NEWLINE_BYTE : BitVec 8 := 0x0a#8

/-- Pure invariant on the buffered bytes inside `LineWriter<StdoutRaw>`:
    the buffered byte count is bounded by `cap` and no buffered byte equals `'\n'` (`0x0a#8`). -/
def LineWriterBufInv (cap : Nat) (bufBytes : List (BitVec 8)) : Prop :=
  bufBytes.length ≤ cap ∧ ∀ b ∈ bufBytes, b ≠ NEWLINE_BYTE

/-- Non-vacuity / initialization witness for `LineWriterBufInv` (`lean-sig inv-audit`). -/
theorem LineWriterBufInv_init (cap : Nat) : LineWriterBufInv cap [] := by
  refine ⟨Nat.zero_le cap, ?_⟩
  intro b hb
  cases hb

/-- Under `LineWriterBufInv`, the trailing buffered byte at `bufBytes.length - 1` is never `0x0a#8`,
    matching the `ldurb w8, [x8, #-1]; cmp w8, #0xa` check in `<StdoutLock as Write>::write_all`. -/
theorem LineWriterBufInv_last_ne_newline {cap : Nat} {bufBytes : List (BitVec 8)}
    (hinv : LineWriterBufInv cap bufBytes) (hpos : 0 < bufBytes.length) :
    bufBytes[bufBytes.length - 1]'(by omega) ≠ NEWLINE_BYTE :=
  hinv.2 _ (List.getElem_mem (by omega))

/-- `AtomSep.Pure.readSlice` of the final byte of a non-empty `bufBytes` yields `[bufBytes[len - 1]]`. -/
theorem readSlice_last_byte {bufBytes : List (BitVec 8)} (hpos : 0 < bufBytes.length) :
    AtomSep.Pure.readSlice bufBytes (bufBytes.length - 1) 1 =
      [bufBytes[bufBytes.length - 1]'(by omega)] := by
  unfold AtomSep.Pure.readSlice
  have hdrop_len : (bufBytes.drop (bufBytes.length - 1)).length = 1 := by
    rw [List.length_drop]
    omega
  cases hdrop : bufBytes.drop (bufBytes.length - 1) with
  | nil => simp [hdrop] at hdrop_len
  | cons b rest =>
    rw [hdrop] at hdrop_len
    simp only [List.length_cons] at hdrop_len
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hget : (bufBytes.drop (bufBytes.length - 1))[0]'(by rw [hdrop]; simp) =
        bufBytes[bufBytes.length - 1]'(by omega) := by
      rw [List.getElem_drop]
      simp
    have hb : b = bufBytes[bufBytes.length - 1]'(by omega) := by
      simpa [hdrop] using hget
    simp [hb]

/-! ## 2. Pure `LineWriter` Transition (`lineWriterStep`) -/

/-- Pure transition of `LineWriter::write_all` on `(outBytes, bufBytes)` when `bufBytes` has no
    trailing newline and `bufBytes.length + bs.length < cap`:
    - If `findLastByte bs 0x0a#8 = some idx`, flushes `bufBytes ++ bs.take (idx + 1)` to `outBytes`
      and buffers the remaining newline-free suffix `bs.drop (idx + 1)`.
    - If `findLastByte bs 0x0a#8 = none`, leaves `outBytes` unchanged and appends `bs` to `bufBytes`. -/
def lineWriterStep (outBytes bufBytes bs : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  match findLastByte bs NEWLINE_BYTE with
  | some idx => (outBytes ++ (bufBytes ++ bs.take (idx + 1)), bs.drop (idx + 1))
  | none => (outBytes, bufBytes ++ bs)

theorem lineWriterStep_of_some {outBytes bufBytes bs : List (BitVec 8)} {idx : Nat}
    (h : findLastByte bs NEWLINE_BYTE = some idx) :
    lineWriterStep outBytes bufBytes bs =
      (outBytes ++ (bufBytes ++ bs.take (idx + 1)), bs.drop (idx + 1)) := by
  simp [lineWriterStep, h]

theorem lineWriterStep_of_none {outBytes bufBytes bs : List (BitVec 8)}
    (h : findLastByte bs NEWLINE_BYTE = none) :
    lineWriterStep outBytes bufBytes bs = (outBytes, bufBytes ++ bs) := by
  simp [lineWriterStep, h]

/-- Total bytes (`outBytes ++ bufBytes`) are conserved across every `lineWriterStep`:
    `outBytes' ++ bufBytes' = outBytes ++ bufBytes ++ bs`. -/
theorem lineWriterStep_conservation (outBytes bufBytes bs : List (BitVec 8)) :
    let res := lineWriterStep outBytes bufBytes bs
    res.1 ++ res.2 = outBytes ++ bufBytes ++ bs := by
  dsimp only [lineWriterStep]
  cases h : findLastByte bs NEWLINE_BYTE with
  | none =>
    simp [List.append_assoc]
  | some idx =>
    simp only [List.append_assoc]
    rw [List.take_append_drop]

/-- `lineWriterStep` preserves `LineWriterBufInv cap` whenever `bufBytes.length + bs.length ≤ cap`. -/
theorem lineWriterStep_preserves_inv {cap : Nat} {outBytes bufBytes bs : List (BitVec 8)}
    (hinv : LineWriterBufInv cap bufBytes)
    (hfit : bufBytes.length + bs.length ≤ cap) :
    LineWriterBufInv cap (lineWriterStep outBytes bufBytes bs).2 := by
  dsimp only [lineWriterStep]
  cases h : findLastByte bs NEWLINE_BYTE with
  | none =>
    have hnone := findLastByte_none_props h
    refine ⟨?_, ?_⟩
    · rw [List.length_append]
      exact hfit
    · intro b hb
      rcases List.mem_append.mp hb with hb_buf | hb_bs
      · exact hinv.2 b hb_buf
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb_bs
        exact hnone j hj
  | some idx =>
    obtain ⟨hlt, _, hno_after⟩ := findLastByte_some_props h
    refine ⟨?_, ?_⟩
    · rw [List.length_drop]
      omega
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.length_drop] at hj
      rw [List.getElem_drop]
      exact hno_after (idx + 1 + j) (by omega) (by omega)

/-! ## 3. Decimal Digits + Trailing Newline Specialization (`print_u64`) -/

/-- An ASCII decimal digit `'0'..'9'` (`0x30 + d`, `d < 10`) is never `'\n'` (`0x0a`). -/
theorem digitAscii_ne_newline {d : Nat} (hd : d < 10) :
    digitAscii d ≠ NEWLINE_BYTE := by
  unfold digitAscii NEWLINE_BYTE
  intro heq
  have hval := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hval
  have hmod : (0x30 + d) % 256 = 48 + d := Nat.mod_eq_of_lt (by omega)
  omega

/-- `formatDecimalNat n` contains no newline byte `0x0a#8`. -/
theorem formatDecimalNat_no_newline :
    ∀ n : Nat, ∀ b ∈ formatDecimalNat n, b ≠ NEWLINE_BYTE := by
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk10 : k < 10
    · rw [formatDecimalNat_lt_10 hk10]
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact digitAscii_ne_newline hk10
    · rw [formatDecimalNat_ge_10 (by omega)]
      intro b hb
      rcases List.mem_append.mp hb with hb_prefix | hb_last
      · exact ih (k / 10) (Nat.div_lt_self (by omega) (by decide)) b hb_prefix
      · simp only [List.mem_singleton] at hb_last
        subst hb_last
        exact digitAscii_ne_newline (Nat.mod_lt k (by decide))

/-- Helper: if no element of `bs` equals `needle`, `findLastByteUpTo bs needle bound = none`. -/
theorem findLastByteUpTo_eq_none_of_forall_ne {bs : List (BitVec 8)} {needle : BitVec 8}
    (hno : ∀ b ∈ bs, b ≠ needle) :
    ∀ bound : Nat, findLastByteUpTo bs needle bound = none := by
  intro bound
  induction bound with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < bs.length
    · have hne : bs[k]'hk ≠ needle := hno (bs[k]'hk) (List.getElem_mem hk)
      rw [findLastByteUpTo_succ_ne hk hne, ih]
    · simp [findLastByteUpTo, hk, ih]

/-- `findLastByte` on `formatDecimalNat n` for `NEWLINE_BYTE` always returns `none`. -/
@[simp]
theorem findLastByte_formatDecimalNat (n : Nat) :
    findLastByte (formatDecimalNat n) NEWLINE_BYTE = none :=
  findLastByteUpTo_eq_none_of_forall_ne (formatDecimalNat_no_newline n) _

/-- `findLastByte` on the 1-byte newline slice `[0x0a#8]` returns `some 0`. -/
@[simp]
theorem findLastByte_singleton_newline :
    findLastByte [NEWLINE_BYTE] NEWLINE_BYTE = some 0 := rfl

/-- Writing `formatDecimalNat n` to `LineWriter` buffers the digits without flushing. -/
@[simp]
theorem lineWriterStep_formatDecimalNat (outBytes bufBytes : List (BitVec 8)) (n : Nat) :
    lineWriterStep outBytes bufBytes (formatDecimalNat n) =
      (outBytes, bufBytes ++ formatDecimalNat n) := by
  simp [lineWriterStep]

/-- Writing `"\n"` (`[0x0a#8]`) to `LineWriter` flushes `bufBytes ++ [0x0a#8]` and empties the buffer. -/
@[simp]
theorem lineWriterStep_singleton_newline (outBytes bufBytes : List (BitVec 8)) :
    lineWriterStep outBytes bufBytes [NEWLINE_BYTE] =
      (outBytes ++ (bufBytes ++ [NEWLINE_BYTE]), []) := by
  rfl

/-- End-to-end two-write identity for `println!("{n}")` / `print_u64(n)` starting from an empty
    `LineWriter` buffer: writes `formatDecimalNat n ++ [0x0a#8]` to `stdoutStream` and leaves the
    `LineWriter` buffer empty (`[]`). -/
theorem lineWriterStep_digits_then_newline (outBytes : List (BitVec 8)) (n : Nat) :
    let s1 := lineWriterStep outBytes [] (formatDecimalNat n)
    lineWriterStep s1.1 s1.2 [NEWLINE_BYTE] =
      (outBytes ++ (formatDecimalNat n ++ [NEWLINE_BYTE]), []) := by
  simp

/-! ## 4. UTF-8 Scalar Encoding for `<Adapter<StdoutLock> as fmt::Write>::write_char` -/

/-- Exact 1–4 byte UTF-8 byte sequence written by `<Adapter<StdoutLock> as fmt::Write>::write_char`
    for a 32-bit scalar register `c` (`w1`). -/
def encodeUtf8Char (c : BitVec 32) : List (BitVec 8) :=
  if c.toNat < 0x80 then
    [c.truncate 8]
  else if c.toNat < 0x800 then
    [ 0xc0#8 ||| (c >>> 6).truncate 8,
      0x80#8 ||| (c.truncate 8 &&& 0x3f#8) ]
  else if (c >>> 16) = 0#32 then
    [ 0xe0#8 ||| (c >>> 12).truncate 8,
      0x80#8 ||| ((c >>> 6).truncate 8 &&& 0x3f#8),
      0x80#8 ||| (c.truncate 8 &&& 0x3f#8) ]
  else
    [ 0xf0#8 ||| (c >>> 18).truncate 8,
      0x80#8 ||| ((c >>> 12).truncate 8 &&& 0x3f#8),
      0x80#8 ||| ((c >>> 6).truncate 8 &&& 0x3f#8),
      0x80#8 ||| (c.truncate 8 &&& 0x3f#8) ]

theorem encodeUtf8Char_length_bounds (c : BitVec 32) :
    1 ≤ (encodeUtf8Char c).length ∧ (encodeUtf8Char c).length ≤ 4 := by
  unfold encodeUtf8Char
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem encodeUtf8Char_ascii {c : BitVec 32} (h : c.toNat < 0x80) :
    encodeUtf8Char c = [c.truncate 8] := by
  simp [encodeUtf8Char, h]

end VerifiedLibraries.RustStd.Pure

end
