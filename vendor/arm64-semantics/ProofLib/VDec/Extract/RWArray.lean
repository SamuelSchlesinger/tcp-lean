/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicSound

/-!
# Typed `Option (BitVec 8)` Multi-Region RW Array Helpers (`VDec.Extract.RWArray`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Reusable typed `u8`/`u16`/`u32`/`u64`/`u128` array accessors and updaters over
  partially initialized `List (Option (BitVec 8))` buffers (`readOptSlice` / `writeOptSlice`)
  paired with symmetric `NoOvl` multi-region dispatch lemmas for `readRWRegions`, `readRWRegions16`,
  `readRWRegions32`, `readRWRegionsN`, `writeRWRegions`, `readStateMem`, `readStateMem16`,
  `readStateMem32`, and `readStateMemN`. Designed for multi-buffer C/Rust proofs with large stack
  `allocas` and 16B/32B/N-byte NEON vector memory accesses (e.g., histograms, radix/sorting scratch
  buffers, and multi-array SIMD loops).
-/

public section

set_option autoImplicit false

namespace VDec.Extract.RWArray

open Arm64 AtomSep VDec.IR VDec.Extract

/-! ## 1. Symmetric Non-Wrapping Region Non-Overlap (`NoOvl`) -/

/-- Two byte regions `[b1, b1 + n1)` and `[b2, b2 + n2)` are non-wrapping in 64-bit VA space and
    pairwise disjoint. -/
@[expose] def NoOvl (b1 : BitVec 64) (n1 : Nat) (b2 : BitVec 64) (n2 : Nat) : Prop :=
  b1.toNat + n1 ≤ 2 ^ 64 ∧
  b2.toNat + n2 ≤ 2 ^ 64 ∧
  (b1.toNat + n1 ≤ b2.toNat ∨ b2.toNat + n2 ≤ b1.toNat)

theorem NoOvl.symm {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h : NoOvl b1 n1 b2 n2) : NoOvl b2 n2 b1 n1 :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem NoOvl.of_va_disjoint {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : b1.toNat + n1 ≤ USER_VA_LIMIT)
    (h2 : b2.toNat + n2 ≤ USER_VA_LIMIT)
    (hdisj : b1.toNat + n1 ≤ b2.toNat ∨ b2.toNat + n2 ≤ b1.toNat) :
    NoOvl b1 n1 b2 n2 :=
  ⟨Nat.le_trans h1 (by unfold USER_VA_LIMIT; omega),
   Nat.le_trans h2 (by unfold USER_VA_LIMIT; omega), hdisj⟩

theorem NoOvl.not_in_region {b1 b2 addr : BitVec 64} {n1 n2 off w : Nat}
    (hno : NoOvl b1 n1 b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hw : 0 < w)
    (hoff : off + w ≤ n2) :
    ¬ ((addr - b1).toNat + w ≤ n1) :=
  not_in_region_of_disjoint haddr hw hoff hno.1 hno.2.1 hno.2.2

theorem add_sub_cancel_toNat {base : BitVec 64} {off : Nat} (hoff : off < 2 ^ 64) :
    ((base + BitVec.ofNat 64 off) - base).toNat = off := by
  have hsub : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]

/-! ## 2. `Option (BitVec 8)` Slice Algebra (`readOptSlice`, `writeOptSlice`, `readOptBytes`) -/

theorem readOptBytes_eq_some_length {obs : List (Option (BitVec 8))} {bs : List (BitVec 8)}
    (h : readOptBytes obs = some bs) : bs.length = obs.length := by
  induction obs generalizing bs with
  | nil => simp [readOptBytes] at h; subst h; rfl
  | cons o rest ih =>
      cases o with
      | none => simp [readOptBytes] at h
      | some b =>
          simp only [readOptBytes, Option.map_eq_some_iff] at h
          rcases h with ⟨bs', h', rfl⟩
          simp [ih h']

theorem readOptBytes_append {xs ys : List (Option (BitVec 8))} {b1 b2 : List (BitVec 8)}
    (h1 : readOptBytes xs = some b1) (h2 : readOptBytes ys = some b2) :
    readOptBytes (xs ++ ys) = some (b1 ++ b2) := by
  induction xs generalizing b1 with
  | nil => simp [readOptBytes] at h1; subst h1; simpa
  | cons o rest ih =>
      cases o with
      | none => simp [readOptBytes] at h1
      | some b =>
          simp only [readOptBytes, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨b1', h1', rfl⟩
          simp only [List.cons_append, readOptBytes, ih h1', Option.map_some]

theorem readOptSlice_writeOptSlice_same {obs patch : List (Option (BitVec 8))} {off : Nat}
    (hbnd : off + patch.length ≤ obs.length) :
    readOptSlice (writeOptSlice obs off patch) off patch.length = patch := by
  unfold readOptSlice writeOptSlice
  have htake : (obs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, htake, Nat.sub_self, List.drop_of_length_le (by omega),
      List.nil_append, List.drop_zero, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]

theorem readOptSlice_writeOptSlice_disjoint_left {obs patch : List (Option (BitVec 8))}
    {off1 off2 len2 : Nat}
    (h1 : off1 ≤ obs.length)
    (hdisj : off2 + len2 ≤ off1) :
    readOptSlice (writeOptSlice obs off1 patch) off2 len2 = readOptSlice obs off2 len2 := by
  unfold readOptSlice writeOptSlice
  have htake : (obs.take off1).length = off1 := by simp; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  have hrem : len2 ≤ ((obs.take off1).drop off2).length := by simp; omega
  rw [List.take_append_of_le_length hrem, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega)]

theorem readOptSlice_writeOptSlice_disjoint_right {obs patch : List (Option (BitVec 8))}
    {off1 off2 len2 : Nat}
    (h1 : off1 + patch.length ≤ obs.length)
    (hdisj : off1 + patch.length ≤ off2) :
    readOptSlice (writeOptSlice obs off1 patch) off2 len2 = readOptSlice obs off2 len2 := by
  unfold readOptSlice writeOptSlice
  have hlen : (obs.take off1 ++ patch).length = off1 + patch.length := by simp; omega
  rw [List.drop_append, hlen, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
  congr 2; omega

theorem readOptSlice_writeOptSlice_disjoint {obs patch : List (Option (BitVec 8))}
    {off1 off2 len2 : Nat}
    (h1 : off1 + patch.length ≤ obs.length)
    (hdisj : off2 + len2 ≤ off1 ∨ off1 + patch.length ≤ off2) :
    readOptSlice (writeOptSlice obs off1 patch) off2 len2 = readOptSlice obs off2 len2 := by
  rcases hdisj with hl | hr
  · exact readOptSlice_writeOptSlice_disjoint_left (by omega) hl
  · exact readOptSlice_writeOptSlice_disjoint_right h1 hr

theorem writeOptSlice_writeOptSlice_same {obs p1 p2 : List (Option (BitVec 8))} {off : Nat}
    (hbnd : off + p1.length ≤ obs.length)
    (hlen : p1.length = p2.length) :
    writeOptSlice (writeOptSlice obs off p1) off p2 = writeOptSlice obs off p2 := by
  unfold writeOptSlice
  have ht1 : (obs.take off).length = off := by simp; omega
  have ht2 : (obs.take off ++ p1).length = off + p1.length := by simp; omega
  have htakeEq : (obs.take off ++ p1 ++ obs.drop (off + p1.length)).take off = obs.take off := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hdropEq : (obs.take off ++ p1 ++ obs.drop (off + p1.length)).drop (off + p2.length) =
      obs.drop (off + p2.length) := by
    rw [← hlen, List.drop_append, ht2, Nat.sub_self, List.drop_of_length_le (by omega),
        List.nil_append, List.drop_zero]
  rw [htakeEq, hdropEq]

theorem readOptSlice_add (obs : List (Option (BitVec 8))) (off n1 n2 : Nat) :
    readOptSlice obs off (n1 + n2) =
      readOptSlice obs off n1 ++ readOptSlice obs (off + n1) n2 := by
  unfold readOptSlice
  rw [List.take_add, List.drop_drop]

theorem writeOptSlice_append {obs p1 p2 : List (Option (BitVec 8))} {off : Nat}
    (hbnd : off + p1.length ≤ obs.length) :
    writeOptSlice obs off (p1 ++ p2) =
      writeOptSlice (writeOptSlice obs off p1) (off + p1.length) p2 := by
  unfold writeOptSlice
  have ht1 : (obs.take off).length = off := by simp; omega
  have ht2 : (obs.take off ++ p1).length = off + p1.length := by simp; omega
  have htakeEq : (obs.take off ++ p1 ++ obs.drop (off + p1.length)).take (off + p1.length) =
      obs.take off ++ p1 := by
    rw [List.take_append_of_le_length (by omega), ← ht2, List.take_length]
  have hdropEq : (obs.take off ++ p1 ++ obs.drop (off + p1.length)).drop
      (off + p1.length + p2.length) = obs.drop (off + (p1 ++ p2).length) := by
    rw [List.drop_append, ht2, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.length_append]
    congr 1; omega
  rw [htakeEq, hdropEq]
  simp only [List.append_assoc]

/-! ## 3. Typed `u8` / `u16` / `u32` / `u64` / `u128` Readers & Writers over `List (Option (BitVec 8))` -/

/-- Read an initialized `u8` at byte offset `off` from `obs`. -/
@[expose] def readOptU8 (obs : List (Option (BitVec 8))) (off : Nat) : Option (BitVec 8) :=
  (readOptBytes (readOptSlice obs off 1)).map (fun bs => bs.headD 0#8)

/-- Read a little-endian initialized `u16` at byte offset `off` from `obs`. -/
@[expose] def readOptU16 (obs : List (Option (BitVec 8))) (off : Nat) : Option (BitVec 16) :=
  (readOptBytes (readOptSlice obs off 2)).map (fun bs => Arm64.word16OfBytesLE bs 0)

/-- Read a little-endian initialized `u32` at byte offset `off` from `obs`. -/
@[expose] def readOptU32 (obs : List (Option (BitVec 8))) (off : Nat) : Option (BitVec 32) :=
  (readOptBytes (readOptSlice obs off 4)).map (fun bs => Arm64.word32OfBytesLE bs 0)

/-- Read a little-endian initialized `u64` at byte offset `off` from `obs`. -/
@[expose] def readOptU64 (obs : List (Option (BitVec 8))) (off : Nat) : Option (BitVec 64) :=
  (readOptBytes (readOptSlice obs off 8)).map (fun bs => Arm64.word64OfBytesLE bs 0)

/-- Read a little-endian initialized `u128` at byte offset `off` from `obs`. -/
@[expose] def readOptU128 (obs : List (Option (BitVec 8))) (off : Nat) : Option (BitVec 128) :=
  (readOptBytes (readOptSlice obs off 16)).map (fun bs => Arm64.word128OfBytesLE bs 0)

/-- Write a `u8` at byte offset `off` into `obs`. -/
@[expose] def writeOptU8 (obs : List (Option (BitVec 8))) (off : Nat) (v : BitVec 8) :
    List (Option (BitVec 8)) :=
  writeOptSlice obs off [some v]

/-- Write a little-endian `u16` at byte offset `off` into `obs`. -/
@[expose] def writeOptU16 (obs : List (Option (BitVec 8))) (off : Nat) (v : BitVec 16) :
    List (Option (BitVec 8)) :=
  writeOptSlice obs off ((Arm64.leBytes16 v).map some)

/-- Write a little-endian `u32` at byte offset `off` into `obs`. -/
@[expose] def writeOptU32 (obs : List (Option (BitVec 8))) (off : Nat) (v : BitVec 32) :
    List (Option (BitVec 8)) :=
  writeOptSlice obs off ((Arm64.leBytes32 v).map some)

/-- Write a little-endian `u64` at byte offset `off` into `obs`. -/
@[expose] def writeOptU64 (obs : List (Option (BitVec 8))) (off : Nat) (v : BitVec 64) :
    List (Option (BitVec 8)) :=
  writeOptSlice obs off ((Arm64.leBytes64 v).map some)

/-- Write a little-endian `u128` at byte offset `off` into `obs`. -/
@[expose] def writeOptU128 (obs : List (Option (BitVec 8))) (off : Nat) (v : BitVec 128) :
    List (Option (BitVec 8)) :=
  writeOptSlice obs off ((Arm64.leBytes128 v).map some)

@[simp] theorem writeOptU8_length {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 8}
    (hbnd : off + 1 ≤ obs.length) :
    (writeOptU8 obs off v).length = obs.length :=
  writeOptSlice_length hbnd

@[simp] theorem writeOptU16_length {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ obs.length) :
    (writeOptU16 obs off v).length = obs.length :=
  writeOptSlice_length (by simpa [Arm64.leBytes16] using hbnd)

@[simp] theorem writeOptU32_length {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ obs.length) :
    (writeOptU32 obs off v).length = obs.length :=
  writeOptSlice_length (by simpa [Arm64.leBytes32] using hbnd)

@[simp] theorem writeOptU64_length {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ obs.length) :
    (writeOptU64 obs off v).length = obs.length :=
  writeOptSlice_length (by simpa [Arm64.leBytes64] using hbnd)

@[simp] theorem writeOptU128_length {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 128}
    (hbnd : off + 16 ≤ obs.length) :
    (writeOptU128 obs off v).length = obs.length :=
  writeOptSlice_length (by simpa [Arm64.leBytes128, Arm64.leBytes64] using hbnd)

theorem readOptU8_writeOptU8_same {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 8}
    (hbnd : off + 1 ≤ obs.length) :
    readOptU8 (writeOptU8 obs off v) off = some v := by
  unfold readOptU8 writeOptU8
  have h : readOptSlice (writeOptSlice obs off [some v]) off 1 = [some v] :=
    readOptSlice_writeOptSlice_same (obs := obs) (off := off) (patch := [some v]) hbnd
  rw [h]; rfl

theorem readOptU16_writeOptU16_same {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ obs.length) :
    readOptU16 (writeOptU16 obs off v) off = some v := by
  unfold readOptU16 writeOptU16
  have hlen : ((Arm64.leBytes16 v).map some).length = 2 := by simp [Arm64.leBytes16]
  have h := readOptSlice_writeOptSlice_same (obs := obs) (off := off)
    (patch := (Arm64.leBytes16 v).map some) (by omega)
  rw [hlen] at h
  rw [h, readOptBytes_map_some, Option.map_some, AtomSep.Pure.word16OfBytesLE_leBytes16]

theorem readOptU32_writeOptU32_same {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ obs.length) :
    readOptU32 (writeOptU32 obs off v) off = some v := by
  unfold readOptU32 writeOptU32
  have hlen : ((Arm64.leBytes32 v).map some).length = 4 := by simp [Arm64.leBytes32]
  have h := readOptSlice_writeOptSlice_same (obs := obs) (off := off)
    (patch := (Arm64.leBytes32 v).map some) (by omega)
  rw [hlen] at h
  rw [h, readOptBytes_map_some, Option.map_some, AtomSep.Pure.word32OfBytesLE_leBytes32]

theorem readOptU64_writeOptU64_same {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ obs.length) :
    readOptU64 (writeOptU64 obs off v) off = some v := by
  unfold readOptU64 writeOptU64
  have hlen : ((Arm64.leBytes64 v).map some).length = 8 := by simp [Arm64.leBytes64]
  have h := readOptSlice_writeOptSlice_same (obs := obs) (off := off)
    (patch := (Arm64.leBytes64 v).map some) (by omega)
  rw [hlen] at h
  rw [h, readOptBytes_map_some, Option.map_some, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem readOptU128_writeOptU128_same {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 128}
    (hbnd : off + 16 ≤ obs.length) :
    readOptU128 (writeOptU128 obs off v) off = some v := by
  unfold readOptU128 writeOptU128
  have hlen : ((Arm64.leBytes128 v).map some).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  have h := readOptSlice_writeOptSlice_same (obs := obs) (off := off)
    (patch := (Arm64.leBytes128 v).map some) (by omega)
  rw [hlen] at h
  rw [h, readOptBytes_map_some, Option.map_some, AtomSep.Pure.word128OfBytesLE_leBytes128]

theorem readOptU8_writeOptU8_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 8} (h1 : off1 + 1 ≤ obs.length) (hne : off1 ≠ off2) :
    readOptU8 (writeOptU8 obs off1 v) off2 = readOptU8 obs off2 := by
  unfold readOptU8 writeOptU8
  have hlen : ([some v] : List (Option (BitVec 8))).length = 1 := rfl
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU16_writeOptU16_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 16} (h1 : off1 + 2 ≤ obs.length) (hdisj : off2 + 2 ≤ off1 ∨ off1 + 2 ≤ off2) :
    readOptU16 (writeOptU16 obs off1 v) off2 = readOptU16 obs off2 := by
  unfold readOptU16 writeOptU16
  have hlen : ((Arm64.leBytes16 v).map some).length = 2 := by simp [Arm64.leBytes16]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU32_writeOptU32_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 32} (h1 : off1 + 4 ≤ obs.length) (hdisj : off2 + 4 ≤ off1 ∨ off1 + 4 ≤ off2) :
    readOptU32 (writeOptU32 obs off1 v) off2 = readOptU32 obs off2 := by
  unfold readOptU32 writeOptU32
  have hlen : ((Arm64.leBytes32 v).map some).length = 4 := by simp [Arm64.leBytes32]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU64_writeOptU64_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 64} (h1 : off1 + 8 ≤ obs.length) (hdisj : off2 + 8 ≤ off1 ∨ off1 + 8 ≤ off2) :
    readOptU64 (writeOptU64 obs off1 v) off2 = readOptU64 obs off2 := by
  unfold readOptU64 writeOptU64
  have hlen : ((Arm64.leBytes64 v).map some).length = 8 := by simp [Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU128_writeOptU128_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 128} (h1 : off1 + 16 ≤ obs.length)
    (hdisj : off2 + 16 ≤ off1 ∨ off1 + 16 ≤ off2) :
    readOptU128 (writeOptU128 obs off1 v) off2 = readOptU128 obs off2 := by
  unfold readOptU128 writeOptU128
  have hlen : ((Arm64.leBytes128 v).map some).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU8_writeOptU128_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 128} (h1 : off1 + 16 ≤ obs.length)
    (hdisj : off2 + 1 ≤ off1 ∨ off1 + 16 ≤ off2) :
    readOptU8 (writeOptU128 obs off1 v) off2 = readOptU8 obs off2 := by
  unfold readOptU8 writeOptU128
  have hlen : ((Arm64.leBytes128 v).map some).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU128_writeOptU8_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 8} (h1 : off1 + 1 ≤ obs.length)
    (hdisj : off2 + 16 ≤ off1 ∨ off1 + 1 ≤ off2) :
    readOptU128 (writeOptU8 obs off1 v) off2 = readOptU128 obs off2 := by
  unfold readOptU128 writeOptU8
  have hlen : ([some v] : List (Option (BitVec 8))).length = 1 := rfl
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU32_writeOptU128_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 128} (h1 : off1 + 16 ≤ obs.length)
    (hdisj : off2 + 4 ≤ off1 ∨ off1 + 16 ≤ off2) :
    readOptU32 (writeOptU128 obs off1 v) off2 = readOptU32 obs off2 := by
  unfold readOptU32 writeOptU128
  have hlen : ((Arm64.leBytes128 v).map some).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU128_writeOptU32_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 32} (h1 : off1 + 4 ≤ obs.length)
    (hdisj : off2 + 16 ≤ off1 ∨ off1 + 4 ≤ off2) :
    readOptU128 (writeOptU32 obs off1 v) off2 = readOptU128 obs off2 := by
  unfold readOptU128 writeOptU32
  have hlen : ((Arm64.leBytes32 v).map some).length = 4 := by simp [Arm64.leBytes32]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU64_writeOptU128_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 128} (h1 : off1 + 16 ≤ obs.length)
    (hdisj : off2 + 8 ≤ off1 ∨ off1 + 16 ≤ off2) :
    readOptU64 (writeOptU128 obs off1 v) off2 = readOptU64 obs off2 := by
  unfold readOptU64 writeOptU128
  have hlen : ((Arm64.leBytes128 v).map some).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU128_writeOptU64_disjoint {obs : List (Option (BitVec 8))} {off1 off2 : Nat}
    {v : BitVec 64} (h1 : off1 + 8 ≤ obs.length)
    (hdisj : off2 + 16 ≤ off1 ∨ off1 + 8 ≤ off2) :
    readOptU128 (writeOptU64 obs off1 v) off2 = readOptU128 obs off2 := by
  unfold readOptU128 writeOptU64
  have hlen : ((Arm64.leBytes64 v).map some).length = 8 := by simp [Arm64.leBytes64]
  rw [readOptSlice_writeOptSlice_disjoint (by omega) (by omega)]

theorem readOptU16_writeOptU16_idx_ne {obs : List (Option (BitVec 8))} {i j : Nat}
    {v : BitVec 16} (h1 : 2 * i + 2 ≤ obs.length) (hne : i ≠ j) :
    readOptU16 (writeOptU16 obs (2 * i) v) (2 * j) = readOptU16 obs (2 * j) :=
  readOptU16_writeOptU16_disjoint h1 (by omega)

theorem readOptU32_writeOptU32_idx_ne {obs : List (Option (BitVec 8))} {i j : Nat}
    {v : BitVec 32} (h1 : 4 * i + 4 ≤ obs.length) (hne : i ≠ j) :
    readOptU32 (writeOptU32 obs (4 * i) v) (4 * j) = readOptU32 obs (4 * j) :=
  readOptU32_writeOptU32_disjoint h1 (by omega)

theorem readOptU64_writeOptU64_idx_ne {obs : List (Option (BitVec 8))} {i j : Nat}
    {v : BitVec 64} (h1 : 8 * i + 8 ≤ obs.length) (hne : i ≠ j) :
    readOptU64 (writeOptU64 obs (8 * i) v) (8 * j) = readOptU64 obs (8 * j) :=
  readOptU64_writeOptU64_disjoint h1 (by omega)

theorem readOptU128_writeOptU128_idx_ne {obs : List (Option (BitVec 8))} {i j : Nat}
    {v : BitVec 128} (h1 : 16 * i + 16 ≤ obs.length) (hne : i ≠ j) :
    readOptU128 (writeOptU128 obs (16 * i) v) (16 * j) = readOptU128 obs (16 * j) :=
  readOptU128_writeOptU128_disjoint h1 (by omega)

/-! ### Converting Typed Reads Back to `readOptBytes` for `readRWRegions` -/

theorem readOptBytes_of_readOptU8 {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 8}
    (hbnd : off + 1 ≤ obs.length) (h : readOptU8 obs off = some v) :
    readOptBytes (readOptSlice obs off 1) = some [v] := by
  unfold readOptU8 at h
  cases hr : readOptBytes (readOptSlice obs off 1) with
  | none => simp [hr] at h
  | some bs =>
      have hlen : bs.length = 1 := by
        rw [readOptBytes_eq_some_length hr, readOptSlice_length hbnd]
      rcases bs with _ | ⟨b0, _ | _⟩ <;> simp at hlen
      simp [hr] at h; subst h; rfl

theorem readOptBytes_of_readOptU16 {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ obs.length) (h : readOptU16 obs off = some v) :
    readOptBytes (readOptSlice obs off 2) = some (Arm64.leBytes16 v) := by
  unfold readOptU16 at h
  cases hr : readOptBytes (readOptSlice obs off 2) with
  | none => simp [hr] at h
  | some bs =>
      have hlen : bs.length = 2 := by
        rw [readOptBytes_eq_some_length hr, readOptSlice_length hbnd]
      simp [hr] at h; subst h
      have hle := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := 0) (by omega)
      simp only [List.drop_zero, ← hlen, List.take_length] at hle
      rw [hle]

theorem readOptBytes_of_readOptU32 {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ obs.length) (h : readOptU32 obs off = some v) :
    readOptBytes (readOptSlice obs off 4) = some (Arm64.leBytes32 v) := by
  unfold readOptU32 at h
  cases hr : readOptBytes (readOptSlice obs off 4) with
  | none => simp [hr] at h
  | some bs =>
      have hlen : bs.length = 4 := by
        rw [readOptBytes_eq_some_length hr, readOptSlice_length hbnd]
      simp [hr] at h; subst h
      have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
      simp only [List.drop_zero, ← hlen, List.take_length] at hle
      rw [hle]

theorem readOptBytes_of_readOptU64 {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ obs.length) (h : readOptU64 obs off = some v) :
    readOptBytes (readOptSlice obs off 8) = some (Arm64.leBytes64 v) := by
  unfold readOptU64 at h
  cases hr : readOptBytes (readOptSlice obs off 8) with
  | none => simp [hr] at h
  | some bs =>
      have hlen : bs.length = 8 := by
        rw [readOptBytes_eq_some_length hr, readOptSlice_length hbnd]
      simp [hr] at h; subst h
      have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
      simp only [List.drop_zero, ← hlen, List.take_length] at hle
      rw [hle]

theorem readOptBytes_of_readOptU128 {obs : List (Option (BitVec 8))} {off : Nat} {v : BitVec 128}
    (hbnd : off + 16 ≤ obs.length) (h : readOptU128 obs off = some v) :
    readOptBytes (readOptSlice obs off 16) = some (Arm64.leBytes128 v) := by
  unfold readOptU128 at h
  cases hr : readOptBytes (readOptSlice obs off 16) with
  | none => simp [hr] at h
  | some bs =>
      have hlen : bs.length = 16 := by
        rw [readOptBytes_eq_some_length hr, readOptSlice_length hbnd]
      simp [hr] at h; subst h
      have hle := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
      simp only [List.drop_zero, ← hlen, List.take_length] at hle
      rw [hle]

/-! ## 4. Pairwise `NoOvl` Multi-Region `readRWRegions` / `writeRWRegions` Dispatch -/

theorem readRWRegions_skip_noOvl {b1 b2 addr : BitVec 64} {obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {n2 off : Nat} {w : MemWidth}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + w.bytes ≤ n2) :
    readRWRegions ((b1, obs1) :: rest) addr w = readRWRegions rest addr w :=
  readRWRegions_miss_cons (hno.not_in_region haddr (by cases w <;> decide) hoff)

theorem writeRWRegions_skip_noOvl {b1 b2 addr : BitVec 64} {obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {n2 off : Nat} {patch : List (BitVec 8)}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hpos : 0 < patch.length)
    (hoff : off + patch.length ≤ n2) :
    writeRWRegions ((b1, obs1) :: rest) addr patch =
      (writeRWRegions rest addr patch).map ((b1, obs1) :: ·) := by
  have hmiss := hno.not_in_region haddr hpos hoff
  simp only [writeRWRegions, decide_eq_false hmiss, Bool.false_eq_true, ↓reduceIte]

/-- Hit head region `(base, obs)` at `base + off` for arbitrary partially-initialized `obs`. -/
theorem readRWRegions_hit_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {w : MemWidth} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + w.bytes ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off w.bytes) = some bs) :
    readRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) w = .hit bs := by
  simp only [readRWRegions, add_sub_cancel_toNat hoffLt, decide_eq_true hbnd, ↓reduceIte, hread]

/-- Hit head region `(base, obs)` for a write at `base + off`. -/
theorem writeRWRegions_hit_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {patch : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + patch.length ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) patch =
      some ((base, writeOptSlice obs off (patch.map some)) :: rest) := by
  simp only [writeRWRegions, add_sub_cancel_toNat hoffLt, decide_eq_true hbnd, ↓reduceIte]

theorem readRWRegions_hit_0 {b0 : BitVec 64} {obs0 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {w : MemWidth} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + w.bytes ≤ obs0.length)
    (hread : readOptBytes (readOptSlice obs0 off w.bytes) = some bs) :
    readRWRegions ((b0, obs0) :: rest) (b0 + BitVec.ofNat 64 off) w = .hit bs :=
  readRWRegions_hit_head hoffLt hbnd hread

theorem readRWRegions_hit_1 {b0 b1 : BitVec 64} {obs0 obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {w : MemWidth} {bs : List (BitVec 8)}
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hbnd : off + w.bytes ≤ obs1.length)
    (hread : readOptBytes (readOptSlice obs1 off w.bytes) = some bs) :
    readRWRegions ((b0, obs0) :: (b1, obs1) :: rest) (b1 + BitVec.ofNat 64 off) w = .hit bs := by
  rw [readRWRegions_skip_noOvl h01 rfl hbnd]
  have hwPos : 0 < w.bytes := by cases w <;> decide
  exact readRWRegions_hit_head (by have := h01.2.1; omega) hbnd hread

theorem readRWRegions_hit_2 {b0 b1 b2 : BitVec 64} {obs0 obs1 obs2 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {w : MemWidth} {bs : List (BitVec 8)}
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hbnd : off + w.bytes ≤ obs2.length)
    (hread : readOptBytes (readOptSlice obs2 off w.bytes) = some bs) :
    readRWRegions ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: rest) (b2 + BitVec.ofNat 64 off) w =
      .hit bs := by
  rw [readRWRegions_skip_noOvl h02 rfl hbnd, readRWRegions_skip_noOvl h12 rfl hbnd]
  have hwPos : 0 < w.bytes := by cases w <;> decide
  exact readRWRegions_hit_head (by have := h02.2.1; omega) hbnd hread

theorem readRWRegions_hit_3 {b0 b1 b2 b3 : BitVec 64}
    {obs0 obs1 obs2 obs3 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {w : MemWidth} {bs : List (BitVec 8)}
    (h03 : NoOvl b0 obs0.length b3 obs3.length)
    (h13 : NoOvl b1 obs1.length b3 obs3.length)
    (h23 : NoOvl b2 obs2.length b3 obs3.length)
    (hbnd : off + w.bytes ≤ obs3.length)
    (hread : readOptBytes (readOptSlice obs3 off w.bytes) = some bs) :
    readRWRegions ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: (b3, obs3) :: rest)
      (b3 + BitVec.ofNat 64 off) w = .hit bs := by
  rw [readRWRegions_skip_noOvl h03 rfl hbnd, readRWRegions_skip_noOvl h13 rfl hbnd,
      readRWRegions_skip_noOvl h23 rfl hbnd]
  have hwPos : 0 < w.bytes := by cases w <;> decide
  exact readRWRegions_hit_head (by have := h03.2.1; omega) hbnd hread

theorem writeRWRegions_hit_0 {b0 : BitVec 64} {obs0 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {patch : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + patch.length ≤ obs0.length) :
    writeRWRegions ((b0, obs0) :: rest) (b0 + BitVec.ofNat 64 off) patch =
      some ((b0, writeOptSlice obs0 off (patch.map some)) :: rest) :=
  writeRWRegions_hit_head hoffLt hbnd

theorem writeRWRegions_hit_1 {b0 b1 : BitVec 64} {obs0 obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {patch : List (BitVec 8)}
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hpos : 0 < patch.length)
    (hbnd : off + patch.length ≤ obs1.length) :
    writeRWRegions ((b0, obs0) :: (b1, obs1) :: rest) (b1 + BitVec.ofNat 64 off) patch =
      some ((b0, obs0) :: (b1, writeOptSlice obs1 off (patch.map some)) :: rest) := by
  rw [writeRWRegions_skip_noOvl h01 rfl hpos hbnd,
      writeRWRegions_hit_head (by have := h01.2.1; omega) hbnd]
  rfl

theorem writeRWRegions_hit_2 {b0 b1 b2 : BitVec 64} {obs0 obs1 obs2 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {patch : List (BitVec 8)}
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hpos : 0 < patch.length)
    (hbnd : off + patch.length ≤ obs2.length) :
    writeRWRegions ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: rest) (b2 + BitVec.ofNat 64 off) patch =
      some ((b0, obs0) :: (b1, obs1) :: (b2, writeOptSlice obs2 off (patch.map some)) :: rest) := by
  rw [writeRWRegions_skip_noOvl h02 rfl hpos hbnd,
      writeRWRegions_skip_noOvl h12 rfl hpos hbnd,
      writeRWRegions_hit_head (by have := h02.2.1; omega) hbnd]
  rfl

theorem writeRWRegions_hit_3 {b0 b1 b2 b3 : BitVec 64}
    {obs0 obs1 obs2 obs3 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {patch : List (BitVec 8)}
    (h03 : NoOvl b0 obs0.length b3 obs3.length)
    (h13 : NoOvl b1 obs1.length b3 obs3.length)
    (h23 : NoOvl b2 obs2.length b3 obs3.length)
    (hpos : 0 < patch.length)
    (hbnd : off + patch.length ≤ obs3.length) :
    writeRWRegions ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: (b3, obs3) :: rest)
      (b3 + BitVec.ofNat 64 off) patch =
      some ((b0, obs0) :: (b1, obs1) :: (b2, obs2) ::
        (b3, writeOptSlice obs3 off (patch.map some)) :: rest) := by
  rw [writeRWRegions_skip_noOvl h03 rfl hpos hbnd,
      writeRWRegions_skip_noOvl h13 rfl hpos hbnd,
      writeRWRegions_skip_noOvl h23 rfl hpos hbnd,
      writeRWRegions_hit_head (by have := h03.2.1; omega) hbnd]
  rfl

/-! ### Typed `u8` / `u16` / `u32` / `u64` Region Hit Wrappers -/

theorem readStateMem_hit_u8_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v : BitVec 8}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 1 ≤ obs.length) (h : readOptU8 obs off = some v) :
    readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) .B8 = some [v] := by
  unfold readStateMem
  rw [readRWRegions_hit_head (w := .B8) hoffLt hbnd (readOptBytes_of_readOptU8 hbnd h)]

theorem readStateMem_hit_u16_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v : BitVec 16}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 2 ≤ obs.length) (h : readOptU16 obs off = some v) :
    readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) .H16 =
      some (Arm64.leBytes16 v) := by
  unfold readStateMem
  rw [readRWRegions_hit_head (w := .H16) hoffLt hbnd (readOptBytes_of_readOptU16 hbnd h)]

theorem readStateMem_hit_u32_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v : BitVec 32}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 4 ≤ obs.length) (h : readOptU32 obs off = some v) :
    readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) .W32 =
      some (Arm64.leBytes32 v) := by
  unfold readStateMem
  rw [readRWRegions_hit_head (w := .W32) hoffLt hbnd (readOptBytes_of_readOptU32 hbnd h)]

theorem readStateMem_hit_u64_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v : BitVec 64}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 8 ≤ obs.length) (h : readOptU64 obs off = some v) :
    readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) .X64 =
      some (Arm64.leBytes64 v) := by
  unfold readStateMem
  rw [readRWRegions_hit_head (w := .X64) hoffLt hbnd (readOptBytes_of_readOptU64 hbnd h)]

theorem writeRWRegions_hit_u8_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v : BitVec 8}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 1 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) [v] =
      some ((base, writeOptU8 obs off v) :: rest) :=
  writeRWRegions_hit_head hoffLt hbnd

theorem writeRWRegions_hit_u16_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v : BitVec 16}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 2 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) (Arm64.leBytes16 v) =
      some ((base, writeOptU16 obs off v) :: rest) :=
  writeRWRegions_hit_head hoffLt (by simpa [Arm64.leBytes16] using hbnd)

theorem writeRWRegions_hit_u32_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v : BitVec 32}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 4 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) (Arm64.leBytes32 v) =
      some ((base, writeOptU32 obs off v) :: rest) :=
  writeRWRegions_hit_head hoffLt (by simpa [Arm64.leBytes32] using hbnd)

theorem writeRWRegions_hit_u64_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v : BitVec 64}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 8 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) (Arm64.leBytes64 v) =
      some ((base, writeOptU64 obs off v) :: rest) :=
  writeRWRegions_hit_head hoffLt (by simpa [Arm64.leBytes64] using hbnd)

theorem writeRWRegions_hit_u128_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v : BitVec 128}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 16 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off) (Arm64.leBytes128 v) =
      some ((base, writeOptU128 obs off v) :: rest) :=
  writeRWRegions_hit_head hoffLt (by simpa [Arm64.leBytes128, Arm64.leBytes64] using hbnd)

theorem writeRWRegions_hit_u128_pair_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {v1 v2 : BitVec 128}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 32 ≤ obs.length) :
    writeRWRegions ((base, obs) :: rest) (base + BitVec.ofNat 64 off)
        (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2) =
      some ((base, writeOptU128 (writeOptU128 obs off v1) (off + 16) v2) :: rest) := by
  have hlen : (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2).length = 32 := rfl
  rw [writeRWRegions_hit_head hoffLt (by omega), List.map_append]
  have hp1 : ((Arm64.leBytes128 v1).map some).length = 16 := rfl
  have hwr := writeOptSlice_append (obs := obs) (off := off)
    (p1 := (Arm64.leBytes128 v1).map some) (p2 := (Arm64.leBytes128 v2).map some) (by omega)
  rw [hp1] at hwr
  rw [hwr]
  rfl

/-! ## 5. 16-Byte / 32-Byte / N-Byte NEON Multi-Region Dispatch (`readRWRegions{16,32,N}`) -/

theorem readRWRegions16_skip_noOvl {b1 b2 addr : BitVec 64} {obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {n2 off : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + 16 ≤ n2) :
    readRWRegions16 ((b1, obs1) :: rest) addr = readRWRegions16 rest addr :=
  readRWRegions16_miss_cons (hno.not_in_region haddr (by decide) hoff)

/-- Hit head region `(base, obs)` at `base + off` for a 16-byte vector read. -/
theorem readRWRegions16_hit_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + 16 ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off 16) = some bs) :
    readRWRegions16 ((base, obs) :: rest) (base + BitVec.ofNat 64 off) = .hit bs := by
  simp only [readRWRegions16, add_sub_cancel_toNat hoffLt, decide_eq_true hbnd, ↓reduceIte, hread]

theorem readRWRegions16_hit_0 {b0 : BitVec 64} {obs0 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + 16 ≤ obs0.length)
    (hread : readOptBytes (readOptSlice obs0 off 16) = some bs) :
    readRWRegions16 ((b0, obs0) :: rest) (b0 + BitVec.ofNat 64 off) = .hit bs :=
  readRWRegions16_hit_head hoffLt hbnd hread

theorem readRWRegions16_hit_1 {b0 b1 : BitVec 64} {obs0 obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hbnd : off + 16 ≤ obs1.length)
    (hread : readOptBytes (readOptSlice obs1 off 16) = some bs) :
    readRWRegions16 ((b0, obs0) :: (b1, obs1) :: rest) (b1 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions16_skip_noOvl h01 rfl hbnd]
  exact readRWRegions16_hit_head (by have := h01.2.1; omega) hbnd hread

theorem readRWRegions16_hit_2 {b0 b1 b2 : BitVec 64} {obs0 obs1 obs2 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hbnd : off + 16 ≤ obs2.length)
    (hread : readOptBytes (readOptSlice obs2 off 16) = some bs) :
    readRWRegions16 ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: rest)
      (b2 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions16_skip_noOvl h02 rfl hbnd, readRWRegions16_skip_noOvl h12 rfl hbnd]
  exact readRWRegions16_hit_head (by have := h02.2.1; omega) hbnd hread

theorem readRWRegions16_hit_3 {b0 b1 b2 b3 : BitVec 64}
    {obs0 obs1 obs2 obs3 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h03 : NoOvl b0 obs0.length b3 obs3.length)
    (h13 : NoOvl b1 obs1.length b3 obs3.length)
    (h23 : NoOvl b2 obs2.length b3 obs3.length)
    (hbnd : off + 16 ≤ obs3.length)
    (hread : readOptBytes (readOptSlice obs3 off 16) = some bs) :
    readRWRegions16 ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: (b3, obs3) :: rest)
      (b3 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions16_skip_noOvl h03 rfl hbnd, readRWRegions16_skip_noOvl h13 rfl hbnd,
      readRWRegions16_skip_noOvl h23 rfl hbnd]
  exact readRWRegions16_hit_head (by have := h03.2.1; omega) hbnd hread

theorem readRWRegions32_skip_noOvl {b1 b2 addr : BitVec 64} {obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {n2 off : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + 32 ≤ n2) :
    readRWRegions32 ((b1, obs1) :: rest) addr = readRWRegions32 rest addr :=
  readRWRegions32_miss_cons (hno.not_in_region haddr (by decide) hoff)

/-- Hit head region `(base, obs)` at `base + off` for a 32-byte vector pair read. -/
theorem readRWRegions32_hit_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + 32 ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off 32) = some bs) :
    readRWRegions32 ((base, obs) :: rest) (base + BitVec.ofNat 64 off) = .hit bs := by
  simp only [readRWRegions32, add_sub_cancel_toNat hoffLt, decide_eq_true hbnd, ↓reduceIte, hread]

theorem readRWRegions32_hit_0 {b0 : BitVec 64} {obs0 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + 32 ≤ obs0.length)
    (hread : readOptBytes (readOptSlice obs0 off 32) = some bs) :
    readRWRegions32 ((b0, obs0) :: rest) (b0 + BitVec.ofNat 64 off) = .hit bs :=
  readRWRegions32_hit_head hoffLt hbnd hread

theorem readRWRegions32_hit_1 {b0 b1 : BitVec 64} {obs0 obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hbnd : off + 32 ≤ obs1.length)
    (hread : readOptBytes (readOptSlice obs1 off 32) = some bs) :
    readRWRegions32 ((b0, obs0) :: (b1, obs1) :: rest) (b1 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions32_skip_noOvl h01 rfl hbnd]
  exact readRWRegions32_hit_head (by have := h01.2.1; omega) hbnd hread

theorem readRWRegions32_hit_2 {b0 b1 b2 : BitVec 64} {obs0 obs1 obs2 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hbnd : off + 32 ≤ obs2.length)
    (hread : readOptBytes (readOptSlice obs2 off 32) = some bs) :
    readRWRegions32 ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: rest)
      (b2 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions32_skip_noOvl h02 rfl hbnd, readRWRegions32_skip_noOvl h12 rfl hbnd]
  exact readRWRegions32_hit_head (by have := h02.2.1; omega) hbnd hread

theorem readRWRegions32_hit_3 {b0 b1 b2 b3 : BitVec 64}
    {obs0 obs1 obs2 obs3 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (h03 : NoOvl b0 obs0.length b3 obs3.length)
    (h13 : NoOvl b1 obs1.length b3 obs3.length)
    (h23 : NoOvl b2 obs2.length b3 obs3.length)
    (hbnd : off + 32 ≤ obs3.length)
    (hread : readOptBytes (readOptSlice obs3 off 32) = some bs) :
    readRWRegions32 ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: (b3, obs3) :: rest)
      (b3 + BitVec.ofNat 64 off) = .hit bs := by
  rw [readRWRegions32_skip_noOvl h03 rfl hbnd, readRWRegions32_skip_noOvl h13 rfl hbnd,
      readRWRegions32_skip_noOvl h23 rfl hbnd]
  exact readRWRegions32_hit_head (by have := h03.2.1; omega) hbnd hread

theorem readRWRegionsN_skip_noOvl {b1 b2 addr : BitVec 64} {obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {n2 off len : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hpos : 0 < len)
    (hoff : off + len ≤ n2) :
    readRWRegionsN ((b1, obs1) :: rest) addr len = readRWRegionsN rest addr len := by
  have hmiss := hno.not_in_region haddr hpos hoff
  simp only [readRWRegionsN, decide_eq_false hmiss, Bool.false_eq_true, ↓reduceIte]

/-- Hit head region `(base, obs)` at `base + off` for an `len`-byte vector read. -/
theorem readRWRegionsN_hit_head {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {off len : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + len ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off len) = some bs) :
    readRWRegionsN ((base, obs) :: rest) (base + BitVec.ofNat 64 off) len = .hit bs := by
  simp only [readRWRegionsN, add_sub_cancel_toNat hoffLt, decide_eq_true hbnd, ↓reduceIte, hread]

theorem readRWRegionsN_hit_0 {b0 : BitVec 64} {obs0 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off len : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + len ≤ obs0.length)
    (hread : readOptBytes (readOptSlice obs0 off len) = some bs) :
    readRWRegionsN ((b0, obs0) :: rest) (b0 + BitVec.ofNat 64 off) len = .hit bs :=
  readRWRegionsN_hit_head hoffLt hbnd hread

theorem readRWRegionsN_hit_1 {b0 b1 : BitVec 64} {obs0 obs1 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off len : Nat} {bs : List (BitVec 8)}
    (h01 : NoOvl b0 obs0.length b1 obs1.length)
    (hpos : 0 < len)
    (hbnd : off + len ≤ obs1.length)
    (hread : readOptBytes (readOptSlice obs1 off len) = some bs) :
    readRWRegionsN ((b0, obs0) :: (b1, obs1) :: rest) (b1 + BitVec.ofNat 64 off) len = .hit bs := by
  rw [readRWRegionsN_skip_noOvl h01 rfl hpos hbnd]
  exact readRWRegionsN_hit_head (by have := h01.2.1; omega) hbnd hread

theorem readRWRegionsN_hit_2 {b0 b1 b2 : BitVec 64} {obs0 obs1 obs2 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off len : Nat} {bs : List (BitVec 8)}
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hpos : 0 < len)
    (hbnd : off + len ≤ obs2.length)
    (hread : readOptBytes (readOptSlice obs2 off len) = some bs) :
    readRWRegionsN ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: rest)
      (b2 + BitVec.ofNat 64 off) len = .hit bs := by
  rw [readRWRegionsN_skip_noOvl h02 rfl hpos hbnd, readRWRegionsN_skip_noOvl h12 rfl hpos hbnd]
  exact readRWRegionsN_hit_head (by have := h02.2.1; omega) hbnd hread

theorem readRWRegionsN_hit_3 {b0 b1 b2 b3 : BitVec 64}
    {obs0 obs1 obs2 obs3 : List (Option (BitVec 8))}
    {rest : List RWRegion} {off len : Nat} {bs : List (BitVec 8)}
    (h03 : NoOvl b0 obs0.length b3 obs3.length)
    (h13 : NoOvl b1 obs1.length b3 obs3.length)
    (h23 : NoOvl b2 obs2.length b3 obs3.length)
    (hpos : 0 < len)
    (hbnd : off + len ≤ obs3.length)
    (hread : readOptBytes (readOptSlice obs3 off len) = some bs) :
    readRWRegionsN ((b0, obs0) :: (b1, obs1) :: (b2, obs2) :: (b3, obs3) :: rest)
      (b3 + BitVec.ofNat 64 off) len = .hit bs := by
  rw [readRWRegionsN_skip_noOvl h03 rfl hpos hbnd, readRWRegionsN_skip_noOvl h13 rfl hpos hbnd,
      readRWRegionsN_skip_noOvl h23 rfl hpos hbnd]
  exact readRWRegionsN_hit_head (by have := h03.2.1; omega) hbnd hread

/-! ### `readStateMem16` / `readStateMem32` / `readStateMemN` Head Hit Wrappers -/

theorem readStateMem16_hit_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 16 ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off 16) = some bs) :
    readStateMem16 ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) = some bs := by
  unfold readStateMem16
  rw [readRWRegions16_hit_head hoffLt hbnd hread]

theorem readStateMem16_hit_u128_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v : BitVec 128}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 16 ≤ obs.length) (h : readOptU128 obs off = some v) :
    readStateMem16 ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) =
      some (Arm64.leBytes128 v) :=
  readStateMem16_hit_head ro hoffLt hbnd (readOptBytes_of_readOptU128 hbnd h)

theorem readStateMem32_hit_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 32 ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off 32) = some bs) :
    readStateMem32 ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) = some bs := by
  unfold readStateMem32
  rw [readRWRegions32_hit_head hoffLt hbnd hread]

theorem readStateMem32_hit_u128_pair_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {v1 v2 : BitVec 128}
    (hoffLt : off < 2 ^ 64) (hbnd : off + 32 ≤ obs.length)
    (h1 : readOptU128 obs off = some v1)
    (h2 : readOptU128 obs (off + 16) = some v2) :
    readStateMem32 ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) =
      some (Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2) := by
  have h1' := readOptBytes_of_readOptU128 (by omega) h1
  have h2' := readOptBytes_of_readOptU128 (by omega) h2
  have hslice : readOptSlice obs off 32 =
      readOptSlice obs off 16 ++ readOptSlice obs (off + 16) 16 :=
    readOptSlice_add obs off 16 16
  exact readStateMem32_hit_head ro hoffLt hbnd (hslice ▸ readOptBytes_append h1' h2')

theorem readStateMemN_hit_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off len : Nat}
    {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64) (hbnd : off + len ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off len) = some bs) :
    readStateMemN ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) len = some bs := by
  unfold readStateMemN
  rw [readRWRegionsN_hit_head hoffLt hbnd hread]

end VDec.Extract.RWArray
