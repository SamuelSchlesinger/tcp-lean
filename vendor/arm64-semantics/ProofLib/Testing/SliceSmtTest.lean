/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.Bytes
import ProofLib.BV.SliceSmt

/-!
# End-to-End Proof-Producing `slice_smt` Test Suite (`ProofLib.Testing.SliceSmtTest`)

Exercises the full Rust `bv-smt --solve-slice` → zero-TCB Lean 4 proof reconstructor
pipeline (`ProofLib/BV/SliceSmt.lean`) against `ProofLib/Pure/Bytes.lean` across:
- 7-nested `writeSlice` chains with cross-write `readSlice` stitching,
- 4-write struct-update disjointness and symbolic left/right disjointness,
- Adjacent `writeSlice` coalescing, disjoint `writeSlice` commutation, and same-offset overwrite,
- `writeSlice_of_readSlice` idempotence and nested `readSlice` composition,
- Little-endian word/byte roundtrip stitching (`leBytes16`/`32`/`64`/`128` + `word*OfBytesLE`),
- `List.take` / `List.drop` / `++` normalization and `List.replicate _ 0#8` vs byte literals,
- Mixed `BitVec 64` pointer/offset arithmetic (`off = (p - base).toNat`, `p = base + (i <<< 3)`),
- Negative `#guard_msgs` tests on false slice equalities,
- Strict `#print axioms` checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.SliceSmtTest

open AtomSep.Pure

/-! ## 1. 7-Nested `writeSlice` + Cross-Write `readSlice` Stitch -/

theorem seven_nested_writeSlice_cross_stitch
    (bs p0 p1 p2 p3 p4 p5 p6 : List (BitVec 8))
    (hbs : bs.length = 128)
    (hp0 : p0.length = 8)
    (hp1 : p1.length = 16)
    (hp2 : p2.length = 8)
    (hp3 : p3.length = 8)
    (hp4 : p4.length = 8)
    (hp5 : p5.length = 8)
    (hp6 : p6.length = 8) :
    let s1 := writeSlice bs 0x00 p0
    let s2 := writeSlice s1 0x08 p1
    let s3 := writeSlice s2 0x18 p2
    let s4 := writeSlice s3 0x20 p3
    let s5 := writeSlice s4 0x28 p4
    let s6 := writeSlice s5 0x30 p5
    let s7 := writeSlice s6 0x38 p6
    readSlice s7 0x10 0x10 = readSlice p1 8 8 ++ p2 := by
  slice_smt

/-! ## 2. 4-Write Struct Update Disjointness -/

theorem four_write_struct_disjoint
    (bs f0 f1 f2 f3 : List (BitVec 8))
    (hbs : bs.length = 64)
    (hf0 : f0.length = 8)
    (hf1 : f1.length = 8)
    (hf2 : f2.length = 8)
    (hf3 : f3.length = 8) :
    readSlice
      (writeSlice (writeSlice (writeSlice (writeSlice bs 0 f0) 8 f1) 16 f2) 24 f3)
      32 16 = readSlice bs 32 16 := by
  slice_smt

/-! ## 3. Symbolic Left / Right Disjointness -/

theorem symbolic_disjoint_left
    (bs src : List (BitVec 8)) (pos len off : Nat)
    (hfit : off + src.length ≤ bs.length)
    (hleft : pos + len ≤ off) :
    readSlice (writeSlice bs off src) pos len = readSlice bs pos len := by
  slice_smt

theorem symbolic_disjoint_right
    (bs src : List (BitVec 8)) (pos len off : Nat)
    (hfit : off + src.length ≤ bs.length)
    (hright : off + src.length ≤ pos) :
    readSlice (writeSlice bs off src) pos len = readSlice bs pos len := by
  slice_smt

theorem symbolic_disjoint_or
    (bs src : List (BitVec 8)) (pos len off : Nat)
    (hfit : off + src.length ≤ bs.length)
    (hdisj : pos + len ≤ off ∨ off + src.length ≤ pos) :
    readSlice (writeSlice bs off src) pos len = readSlice bs pos len := by
  slice_smt

/-! ## 4. Adjacent `writeSlice` Coalescing, Commutation, & Overwrite -/

theorem writeSlice_adjacent_coalesce
    (bs p1 p2 : List (BitVec 8)) (off : Nat)
    (hfit : off + p1.length + p2.length ≤ bs.length) :
    writeSlice (writeSlice bs off p1) (off + p1.length) p2 =
      writeSlice bs off (p1 ++ p2) := by
  slice_smt

theorem writeSlice_disjoint_comm
    (bs p1 p2 : List (BitVec 8)) (o1 o2 : Nat)
    (h1 : o1 + p1.length ≤ bs.length)
    (h2 : o2 + p2.length ≤ bs.length)
    (hdisj : o1 + p1.length ≤ o2 ∨ o2 + p2.length ≤ o1) :
    writeSlice (writeSlice bs o1 p1) o2 p2 =
      writeSlice (writeSlice bs o2 p2) o1 p1 := by
  slice_smt

theorem writeSlice_same_overwrite
    (bs p1 p2 : List (BitVec 8)) (off : Nat)
    (hfit : off + p1.length ≤ bs.length)
    (hlen : p1.length = p2.length) :
    writeSlice (writeSlice bs off p1) off p2 = writeSlice bs off p2 := by
  slice_smt

/-! ## 5. `writeSlice_of_readSlice` Idempotence & Nested `readSlice` -/

theorem writeSlice_of_readSlice_idemp
    (bs : List (BitVec 8)) (lo len : Nat)
    (hfit : lo + len ≤ bs.length) :
    writeSlice bs lo (readSlice bs lo len) = bs := by
  slice_smt

theorem readSlice_nested_prefix
    (bs : List (BitVec 8)) (off : Nat) :
    readSlice (readSlice bs off 56) 0 4 = readSlice bs off 4 := by
  slice_smt

theorem readSlice_writeSlice_sub_slice
    (bs patch : List (BitVec 8)) (wOff rOff rLen : Nat)
    (hfit : wOff + patch.length ≤ bs.length)
    (hlo : wOff ≤ rOff)
    (hhi : rOff + rLen ≤ wOff + patch.length) :
    readSlice (writeSlice bs wOff patch) rOff rLen =
      readSlice patch (rOff - wOff) rLen := by
  slice_smt

/-! ## 6. Little-Endian Word/Byte Roundtrip Stitching -/

theorem leBytes64_pair_stitch
    (bs : List (BitVec 8)) (off : Nat)
    (hfit : off + 16 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs (off + 8)) =
      readSlice bs off 16 := by
  slice_smt

theorem leBytes32_pair_stitch
    (bs : List (BitVec 8)) (off : Nat)
    (hfit : off + 8 ≤ bs.length) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE bs off) ++
      Arm64.leBytes32 (Arm64.word32OfBytesLE bs (off + 4)) =
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) := by
  slice_smt

theorem leBytes128_eq_readSlice
    (bs : List (BitVec 8)) (off : Nat)
    (hfit : off + 16 ≤ bs.length) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs off) = readSlice bs off 16 := by
  slice_smt

theorem leBytes16_word_bv_eq
    (w : BitVec 16) :
    Arm64.leBytes16 (w + 0#16) = Arm64.leBytes16 w := by
  slice_smt

/-! ## 7. `List.take` / `List.drop` / `++` / `replicate` / `LitBytes` Normalization -/

theorem drop_take_to_readSlice
    (bs : List (BitVec 8)) (off len : Nat) :
    (bs.drop off).take len = readSlice bs off len := by
  slice_smt

theorem take_drop_append_span
    (a b : List (BitVec 8)) (ha : a.length = 8) (_hb : b.length = 8) :
    readSlice (a ++ b) 4 8 = (a.drop 4) ++ (b.take 4) := by
  slice_smt

theorem append_assoc_nil_norm
    (a b c : List (BitVec 8)) :
    (([] ++ a) ++ b) ++ (c ++ []) = a ++ (b ++ c) := by
  slice_smt

theorem full_buffer_split
    (bs : List (BitVec 8)) (hbs : bs.length = 16) :
    bs = readSlice bs 0 8 ++ readSlice bs 8 8 := by
  slice_smt

theorem repeat_zero_eq_lit_bytes (n : Nat) (hn : n = 4) :
    List.replicate n (0#8) = [0#8, 0#8, 0#8, 0#8] := by
  slice_smt

theorem read_zero_is_nil (bs : List (BitVec 8)) (off n : Nat) (hn : n = 0) :
    readSlice bs off n = [] := by
  slice_smt

/-! ## 8. Mixed `BitVec 64` Pointer & Offset Equality -/

theorem mixed_bv64_offset_read_write_same
    (bs patch : List (BitVec 8))
    (base p i : BitVec 64) (off : Nat)
    (hp : p = base + (i <<< 3))
    (hoff : off = (p - base).toNat)
    (hi : i.toNat < 16)
    (hpatch : patch.length = 8)
    (hbs : bs.length = 256) :
    readSlice (writeSlice bs (i.toNat * 8) patch) off 8 = patch := by
  slice_smt

theorem mixed_bv64_offset_disjoint
    (bs patch : List (BitVec 8))
    (base p q : BitVec 64)
    (hp : p = base + 8#64)
    (hq : q = base + 24#64)
    (hpatch : patch.length = 8)
    (hbs : bs.length = 64) :
    readSlice (writeSlice bs (p - base).toNat patch) (q - base).toNat 8 =
      readSlice bs 24 8 := by
  slice_smt

/-! ## 8b. Polarity-Sound Context Encoding (`xs ≠ ys`, `¬ (∃ ...)`, Top-Level `And`) -/

theorem polarity_sound_ne_and_neg_opaque
    (xs ys patch : List (BitVec 8))
    (hxs : xs.length = 16)
    (_hys : ys.length = 16)
    (hpatch : patch.length = 8)
    (_h_ne : xs ≠ ys)
    (_h_neg : ¬ (∃ n : Nat, n = 0)) :
    readSlice (writeSlice xs 0 patch) 8 8 = readSlice xs 8 8 := by
  slice_smt

theorem polarity_sound_top_and
    (xs patch : List (BitVec 8)) (P : Prop)
    (h : P ∧ xs.length = 16 ∧ patch.length = 8) :
    readSlice (writeSlice xs 0 patch) 8 8 = readSlice xs 8 8 := by
  slice_smt

/-! ## 9. Negative `#guard_msgs` Tests (Clean Failure on False Equalities) -/

/--
error: slice_smt: could not prove slice equality
-/
#guard_msgs in
theorem false_slice_equality_rejected
    (bs patch : List (BitVec 8))
    (hbs : bs.length = 16) (hp : patch.length = 8) :
    readSlice (writeSlice bs 0 patch) 0 8 = readSlice bs 0 8 := by
  slice_smt

/--
error: slice_smt: could not prove slice equality
-/
#guard_msgs in
theorem false_slice_equality_rejected_with_ne_and_neg_opaque
    (xs ys patch : List (BitVec 8))
    (hxs : xs.length = 16)
    (_hys : ys.length = 16)
    (hpatch : patch.length = 8)
    (_h_ne : xs ≠ ys)
    (_h_neg : ¬ (∃ n : Nat, n = 0)) :
    readSlice (writeSlice xs 0 patch) 0 8 = readSlice xs 0 8 := by
  slice_smt

/--
error: slice_smt: expected a `List (BitVec 8)` equality, got type:
  Nat
-/
#guard_msgs in
theorem non_slice_goal_rejected (n : Nat) : n = n := by
  slice_smt

/-! ## 10. Strict Axiom Hygiene (`[propext, Classical.choice, Quot.sound]` Only) -/

/--
info: 'ProofLib.Testing.SliceSmtTest.seven_nested_writeSlice_cross_stitch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms seven_nested_writeSlice_cross_stitch

/--
info: 'ProofLib.Testing.SliceSmtTest.four_write_struct_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms four_write_struct_disjoint

/--
info: 'ProofLib.Testing.SliceSmtTest.symbolic_disjoint_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symbolic_disjoint_or

/--
info: 'ProofLib.Testing.SliceSmtTest.writeSlice_adjacent_coalesce' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms writeSlice_adjacent_coalesce

/--
info: 'ProofLib.Testing.SliceSmtTest.writeSlice_disjoint_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms writeSlice_disjoint_comm

/--
info: 'ProofLib.Testing.SliceSmtTest.writeSlice_of_readSlice_idemp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms writeSlice_of_readSlice_idemp

/--
info: 'ProofLib.Testing.SliceSmtTest.readSlice_nested_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms readSlice_nested_prefix

/--
info: 'ProofLib.Testing.SliceSmtTest.leBytes64_pair_stitch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leBytes64_pair_stitch

/--
info: 'ProofLib.Testing.SliceSmtTest.take_drop_append_span' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms take_drop_append_span

/--
info: 'ProofLib.Testing.SliceSmtTest.mixed_bv64_offset_read_write_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mixed_bv64_offset_read_write_same

/--
info: 'ProofLib.Testing.SliceSmtTest.mixed_bv64_offset_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mixed_bv64_offset_disjoint

end ProofLib.Testing.SliceSmtTest
