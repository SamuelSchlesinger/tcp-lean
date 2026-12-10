/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.IR.Tactics
public import ProofLib.BV.Addr
import ProofLib.Sep.Focus
public meta import Lean
public meta import ProofLib.Sep.Tactics

/-!
# `LowIR` Proof Ergonomics (`VDec.IR.Ergonomics`)

- **Layer / Role**: Untrusted proof combinators and tactics (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - **Shared Byte-Slice & Agreement Lemma Pack (`vdec_slice`)**:
    `ptsTo_ptsTo_overlap_agree`, `ptsTo_ptsTo_slice_agree`, `ptsTo_ptsTo_byte_agree`,
    `ptsTo_ptsToU8_byte_agree`, `readSlice` ↔ `List.extract` bridges,
    `word{16,32,64}OfBytesLE` over `readSlice`/`writeSlice`, `getElem` over `readSlice`/`writeSlice`,
    and the closed `vdec_slice` tactic.
  - **Arbitrary-Offset Slice Load/Store Combinators**:
    `wpOps_load{8,16,32,64,Pair64}_*_slice_off` and `wpOps_store{8,16,32,64,Pair64}_*_slice_off`
    over `ptsTo base dq fullBs` requiring no `2 * idx` alignment or `oldV`/`hslice` hints.
  - **`ir_step_slice` & `ir_steps_slice`**: MetaM tactics that automatically locate the enclosing
    `ptsTo base dq bs` atom, extract the byte offset `off : Nat`, prove `addr = base + off` and
    in-bounds `off + width ≤ bs.length`, and step scalar/pair loads and stores without manual
    `wpOps.conseq`.
  - **`ir_switch`**: unfolds `wpSwitch` (and `wpOps [] (.switch ...)`) into one clean subgoal per
    live arm with automatic dead-arm pruning (`ir_switch`), or directly selects a matching arm
    (`ir_switch at h` / `ir_switch key`).
  - **`ir_branch_nat [h]`**: splits `condBr`, normalizes AArch64 flags and `BitVec` comparisons
    into clean `Nat`/`BitVec` hypotheses, and prunes trivially contradictory arms.
  - **`ir_loop` & `ir_ret_auto`**: concise measure-based loop induction over `IRReaches.nat_loop`
    and one-line return discharge handling trailing ops, `abiCallPost*`, `allocasUninit`,
    `bupd_intro`, and `sep_frame`.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open Arm64 AtomSep

/-! ## 1. Shared Byte-Slice Agreement & BitVec-Pack Lemma Pack -/

/-- Two overlapping `ptsTo` cells agree on any shared byte window `[off1, off1 + len)` and
    `[off2, off2 + len)` starting at the same address, preserving both spatial resources. -/
theorem ptsTo_ptsTo_overlap_agree {base1 base2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)} {off1 off2 len : Nat}
    (haddr : base1 + BitVec.ofNat 64 off1 = base2 + BitVec.ofNat 64 off2)
    (h1 : off1 + len ≤ bs1.length) (h2 : off2 + len ≤ bs2.length) :
    (ptsTo base1 dq1 bs1 ∗ ptsTo base2 dq2 bs2) ⊢
      ⌜AtomSep.Pure.readSlice bs1 off1 len = AtomSep.Pure.readSlice bs2 off2 len⌝ ∗
        (ptsTo base1 dq1 bs1 ∗ ptsTo base2 dq2 bs2) := by
  refine assert_pure_left ?_
  have hf1 : ptsTo base1 dq1 bs1 =
      (ptsTo (base1 + BitVec.ofNat 64 off1) dq1 (AtomSep.Pure.readSlice bs1 off1 len) ∗
        PtsToFocusedRest base1 dq1 bs1 off1 len) :=
    ptsTo_focus_eq rfl h1
  have hf2 : ptsTo base2 dq2 bs2 =
      (ptsTo (base1 + BitVec.ofNat 64 off1) dq2 (AtomSep.Pure.readSlice bs2 off2 len) ∗
        PtsToFocusedRest base2 dq2 bs2 off2 len) :=
    ptsTo_focus_eq haddr h2
  rw [hf1, hf2]
  have hlen : (AtomSep.Pure.readSlice bs1 off1 len).length =
      (AtomSep.Pure.readSlice bs2 off2 len).length := by
    rw [AtomSep.Pure.readSlice_length h1, AtomSep.Pure.readSlice_length h2]
  have hperm :
      ((ptsTo (base1 + BitVec.ofNat 64 off1) dq1 (AtomSep.Pure.readSlice bs1 off1 len) ∗
          PtsToFocusedRest base1 dq1 bs1 off1 len) ∗
        (ptsTo (base1 + BitVec.ofNat 64 off1) dq2 (AtomSep.Pure.readSlice bs2 off2 len) ∗
          PtsToFocusedRest base2 dq2 bs2 off2 len)) ⊢
      ((ptsTo (base1 + BitVec.ofNat 64 off1) dq1 (AtomSep.Pure.readSlice bs1 off1 len) ∗
          ptsTo (base1 + BitVec.ofNat 64 off1) dq2 (AtomSep.Pure.readSlice bs2 off2 len)) ∗
        (PtsToFocusedRest base1 dq1 bs1 off1 len ∗ PtsToFocusedRest base2 dq2 bs2 off2 len)) := by
    sep_perm
  exact hperm.trans ((sepConj_elim_left _ _).trans (ptsTo_agree hlen))

/-- A sub-slice `ptsTo addr2 dq2 bs2` overlapping `ptsTo base1 dq1 bs1` at offset `off` agrees with
    `AtomSep.Pure.readSlice bs1 off bs2.length`, preserving both spatial resources. -/
theorem ptsTo_ptsTo_slice_agree {base1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (haddr : addr2 = base1 + BitVec.ofNat 64 off)
    (hbnd : off + bs2.length ≤ bs1.length) :
    (ptsTo base1 dq1 bs1 ∗ ptsTo addr2 dq2 bs2) ⊢
      ⌜bs2 = AtomSep.Pure.readSlice bs1 off bs2.length⌝ ∗
        (ptsTo base1 dq1 bs1 ∗ ptsTo addr2 dq2 bs2) := by
  have haddr' : base1 + BitVec.ofNat 64 off = addr2 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero, haddr]
  have h := ptsTo_ptsTo_overlap_agree (dq1 := dq1) (dq2 := dq2) (bs1 := bs1) (bs2 := bs2)
    haddr' hbnd (by omega)
  have hfull : AtomSep.Pure.readSlice bs2 0 bs2.length = bs2 := AtomSep.Pure.readSlice_full bs2
  rw [hfull] at h
  refine h.trans (sepConj_mono_left _ ?_)
  exact pure_elim fun heq => pure_intro heq.symm

/-- A single-byte `ptsTo addr2 dq2 [b]` overlapping `ptsTo base1 dq1 bs1` at offset `off` agrees
    with `bs1[off]`, preserving both spatial resources. -/
theorem ptsTo_ptsTo_byte_agree {base1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 : List (BitVec 8)} {b : BitVec 8} {off : Nat}
    (haddr : addr2 = base1 + BitVec.ofNat 64 off)
    (hoff : off < bs1.length) :
    (ptsTo base1 dq1 bs1 ∗ ptsTo addr2 dq2 [b]) ⊢
      ⌜b = bs1[off]'hoff⌝ ∗ (ptsTo base1 dq1 bs1 ∗ ptsTo addr2 dq2 [b]) := by
  have h := ptsTo_ptsTo_slice_agree (dq1 := dq1) (dq2 := dq2) (bs1 := bs1) (bs2 := [b])
    haddr (by simp; omega)
  simp only [List.length_singleton, readSlice_one_eq hoff] at h
  refine h.trans (sepConj_mono_left _ ?_)
  exact pure_elim fun heq => pure_intro (List.cons.inj heq).1

/-- A `ptsToU8 addr2 dq2 b` cell overlapping `ptsTo base1 dq1 bs1` at offset `off` agrees with
    `bs1[off]`, preserving both spatial resources. -/
theorem ptsTo_ptsToU8_byte_agree {base1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 : List (BitVec 8)} {b : BitVec 8} {off : Nat}
    (haddr : addr2 = base1 + BitVec.ofNat 64 off)
    (hoff : off < bs1.length) :
    (ptsTo base1 dq1 bs1 ∗ ptsToU8 addr2 dq2 b) ⊢
      ⌜b = bs1[off]'hoff⌝ ∗ (ptsTo base1 dq1 bs1 ∗ ptsToU8 addr2 dq2 b) :=
  ptsTo_ptsTo_byte_agree haddr hoff

/-- `AtomSep.Pure.readSlice bs off len` equals `bs.extract off (off + len)`. -/
theorem readSlice_eq_extract (bs : List (BitVec 8)) (off len : Nat) :
    AtomSep.Pure.readSlice bs off len = bs.extract off (off + len) := by
  simp only [AtomSep.Pure.readSlice, List.extract_eq_take_drop, Nat.add_sub_cancel_left]

/-- `bs.extract lo hi` equals `AtomSep.Pure.readSlice bs lo (hi - lo)`. -/
theorem extract_eq_readSlice (bs : List (BitVec 8)) (lo hi : Nat) :
    bs.extract lo hi = AtomSep.Pure.readSlice bs lo (hi - lo) := by
  simp only [AtomSep.Pure.readSlice, List.extract_eq_take_drop]

/-- Reading a 32-bit LE word at offset `0` of `readSlice bs off 4` equals `word32OfBytesLE bs off`. -/
theorem word32OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0 = Arm64.word32OfBytesLE bs off := by
  unfold Arm64.word32OfBytesLE
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, AtomSep.Pure.readSlice]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, List.getElem?_drop, List.getElem?_drop, List.getElem?_drop]
  simp only [Nat.add_zero]

/-- Reading a 16-bit LE word at offset `off2` inside `readSlice bs off1 len` equals reading at `off1 + off2`. -/
theorem word16OfBytesLE_readSlice_at (bs : List (BitVec 8)) {off1 off2 len : Nat}
    (h : off2 + 2 ≤ len) :
    Arm64.word16OfBytesLE (AtomSep.Pure.readSlice bs off1 len) off2 =
      Arm64.word16OfBytesLE bs (off1 + off2) := by
  unfold Arm64.word16OfBytesLE
  simp only [List.getD_eq_getElem?_getD, AtomSep.Pure.readSlice]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, List.getElem?_drop, Nat.add_assoc]

/-- Reading a 32-bit LE word at offset `off2` inside `readSlice bs off1 len` equals reading at `off1 + off2`. -/
theorem word32OfBytesLE_readSlice_at (bs : List (BitVec 8)) {off1 off2 len : Nat}
    (h : off2 + 4 ≤ len) :
    Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs off1 len) off2 =
      Arm64.word32OfBytesLE bs (off1 + off2) := by
  unfold Arm64.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, AtomSep.Pure.readSlice]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, List.getElem?_drop, List.getElem?_drop, List.getElem?_drop]
  simp only [Nat.add_assoc]

/-- Reading a 64-bit LE word at offset `off2` inside `readSlice bs off1 len` equals reading at `off1 + off2`. -/
theorem word64OfBytesLE_readSlice_at (bs : List (BitVec 8)) {off1 off2 len : Nat}
    (h : off2 + 8 ≤ len) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off1 len) off2 =
      Arm64.word64OfBytesLE bs (off1 + off2) := by
  unfold Arm64.word64OfBytesLE
  rw [word32OfBytesLE_readSlice_at bs (by omega), word32OfBytesLE_readSlice_at bs (by omega),
    Nat.add_assoc]

/-- Reading a 64-bit LE word at offset `0` of `readSlice bs off 8` equals `word64OfBytesLE bs off`. -/
theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = Arm64.word64OfBytesLE bs off := by
  simpa using word64OfBytesLE_readSlice_at bs (off1 := off) (off2 := 0) (len := 8) (by omega)

/-- Read-after-write round-trip for a 16-bit LE word stored via `writeSlice`. -/
theorem word16OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 16}
    (h : off + 2 ≤ bs.length) :
    Arm64.word16OfBytesLE (AtomSep.Pure.writeSlice bs off (Arm64.leBytes16 v)) off = v := by
  rw [← word16OfBytesLE_readSlice]
  have hlen : (Arm64.leBytes16 v).length = 2 := by simp [Arm64.leBytes16]
  have hrw := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := Arm64.leBytes16 v) (by rw [hlen]; exact h)
  rw [hlen] at hrw
  rw [hrw]
  exact AtomSep.Pure.word16OfBytesLE_leBytes16 v

/-- Read-after-write round-trip for a 32-bit LE word stored via `writeSlice`. -/
theorem word32OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (h : off + 4 ≤ bs.length) :
    Arm64.word32OfBytesLE (AtomSep.Pure.writeSlice bs off (Arm64.leBytes32 v)) off = v := by
  rw [← word32OfBytesLE_readSlice]
  have hlen : (Arm64.leBytes32 v).length = 4 := by simp [Arm64.leBytes32]
  have hrw := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := Arm64.leBytes32 v) (by rw [hlen]; exact h)
  rw [hlen] at hrw
  rw [hrw]
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 v

/-- Read-after-write round-trip for a 64-bit LE word stored via `writeSlice`. -/
theorem word64OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (h : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE (AtomSep.Pure.writeSlice bs off (Arm64.leBytes64 v)) off = v := by
  rw [← word64OfBytesLE_readSlice]
  have hlen : (Arm64.leBytes64 v).length = 8 := by simp [Arm64.leBytes64]
  have hrw := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := Arm64.leBytes64 v) (by rw [hlen]; exact h)
  rw [hlen] at hrw
  rw [hrw]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 v

/-- Read-after-write frame law for `word16OfBytesLE` under a disjoint `writeSlice`. -/
theorem word16OfBytesLE_writeSlice_disjoint {bs patch : List (BitVec 8)} {wOff rOff : Nat}
    (hw : wOff + patch.length ≤ bs.length)
    (hdisj : rOff + 2 ≤ wOff ∨ wOff + patch.length ≤ rOff) :
    Arm64.word16OfBytesLE (AtomSep.Pure.writeSlice bs wOff patch) rOff =
      Arm64.word16OfBytesLE bs rOff := by
  rw [← word16OfBytesLE_readSlice, AtomSep.Pure.readSlice_writeSlice_disjoint hw hdisj,
    word16OfBytesLE_readSlice]

/-- Read-after-write frame law for `word32OfBytesLE` under a disjoint `writeSlice`. -/
theorem word32OfBytesLE_writeSlice_disjoint {bs patch : List (BitVec 8)} {wOff rOff : Nat}
    (hw : wOff + patch.length ≤ bs.length)
    (hdisj : rOff + 4 ≤ wOff ∨ wOff + patch.length ≤ rOff) :
    Arm64.word32OfBytesLE (AtomSep.Pure.writeSlice bs wOff patch) rOff =
      Arm64.word32OfBytesLE bs rOff := by
  rw [← word32OfBytesLE_readSlice, AtomSep.Pure.readSlice_writeSlice_disjoint hw hdisj,
    word32OfBytesLE_readSlice]

/-- Read-after-write frame law for `word64OfBytesLE` under a disjoint `writeSlice`. -/
theorem word64OfBytesLE_writeSlice_disjoint {bs patch : List (BitVec 8)} {wOff rOff : Nat}
    (hw : wOff + patch.length ≤ bs.length)
    (hdisj : rOff + 8 ≤ wOff ∨ wOff + patch.length ≤ rOff) :
    Arm64.word64OfBytesLE (AtomSep.Pure.writeSlice bs wOff patch) rOff =
      Arm64.word64OfBytesLE bs rOff := by
  rw [← word64OfBytesLE_readSlice, AtomSep.Pure.readSlice_writeSlice_disjoint hw hdisj,
    word64OfBytesLE_readSlice]

/-- Byte indexing inside `AtomSep.Pure.readSlice bs off len`. -/
theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (hi : i < (AtomSep.Pure.readSlice bs off len).length) :
    (AtomSep.Pure.readSlice bs off len)[i] =
      bs[off + i]'(by
        simp only [AtomSep.Pure.readSlice, List.length_take, List.length_drop] at hi
        omega) := by
  simp only [AtomSep.Pure.readSlice, List.getElem_take, List.getElem_drop]

/-- Byte indexing into `writeSlice bs off patch` before the written window. -/
theorem getElem_writeSlice_of_lt {bs patch : List (BitVec 8)} {off i : Nat}
    (hlt : i < off) (hi : i < (AtomSep.Pure.writeSlice bs off patch).length)
    (hobs : off ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off patch)[i] = bs[i]'(by omega) := by
  simp only [AtomSep.Pure.writeSlice] at hi ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp

/-- Byte indexing into `writeSlice bs off patch` inside the written window. -/
theorem getElem_writeSlice_in {bs patch : List (BitVec 8)} {off i : Nat}
    (hlo : off ≤ i) (hhi : i < off + patch.length)
    (hi : i < (AtomSep.Pure.writeSlice bs off patch).length)
    (hobs : off ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off patch)[i] = patch[i - off]'(by omega) := by
  simp only [AtomSep.Pure.writeSlice] at hi ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp [Nat.min_eq_left hobs]

/-- Byte indexing into `writeSlice bs off patch` after the written window. -/
theorem getElem_writeSlice_of_ge {bs patch : List (BitVec 8)} {off i : Nat}
    (hge : off + patch.length ≤ i)
    (hi : i < (AtomSep.Pure.writeSlice bs off patch).length)
    (hobs : off + patch.length ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off patch)[i] = bs[i]'(by
      have hl : (AtomSep.Pure.writeSlice bs off patch).length = bs.length :=
        AtomSep.Pure.writeSlice_length hobs
      omega) := by
  simp only [AtomSep.Pure.writeSlice] at hi ⊢
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : off ≤ bs.length),
    List.getElem_drop]
  congr 1; omega

/-- Closed `simp` tactic for byte-slice (`readSlice`, `writeSlice`, `List.extract`) and
    little-endian word (`word{16,32,64}OfBytesLE`, `leBytes{16,32,64}`) round-trips. -/
macro "vdec_slice" : tactic =>
  `(tactic| simp (discharger := first
    | assumption
    | omega
    | decide
    | (simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
        List.length_set, List.length_append, List.length_take, List.length_drop,
        AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
        AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
        List.length_singleton]; omega)) only [
    AtomSep.Pure.readSlice_length, AtomSep.Pure.writeSlice_length,
    AtomSep.Pure.readSlice_writeSlice_same, AtomSep.Pure.readSlice_writeSlice_disjoint,
    AtomSep.Pure.writeSlice_writeSlice_same, AtomSep.Pure.readSlice_full,
    AtomSep.Pure.readSlice_zero_len, AtomSep.Pure.readSlice_zero_exact,
    AtomSep.Pure.writeSlice_of_readSlice, AtomSep.Pure.readSlice_readSlice,
    AtomSep.Pure.word16OfBytesLE_leBytes16, AtomSep.Pure.word32OfBytesLE_leBytes32,
    AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word128OfBytesLE_leBytes128,
    AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
    AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
    AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice,
    AtomSep.Pure.leBytes32_word32OfBytesLE_eq_readSlice,
    AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice,
    VDec.IR.readSlice_one_eq, VDec.IR.writeSlice_singleton_eq_set,
    VDec.IR.extract_eq_readSlice,
    VDec.IR.word16OfBytesLE_readSlice, VDec.IR.word32OfBytesLE_readSlice,
    VDec.IR.word64OfBytesLE_readSlice,
    VDec.IR.word16OfBytesLE_readSlice_at, VDec.IR.word32OfBytesLE_readSlice_at,
    VDec.IR.word64OfBytesLE_readSlice_at,
    VDec.IR.word16OfBytesLE_writeSlice_same, VDec.IR.word32OfBytesLE_writeSlice_same,
    VDec.IR.word64OfBytesLE_writeSlice_same,
    VDec.IR.word16OfBytesLE_writeSlice_disjoint, VDec.IR.word32OfBytesLE_writeSlice_disjoint,
    VDec.IR.word64OfBytesLE_writeSlice_disjoint,
    VDec.IR.getElem_readSlice, VDec.IR.getElem_writeSlice_of_lt,
    VDec.IR.getElem_writeSlice_in, VDec.IR.getElem_writeSlice_of_ge,
    Nat.add_zero, Nat.zero_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    List.length_set, List.length_singleton])

/-- Closed `simp` tactic for byte-slice and little-endian word round-trips in hypothesis `h`. -/
macro "vdec_slice" "at" h:ident : tactic =>
  `(tactic| simp (discharger := first
    | assumption
    | omega
    | decide
    | (simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
        List.length_set, List.length_append, List.length_take, List.length_drop,
        AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
        AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
        List.length_singleton]; omega)) only [
    AtomSep.Pure.readSlice_length, AtomSep.Pure.writeSlice_length,
    AtomSep.Pure.readSlice_writeSlice_same, AtomSep.Pure.readSlice_writeSlice_disjoint,
    AtomSep.Pure.writeSlice_writeSlice_same, AtomSep.Pure.readSlice_full,
    AtomSep.Pure.readSlice_zero_len, AtomSep.Pure.readSlice_zero_exact,
    AtomSep.Pure.writeSlice_of_readSlice, AtomSep.Pure.readSlice_readSlice,
    AtomSep.Pure.word16OfBytesLE_leBytes16, AtomSep.Pure.word32OfBytesLE_leBytes32,
    AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word128OfBytesLE_leBytes128,
    AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
    AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
    AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice,
    AtomSep.Pure.leBytes32_word32OfBytesLE_eq_readSlice,
    AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice,
    VDec.IR.readSlice_one_eq, VDec.IR.writeSlice_singleton_eq_set,
    VDec.IR.extract_eq_readSlice,
    VDec.IR.word16OfBytesLE_readSlice, VDec.IR.word32OfBytesLE_readSlice,
    VDec.IR.word64OfBytesLE_readSlice,
    VDec.IR.word16OfBytesLE_readSlice_at, VDec.IR.word32OfBytesLE_readSlice_at,
    VDec.IR.word64OfBytesLE_readSlice_at,
    VDec.IR.word16OfBytesLE_writeSlice_same, VDec.IR.word32OfBytesLE_writeSlice_same,
    VDec.IR.word64OfBytesLE_writeSlice_same,
    VDec.IR.word16OfBytesLE_writeSlice_disjoint, VDec.IR.word32OfBytesLE_writeSlice_disjoint,
    VDec.IR.word64OfBytesLE_writeSlice_disjoint,
    VDec.IR.getElem_readSlice, VDec.IR.getElem_writeSlice_of_lt,
    VDec.IR.getElem_writeSlice_in, VDec.IR.getElem_writeSlice_of_ge,
    Nat.add_zero, Nat.zero_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    List.length_set, List.length_singleton] at $h:ident)

/-! ## 2. Arbitrary-Offset Slice Load/Store `wpOps` Combinators -/

/-- Arbitrary-`dq` unsigned byte load to 64-bit from a byte slice `ptsTo base dq fullBs`. -/
theorem wpOps_load8_u64_byte_dq {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hoff : off < fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((fullBs[off]'hoff).zeroExtend 64) :: env) (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .B8 false true addrIdx :: rest) env P k := by
  have hbnd : off + 1 ≤ fullBs.length := by omega
  have hlen : (AtomSep.Pure.readSlice fullBs off 1).length = 1 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 1,
    PtsToFocusedRest base dq fullBs off 1 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .B8 false true (AtomSep.Pure.readSlice fullBs off 1) =
        .i64 ((fullBs[off]'hoff).zeroExtend 64) := by
      simp [decodeLoadVal, readSlice_one_eq hoff]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 16-bit unsigned load to 32-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load16_u32_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 2 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i32 ((Arm64.word16OfBytesLE fullBs off).zeroExtend 32) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .H16 false false addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 2).length = 2 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 2,
    PtsToFocusedRest base dq fullBs off 2 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .H16 false false (AtomSep.Pure.readSlice fullBs off 2) =
        .i32 ((Arm64.word16OfBytesLE fullBs off).zeroExtend 32) := by
      simp [decodeLoadVal, word16OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 16-bit unsigned load to 64-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load16_u64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 2 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((Arm64.word16OfBytesLE fullBs off).zeroExtend 64) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .H16 false true addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 2).length = 2 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 2,
    PtsToFocusedRest base dq fullBs off 2 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .H16 false true (AtomSep.Pure.readSlice fullBs off 2) =
        .i64 ((Arm64.word16OfBytesLE fullBs off).zeroExtend 64) := by
      simp [decodeLoadVal, word16OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 16-bit signed load to 32-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load16_s32_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 2 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i32 ((Arm64.word16OfBytesLE fullBs off).signExtend 32) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .H16 true false addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 2).length = 2 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 2,
    PtsToFocusedRest base dq fullBs off 2 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .H16 true false (AtomSep.Pure.readSlice fullBs off 2) =
        .i32 ((Arm64.word16OfBytesLE fullBs off).signExtend 32) := by
      simp [decodeLoadVal, word16OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 16-bit signed load to 64-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load16_s64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 2 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((Arm64.word16OfBytesLE fullBs off).signExtend 64) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .H16 true true addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 2).length = 2 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 2,
    PtsToFocusedRest base dq fullBs off 2 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .H16 true true (AtomSep.Pure.readSlice fullBs off 2) =
        .i64 ((Arm64.word16OfBytesLE fullBs off).signExtend 64) := by
      simp [decodeLoadVal, word16OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 32-bit load to 32-bit from `ptsTo base dq fullBs` (requires no `hslice` hint). -/
theorem wpOps_load32_u32_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {signed : Bool} {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 4 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i32 (Arm64.word32OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .W32 signed false addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 4).length = 4 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 4,
    PtsToFocusedRest base dq fullBs off 4 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .W32 signed false (AtomSep.Pure.readSlice fullBs off 4) =
        .i32 (Arm64.word32OfBytesLE fullBs off) := by
      cases signed <;> simp [decodeLoadVal, word32OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 32-bit unsigned load to 64-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load32_u64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 4 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((Arm64.word32OfBytesLE fullBs off).zeroExtend 64) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .W32 false true addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 4).length = 4 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 4,
    PtsToFocusedRest base dq fullBs off 4 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .W32 false true (AtomSep.Pure.readSlice fullBs off 4) =
        .i64 ((Arm64.word32OfBytesLE fullBs off).zeroExtend 64) := by
      simp [decodeLoadVal, word32OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 32-bit signed load to 64-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load32_s64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 4 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((Arm64.word32OfBytesLE fullBs off).signExtend 64) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .W32 true true addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 4).length = 4 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 4,
    PtsToFocusedRest base dq fullBs off 4 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .W32 true true (AtomSep.Pure.readSlice fullBs off 4) =
        .i64 ((Arm64.word32OfBytesLE fullBs off).signExtend 64) := by
      simp [decodeLoadVal, word32OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 64-bit load from `ptsTo base dq fullBs` (requires no `hslice` hint). -/
theorem wpOps_load64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {signed : Bool} {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 8 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 (Arm64.word64OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .X64 signed true addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 8).length = 8 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 8,
    PtsToFocusedRest base dq fullBs off 8 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .X64 signed true (AtomSep.Pure.readSlice fullBs off 8) =
        .i64 (Arm64.word64OfBytesLE fullBs off) := by
      simp [decodeLoadVal, word64OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 64-bit load truncated to 32-bit from `ptsTo base dq fullBs`. -/
theorem wpOps_load64_32_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {signed : Bool} {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 8 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i32 ((Arm64.word64OfBytesLE fullBs off).truncate 32) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .X64 signed false addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 8).length = 8 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨dq, AtomSep.Pure.readSlice fullBs off 8,
    PtsToFocusedRest base dq fullBs off 8 ∗ R, hlen, ?_, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have hdec : decodeLoadVal .X64 signed false (AtomSep.Pure.readSlice fullBs off 8) =
        .i32 ((Arm64.word64OfBytesLE fullBs off).truncate 32) := by
      simp [decodeLoadVal, word64OfBytesLE_readSlice]
    rw [hdec]
    refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (ptsTo_unfocus_ro haddr rfl)

/-- Arbitrary-offset 128-bit pair load (`ldp x1, x2`) from `ptsTo base dq fullBs`. -/
theorem wpOps_loadPair64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 (Arm64.word64OfBytesLE fullBs (off + 8)) ::
        .i64 (Arm64.word64OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.loadPair64 addrIdx :: rest) env P k := by
  have hslice : AtomSep.Pure.readSlice fullBs off 16 =
      Arm64.leBytes64 (Arm64.word64OfBytesLE fullBs off) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE fullBs (off + 8)) := by
    rw [AtomSep.Pure.readSlice_split fullBs off 16 8 (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)]
  exact wpOps_loadPair64_slice hent haddr hbnd hslice hnext

/-- Arbitrary-offset 8-bit store into `ptsTo base .full fullBs` with normalized value `b`. -/
theorem wpOps_store8_byte_val {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hval : (envGet env valIdx).as32.truncate 8 = b)
    (hoff : off < fullBs.length)
    (hnext : wpOps callees allocaBase rest env (ptsTo base .full (fullBs.set off b) ∗ R) k) :
    wpOps callees allocaBase (.store .B8 addrIdx valIdx :: rest) env P k := by
  refine wpOps_store8_byte hent haddr hoff ?_
  rw [hval]; exact hnext

/-- Arbitrary-offset 16-bit store into `ptsTo base .full fullBs` updating via `writeSlice`. -/
theorem wpOps_store16_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat} {v : BitVec 16}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hval : (envGet env valIdx).as32.truncate 16 = v)
    (hbnd : off + 2 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest env
      (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off (Arm64.leBytes16 v)) ∗ R) k) :
    wpOps callees allocaBase (.store .H16 addrIdx valIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 2).length = 2 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨PtsToFocusedRest base .full fullBs off 2 ∗ R,
    Or.inr ⟨AtomSep.Pure.readSlice fullBs off 2, hlen, ?_⟩, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    have henc : encodeStoreVal .H16 (envGet env valIdx) = Arm64.leBytes16 v := by
      simp [encodeStoreVal, hval]
    rw [henc]
    exact sepConj_mono_left R (ptsTo_unfocus_write haddr (by simp [Arm64.leBytes16]) rfl)

/-- Arbitrary-offset 32-bit store into `ptsTo base .full fullBs` updating via `writeSlice`
    (requires no `oldV` or `hslice` hint). -/
theorem wpOps_store32_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hval : (envGet env valIdx).as32 = v)
    (hbnd : off + 4 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest env
      (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off (Arm64.leBytes32 v)) ∗ R) k) :
    wpOps callees allocaBase (.store .W32 addrIdx valIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 4).length = 4 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨PtsToFocusedRest base .full fullBs off 4 ∗ R,
    Or.inr ⟨AtomSep.Pure.readSlice fullBs off 4, hlen, ?_⟩, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    have henc : encodeStoreVal .W32 (envGet env valIdx) = Arm64.leBytes32 v := by
      simp [encodeStoreVal, hval]
    rw [henc]
    exact sepConj_mono_left R (ptsTo_unfocus_write haddr (by simp [Arm64.leBytes32]) rfl)

/-- Arbitrary-offset 64-bit store into `ptsTo base .full fullBs` updating via `writeSlice`
    (requires no `oldV` or `hslice` hint). -/
theorem wpOps_store64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hval : (envGet env valIdx).as64 = v)
    (hbnd : off + 8 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest env
      (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off (Arm64.leBytes64 v)) ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 8).length = 8 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨PtsToFocusedRest base .full fullBs off 8 ∗ R,
    Or.inr ⟨AtomSep.Pure.readSlice fullBs off 8, hlen, ?_⟩, ?_⟩
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine .conseq ?_ hnext
    rw [← sepConj_assoc]
    have henc : encodeStoreVal .X64 (envGet env valIdx) = Arm64.leBytes64 v := by
      simp [encodeStoreVal, hval]
    rw [henc]
    exact sepConj_mono_left R (ptsTo_unfocus_write haddr (by simp [Arm64.leBytes64]) rfl)

/-- Arbitrary-offset 128-bit pair store (`stp x1, x2`) into `ptsTo base .full fullBs`. -/
theorem wpOps_storePair64_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat} {v1 v2 : BitVec 64}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hv1 : (envGet env v1Idx).as64 = v1)
    (hv2 : (envGet env v2Idx).as64 = v2)
    (hbnd : off + 16 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest env
      (ptsTo base .full
        (AtomSep.Pure.writeSlice fullBs off (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2)) ∗ R) k) :
    wpOps callees allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 16).length = 16 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_step ⟨PtsToFocusedRest base .full fullBs off 16 ∗ R, ?_, ?_⟩
  · have h1 : P ⊢
        ptsTo (envGet env addrIdx).as64 .full (AtomSep.Pure.readSlice fullBs off 16) ∗
          (PtsToFocusedRest base .full fullBs off 16 ∗ R) :=
      Entails.trans hent (Entails.trans
        (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
    exact h1.trans (bupd_sepConj_mono (ptsTo_to_uninit_len hlen) (bupd_intro _))
  · refine .conseq ?_ hnext
    rw [hv1, hv2]
    have hjoin :
        (ptsTo (envGet env addrIdx).as64 .full (Arm64.leBytes64 v1) ∗
          ptsTo ((envGet env addrIdx).as64 + 8#64) .full (Arm64.leBytes64 v2)) =
        ptsTo (envGet env addrIdx).as64 .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) := by
      have h := ptsTo_append (addr := (envGet env addrIdx).as64) (dq := .full)
        (bs1 := Arm64.leBytes64 v1) (bs2 := Arm64.leBytes64 v2) (by simp [Arm64.leBytes64])
      simpa [Arm64.leBytes64] using h.symm
    have hreassoc :
        (ptsTo (envGet env addrIdx).as64 .full (Arm64.leBytes64 v1) ∗
          ptsTo ((envGet env addrIdx).as64 + 8#64) .full (Arm64.leBytes64 v2) ∗
          PtsToFocusedRest base .full fullBs off 16 ∗ R) ⊢
        ((ptsTo (envGet env addrIdx).as64 .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) ∗
          PtsToFocusedRest base .full fullBs off 16) ∗ R) := by
      rw [← hjoin]; sep_perm
    exact hreassoc.trans
      (sepConj_mono_left R (ptsTo_unfocus_write haddr (by simp [Arm64.leBytes64]) rfl))

/-! ## 3. `wpSwitch` Combinators -/

/-- Unfold one `wpSwitch` arm into its matched-key and skipped-key obligations. -/
theorem wpSwitch_cons_intro {onJump : BlockId → List Val → SepProp → Prop}
    {env : List Val} {v k : BitVec 64} {P : SepProp} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)}
    (hmatch : v = k → onJump tgt (envGetList env args) P)
    (hrest : v ≠ k → wpSwitch onJump env v P rest) :
    wpSwitch onJump env v P ((k, tgt, args) :: rest) :=
  ⟨hmatch, hrest⟩

/-- Skip the head arm of `wpSwitch` directly when `v ≠ k`. -/
theorem wpSwitch_skip_head {onJump : BlockId → List Val → SepProp → Prop}
    {env : List Val} {v k : BitVec 64} {P : SepProp} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)}
    (hne : v ≠ k)
    (hrest : wpSwitch onJump env v P rest) :
    wpSwitch onJump env v P ((k, tgt, args) :: rest) :=
  ⟨fun heq => absurd heq hne, fun _ => hrest⟩

/-! ## 4. `ir_branch_nat` Tactic -/

/-- Normalize `LowIR` AArch64 flag / `BitVec` comparisons in hypothesis `h` to clean `Nat` or
    `BitVec` inequalities/equalities. -/
macro "ir_norm_branch_nat" h:ident : tactic =>
  `(tactic| (
    try ir_bv at $h:ident
    try simp only [conditionHolds_EQ_subPState, conditionHolds_NE_subPState,
      conditionHolds_CC_subPState_toNat, conditionHolds_CS_subPState_toNat,
      conditionHolds_HI_subPState_toNat, conditionHolds_LS_subPState_toNat,
      conditionHolds_GE_subPState, conditionHolds_LT_subPState,
      conditionHolds_GT_subPState, conditionHolds_LE_subPState,
      conditionHolds_MI_subPState, conditionHolds_PL_subPState,
      conditionHolds_EQ_addPState, conditionHolds_NE_addPState,
      conditionHolds_CS_addPState, conditionHolds_CC_addPState,
      conditionHolds_MI_addPState, conditionHolds_PL_addPState,
      conditionHolds_EQ_logicalPState_decide, conditionHolds_NE_logicalPState_decide,
      conditionHolds_MI_logicalPState, conditionHolds_PL_logicalPState,
      conditionHolds_GE_logicalPState, conditionHolds_LT_logicalPState,
      conditionHolds_CS_logicalPState, conditionHolds_CC_logicalPState,
      conditionHolds_VS_logicalPState, conditionHolds_VC_logicalPState,
      conditionHolds_HI_logicalPState, conditionHolds_LS_logicalPState,
      conditionHolds_AL, conditionHolds_NV] at $h:ident
    try simp only [ConditionHolds, subPState_z, logicalPState] at $h:ident
    try simp (discharger := first | assumption | decide) only [
      Bool.not_eq_true', Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not,
      beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      BitVec.ult_eq_decide, BitVec.ule_eq_decide,
      BitVec.slt_eq_decide, BitVec.sle_eq_decide,
      BitVec.lt_def, BitVec.le_def,
      VDec.IR.toNat_zeroExtend_eq, VDec.IR.toNat_truncate_of_lt,
      BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      Nat.not_lt, Nat.not_le, Classical.not_not] at $h:ident))

/-- Split a `condBr` goal (also stepping `wpOps [] (.condBr ...)` if needed), normalize the branch
    condition hypothesis `h` to clean `Nat`/`BitVec` inequalities/equalities, and automatically
    prune any arm whose `h` contradicts the local context. -/
macro "ir_branch_nat" h:ident : tactic =>
  `(tactic| (
    try (apply wpOps_nil_condBr_intro
         try dsimp only [evalCond, envGet, envGetList, Val.as64, Val.as32, Val.asFlags])
    constructor <;>
    (intro $h:ident
     ir_norm_branch_nat $h:ident
     try (exfalso; first | contradiction | omega | bv_omega | decide | ir_bv_solve))))

/-- Split a `condBr` goal with `ir_branch_nat` using default hypothesis name `hbr`. -/
macro "ir_branch_nat" : tactic => `(tactic| ir_branch_nat hbr)

/-! ## 5. MetaM Engines: `ir_switch`, `ir_step_slice`, and `ir_ret_auto` -/

meta section

open Lean Meta Elab Tactic

private def ergBv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private def ergBv32Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)
private def ergBv16Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 16)
private def ergBv8Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private def ergValTy : Expr := mkConst ``VDec.IR.Val
private def ergSepPropTy : Expr := mkConst ``AtomSep.SepProp

private def ergMkSepConj (a b : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.sepConj) a b

private def ergMkEqRefl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty e

private def ergMkEqSymm (ty a b hab : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) ty a b hab

private def ergMkEnvCons (v env : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) ergValTy v env

private def ergMkBv64OfNat (n : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n

private def ergMkZext (fromW toW : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit fromW) (mkNatLit toW) x

private def ergMkSext (fromW toW : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit fromW) (mkNatLit toW) x

private def ergMkTrunc (fromW toW : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.truncate) (mkNatLit fromW) (mkNatLit toW) x

private partial def ergCollectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e0 := e.cleanupAnnotations
  if e0.isAppOfArity ``AtomSep.sepConj 2 then
    ergCollectSepAtoms (e0.getArg! 1) (ergCollectSepAtoms (e0.getArg! 0) acc)
  else
    acc.push e

private partial def ergPullFirstMatching (P : Expr) (pred : Expr → Bool) :
    Option (Expr × Option Expr × Expr) :=
  let P0 := P.cleanupAnnotations
  if pred P0 then
    some (P, none, ergMkEqRefl ergSepPropTy P)
  else if P0.isAppOfArity ``AtomSep.sepConj 2 then
    let a := P0.getArg! 0
    let b := P0.getArg! 1
    match ergPullFirstMatching a pred with
    | some (t, none, _) =>
      some (t, some b, ergMkEqRefl ergSepPropTy P)
    | some (t, some rA, hA) =>
      let prf := mkApp5 (mkConst ``VDec.IR.sepConj_pull_left) a t rA b hA
      some (t, some (ergMkSepConj rA b), prf)
    | none =>
      match ergPullFirstMatching b pred with
      | some (t, none, _) =>
        let comm := mkApp2 (mkConst ``AtomSep.sepConj_comm) a t
        some (t, some a, comm)
      | some (t, some rB, hB) =>
        let prf := mkApp5 (mkConst ``VDec.IR.sepConj_pull_right_mid) a b t rB hB
        some (t, some (ergMkSepConj a rB), prf)
      | none => none
  else none

private def ergPullSingleAtomEnt (P atom : Expr) : MetaM (Expr × Expr) := do
  let atomClean := atom.cleanupAnnotations
  let (frameR, eqProof) ← match ergPullFirstMatching P (fun e => e == atomClean) with
    | some (_, some frameR, eqProof) => pure (frameR, eqProof)
    | some (t, none, _) =>
      let emp := mkConst ``AtomSep.emp
      let eqProof := ergMkEqSymm ergSepPropTy (ergMkSepConj t emp) t
        (mkApp (mkConst ``AtomSep.sepConj_emp) t)
      pure (emp, eqProof)
    | none =>
      let pullRes ← AtomSep.pullAtomsToFront P atom (dupPersistent := false)
      pure (pullRes.frameExpr, pullRes.eqProof)
  let rhs := ergMkSepConj atom frameR
  let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs eqProof
  return (frameR, hent)

private def ergGetNatLit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private def ergGetBv64Lit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    ergGetNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).cleanupAnnotations with
    | .lit (.natVal n) => some (n % 2 ^ 64)
    | _ => none
  else none

private def ergAsBv64Add? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    some (e.getArg! 4, e.getArg! 5)
  else none

private def ergAsBv64Sub? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HSub.hSub 6 then
    some (e.getArg! 4, e.getArg! 5)
  else none

private def ergBvTermToNatOff (t : Expr) : MetaM Expr := do
  let t := t.cleanupAnnotations
  if let some n := ergGetBv64Lit? t then
    return mkNatLit n
  if t.isAppOfArity ``BitVec.ofNat 2 then
    return (t.getArg! 1).cleanupAnnotations
  if t.isAppOfArity ``BitVec.zeroExtend 3 then
    let inner := (t.getArg! 2).cleanupAnnotations
    if inner.isAppOfArity ``BitVec.ofNat 2 then
      return (inner.getArg! 1).cleanupAnnotations
    return ← mkAppM ``BitVec.toNat #[inner]
  if t.isAppOfArity ``BitVec.setWidth 3 then
    let inner := (t.getArg! 2).cleanupAnnotations
    return ← mkAppM ``BitVec.toNat #[inner]
  mkAppM ``BitVec.toNat #[t]

private def ergAddNatExpr (a b : Expr) : MetaM Expr := do
  match ergGetNatLit? a, ergGetNatLit? b with
  | some 0, _ => return b
  | _, some 0 => return a
  | some m, some n => return mkNatLit (m + n)
  | _, _ => mkAppM ``HAdd.hAdd #[a, b]

/-- Recursively decompose a `BitVec 64` expression into `(base, additive terms)` under `+` and
    local `let` definitions. -/
private partial def ergDecomposeBv64Add (e : Expr) (fuel : Nat := 12) :
    MetaM (Expr × List Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then
    return (e, [])
  if let some (lhs, rhs) := ergAsBv64Add? e then
    let (root, rest) ← ergDecomposeBv64Add lhs (fuel - 1)
    return (root, rest ++ [rhs])
  if e.isFVar then
    if let some ldecl := (← getLCtx).find? e.fvarId! then
      if let some val := ldecl.value? then
        return ← ergDecomposeBv64Add val (fuel - 1)
  return (e, [])

/-- Extract constant offset `(root, off)` when `e = root + off` (modulo `+`/`-` constants). -/
private partial def ergSplitConstOff (e : Expr) (fuel : Nat := 12) :
    MetaM (Expr × UInt64) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then
    return (e, 0)
  if let some (lhs, rhs) := ergAsBv64Add? e then
    if let some k := ergGetBv64Lit? rhs then
      let (root, c) ← ergSplitConstOff lhs (fuel - 1)
      return (root, c + UInt64.ofNat k)
  if let some (lhs, rhs) := ergAsBv64Sub? e then
    if let some k := ergGetBv64Lit? rhs then
      let (root, c) ← ergSplitConstOff lhs (fuel - 1)
      return (root, c - UInt64.ofNat k)
  if e.isFVar then
    if let some ldecl := (← getLCtx).find? e.fvarId! then
      if let some val := ldecl.value? then
        return ← ergSplitConstOff val (fuel - 1)
  return (e, 0)

/-- Run a tactic script on a fresh goal of type `ty`, returning `some prf` iff it closes the goal
    with zero residual subgoals and no unassigned metavariables. -/
private def ergTrySolveProp (ty : Expr) (tac : TacticM Unit) : TacticM (Option Expr) := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar ty
  let saved ← Tactic.saveState
  try
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    tac
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      let prf ← instantiateMVars mvar
      if !(← hasAssignableMVar prf) then
        return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

private def ergReduceValProj (e : Expr) : MetaM Expr := do
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.reverse, ``List.reverseAux, ``List.append] do
    thms ← thms.addDeclToUnfold decl
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (e', _) ← Meta.dsimp e ctx
  return e'

private def ergExtractEnvValWithEq (env valIdxExpr : Expr) (projName : Name)
    (truncTo? : Option Nat := none) : MetaM (Expr × Expr) := do
  let rawProj := mkApp (mkConst projName) (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
  let raw := match truncTo? with
    | some w => ergMkTrunc 32 w rawProj
    | none => rawProj
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32,
      ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.reverse, ``List.reverseAux, ``List.append] do
    thms ← thms.addDeclToUnfold decl
  for lem in #[``VDec.IR.truncate8_zeroExtend32, ``VDec.IR.truncate16_zeroExtend32,
      ``VDec.IR.truncate32_zeroExtend64] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← Meta.simp raw ctx #[]
  let valTy ← inferType res.expr
  return (res.expr, res.proof?.getD (ergMkEqRefl valTy res.expr))

/-- Try to infer a candidate `off : Nat` such that `targetAddr = base + BitVec.ofNat 64 off`. -/
private def ergInferSliceOffsets (targetAddr base : Expr) : MetaM (Array Expr) := do
  let mut cands : Array Expr := #[]
  let pushUnique (arr : Array Expr) (e : Expr) : Array Expr :=
    if arr.any (fun x => x == e) then arr else arr.push e
  -- 1. Exact match: off = 0
  if targetAddr == base || (← withReducible (isDefEq targetAddr base)) then
    cands := pushUnique cands (mkNatLit 0)
  -- 2. Constant-offset difference: targetAddr = root + cT, base = root + cC
  let (rootT, offT) ← ergSplitConstOff targetAddr
  let (rootC, offC) ← ergSplitConstOff base
  if ← withReducible (isDefEq rootT rootC) then
    let diff := (offT - offC).toNat
    if diff < 2 ^ 32 then
      cands := pushUnique cands (mkNatLit diff)
  -- 3. Additive decomposition of targetAddr (and 1-hop local equalities `targetAddr = rhs`)
  let mut expandedTargets : Array Expr := #[targetAddr]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if ← withReducible (isDefEq lhs targetAddr) then
        expandedTargets := expandedTargets.push rhs
      else if ← withReducible (isDefEq rhs targetAddr) then
        expandedTargets := expandedTargets.push lhs
  for t in expandedTargets do
    let (root, terms) ← ergDecomposeBv64Add t
    if ← withReducible (isDefEq root base) then
      if terms.isEmpty then
        cands := pushUnique cands (mkNatLit 0)
      else
        let mut acc ← ergBvTermToNatOff terms.head!
        for trm in terms.tail! do
          let natT ← ergBvTermToNatOff trm
          acc ← ergAddNatExpr acc natT
        cands := pushUnique cands acc
    else
      -- Handle `targetAddr = (base + ...) + ...` where `base` itself is `root + c0`
      let (baseRoot, baseTerms) ← ergDecomposeBv64Add base
      if !baseTerms.isEmpty && (← withReducible (isDefEq root baseRoot)) then
        if baseTerms.length ≤ terms.length then
          let mut prefMatch := true
          for (bt, tt) in baseTerms.zip terms do
            if !(← withReducible (isDefEq bt tt)) then
              prefMatch := false
          if prefMatch then
            let rem := terms.drop baseTerms.length
            if rem.isEmpty then
              cands := pushUnique cands (mkNatLit 0)
            else
              let mut acc ← ergBvTermToNatOff rem.head!
              for trm in rem.tail! do
                let natT ← ergBvTermToNatOff trm
                acc ← ergAddNatExpr acc natT
              cands := pushUnique cands acc
  return cands

/-- Prove `lhs = base + BitVec.ofNat 64 off` via fast `bv_addr` / `bv_omega`. -/
private def ergProveSliceAddr (lhs base off : Expr) : TacticM (Option Expr) := do
  let rhs ← mkAppM ``HAdd.hAdd #[base, ergMkBv64OfNat off]
  let eqTy ← mkEq lhs rhs
  ergTrySolveProp eqTy do
    evalTactic (← `(tactic| (
      first
        | rfl
        | (try dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, List.reverse, List.reverseAux, List.append]
           try (first
             | rfl
             | bv_addr
             | (simp only [BitVec.add_zero, BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.add_assoc,
                 VDec.IR.toNat_zeroExtend_eq]; try bv_addr)
             | bv_omega)))))

/-- Prove `off < bs.length` (when `width = 1`) or `off + width ≤ bs.length` (when `width > 1`),
    normalizing `List.length` through `List.set`, `writeSlice`, `readSlice`, and `leBytes*`. -/
private def ergProveSliceBound (off bs : Expr) (width : Nat) : TacticM (Option Expr) := do
  let lenExpr ← mkAppM ``List.length #[bs]
  let bndTy ←
    if width == 1 then
      mkAppM ``LT.lt #[off, lenExpr]
    else
      let sum ← mkAppM ``HAdd.hAdd #[off, mkNatLit width]
      mkAppM ``LE.le #[sum, lenExpr]
  ergTrySolveProp bndTy do
    evalTactic (← `(tactic| (
      try simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
        List.length_set, List.length_append, List.length_take, List.length_drop,
        List.length_cons, List.length_nil, List.length_replicate,
        AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
        AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
        VDec.IR.toNat_zeroExtend_eq, BitVec.toNat_ofNat]
      first | omega | bv_omega)))

private def ergIsFullDfrac (dq : Expr) : MetaM Bool := do
  let dq := dq.cleanupAnnotations
  if dq.isConstOf ``AtomSep.Dfrac.full then return true
  withReducible (isDefEq dq (mkConst ``AtomSep.Dfrac.full))

/-- Core MetaM engine for `ir_step_slice`. -/
private def stepSliceCore : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    throwError "ir_step_slice: goal is not a `wpOps` judgment"
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops0 := (tgt.getArg! 2).cleanupAnnotations
  let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else whnf ops0
  let ops := ops.cleanupAnnotations
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then
    throwError "ir_step_slice: empty operation list"
  let op0 := (ops.getArg! 1).cleanupAnnotations
  let op ← if op0.isAppOf ``VDec.IR.Op.load || op0.isAppOf ``VDec.IR.Op.store ||
              op0.isAppOf ``VDec.IR.Op.loadPair64 || op0.isAppOf ``VDec.IR.Op.storePair64 then
    pure op0
  else
    whnf op0
  let op := op.cleanupAnnotations
  let rest := ops.getArg! 2
  let atoms := ergCollectSepAtoms P
  -- Collect all `AtomSep.ptsTo base dq bs` atoms in `P`
  let collectPtsTo (requireFull : Bool) : MetaM (Array (Expr × Expr × Expr × Expr)) := do
    let mut out : Array (Expr × Expr × Expr × Expr) := #[]
    for a in atoms do
      let a0 := a.cleanupAnnotations
      if a0.isAppOfArity ``AtomSep.ptsTo 3 then
        let base := a0.getArg! 0
        let dq := a0.getArg! 1
        let bs := a0.getArg! 2
        if !requireFull || (← ergIsFullDfrac dq) then
          out := out.push (a, base, dq, bs)
    return out
  let findSliceCell (addrIdx : Expr) (width : Nat) (requireFull : Bool) :
      TacticM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let targetAddr ← ergReduceValProj rawAddr
    let cands ← collectPtsTo requireFull
    for (atom, base, dq, bs) in cands do
      let offs ← ergInferSliceOffsets targetAddr base
      for off in offs do
        if let some hbnd ← ergProveSliceBound off bs width then
          if let some haddr ← ergProveSliceAddr rawAddr base off then
            return some (atom, base, dq, bs, off, haddr, hbnd)
    return none
  let finishWithPartial (partialPrf : Expr) : TacticM Unit := do
    let partialTy ← whnf (← inferType partialPrf)
    if !partialTy.isForall then
      throwError "ir_step_slice: internal error (expected continuation argument for {partialTy})"
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar partialTy.bindingDomain!
    mvarId.assign (mkApp partialPrf nextMVar)
    setGoals [nextMVar.mvarId!]
  -- Case 1: `.load w signed out64 addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations
    let signed := (op.getArg! 1).cleanupAnnotations
    let out64 := (op.getArg! 2).cleanupAnnotations
    let addrIdx := op.getArg! 3
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let targetAddr ← ergReduceValProj rawAddr
    if w.isConstOf ``Arm64.MemWidth.B8 then
      let some (atom, base, dq, bs, off, haddr, hoff) ← findSliceCell addrIdx 1 false
        | throwError "ir_step_slice: no in-bounds `ptsTo` slice cell found for {targetAddr} (width 1)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let thmName :=
        if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.false then
          ``VDec.IR.wpOps_load8_u32_byte_dq
        else if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.true then
          ``VDec.IR.wpOps_load8_u64_byte_dq
        else if signed.isConstOf ``Bool.true && out64.isConstOf ``Bool.false then
          ``VDec.IR.wpOps_load8_s32_byte_dq
        else
          ``VDec.IR.wpOps_load8_s64_byte_dq
      finishWithPartial <| mkAppN (mkConst thmName)
        #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, off, k, hent, haddr, hoff]
      return
    if w.isConstOf ``Arm64.MemWidth.H16 then
      let some (atom, base, dq, bs, off, haddr, hbnd) ← findSliceCell addrIdx 2 false
        | throwError "ir_step_slice: no in-bounds `ptsTo` slice cell found for {targetAddr} (width 2)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let thmName :=
        if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.false then
          ``VDec.IR.wpOps_load16_u32_slice_off
        else if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.true then
          ``VDec.IR.wpOps_load16_u64_slice_off
        else if signed.isConstOf ``Bool.true && out64.isConstOf ``Bool.false then
          ``VDec.IR.wpOps_load16_s32_slice_off
        else
          ``VDec.IR.wpOps_load16_s64_slice_off
      finishWithPartial <| mkAppN (mkConst thmName)
        #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, off, k, hent, haddr, hbnd]
      return
    if w.isConstOf ``Arm64.MemWidth.W32 then
      let some (atom, base, dq, bs, off, haddr, hbnd) ← findSliceCell addrIdx 4 false
        | throwError "ir_step_slice: no in-bounds `ptsTo` slice cell found for {targetAddr} (width 4)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      if out64.isConstOf ``Bool.false then
        finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_load32_u32_slice_off)
          #[callees, ab, signed, addrIdx, rest, env, P, frameR, base, dq, bs, off, k,
            hent, haddr, hbnd]
        return
      else if signed.isConstOf ``Bool.false then
        finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_load32_u64_slice_off)
          #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, off, k, hent, haddr, hbnd]
        return
      else
        finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_load32_s64_slice_off)
          #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, off, k, hent, haddr, hbnd]
        return
    if w.isConstOf ``Arm64.MemWidth.X64 then
      let some (atom, base, dq, bs, off, haddr, hbnd) ← findSliceCell addrIdx 8 false
        | throwError "ir_step_slice: no in-bounds `ptsTo` slice cell found for {targetAddr} (width 8)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let thmName :=
        if out64.isConstOf ``Bool.true then ``VDec.IR.wpOps_load64_slice_off
        else ``VDec.IR.wpOps_load64_32_slice_off
      finishWithPartial <| mkAppN (mkConst thmName)
        #[callees, ab, signed, addrIdx, rest, env, P, frameR, base, dq, bs, off, k,
          hent, haddr, hbnd]
      return
    throwError "ir_step_slice: unsupported load width {w}"
  -- Case 2: `.loadPair64 addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 then
    let addrIdx := op.getArg! 0
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let targetAddr ← ergReduceValProj rawAddr
    let some (atom, base, dq, bs, off, haddr, hbnd) ← findSliceCell addrIdx 16 false
      | throwError "ir_step_slice: no in-bounds `ptsTo` slice cell found for {targetAddr} (width 16)"
    let (frameR, hent) ← ergPullSingleAtomEnt P atom
    finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_loadPair64_slice_off)
      #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, off, k, hent, haddr, hbnd]
    return
  -- Case 3: `.store w addrIdx valIdx`
  if op.isAppOfArity ``VDec.IR.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations
    let addrIdx := op.getArg! 1
    let valIdx := op.getArg! 2
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let targetAddr ← ergReduceValProj rawAddr
    if w.isConstOf ``Arm64.MemWidth.B8 then
      let some (atom, base, _, bs, off, haddr, hoff) ← findSliceCell addrIdx 1 true
        | throwError "ir_step_slice: no in-bounds `.full` `ptsTo` slice cell found for {targetAddr} (width 1)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let (valB, hval) ← ergExtractEnvValWithEq env valIdx ``VDec.IR.Val.as32 (truncTo? := some 8)
      finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_store8_byte_val)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, base, bs, off, valB, k,
          hent, haddr, hval, hoff]
      return
    if w.isConstOf ``Arm64.MemWidth.H16 then
      let some (atom, base, _, bs, off, haddr, hbnd) ← findSliceCell addrIdx 2 true
        | throwError "ir_step_slice: no in-bounds `.full` `ptsTo` slice cell found for {targetAddr} (width 2)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let (val16, hval) ← ergExtractEnvValWithEq env valIdx ``VDec.IR.Val.as32 (truncTo? := some 16)
      finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_store16_slice_off)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, base, bs, off, val16, k,
          hent, haddr, hval, hbnd]
      return
    if w.isConstOf ``Arm64.MemWidth.W32 then
      let some (atom, base, _, bs, off, haddr, hbnd) ← findSliceCell addrIdx 4 true
        | throwError "ir_step_slice: no in-bounds `.full` `ptsTo` slice cell found for {targetAddr} (width 4)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let (val32, hval) ← ergExtractEnvValWithEq env valIdx ``VDec.IR.Val.as32
      finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_store32_slice_off)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, base, bs, off, val32, k,
          hent, haddr, hval, hbnd]
      return
    if w.isConstOf ``Arm64.MemWidth.X64 then
      let some (atom, base, _, bs, off, haddr, hbnd) ← findSliceCell addrIdx 8 true
        | throwError "ir_step_slice: no in-bounds `.full` `ptsTo` slice cell found for {targetAddr} (width 8)"
      let (frameR, hent) ← ergPullSingleAtomEnt P atom
      let (val64, hval) ← ergExtractEnvValWithEq env valIdx ``VDec.IR.Val.as64
      finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_store64_slice_off)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, base, bs, off, val64, k,
          hent, haddr, hval, hbnd]
      return
    throwError "ir_step_slice: unsupported store width {w}"
  -- Case 4: `.storePair64 addrIdx v1Idx v2Idx`
  if op.isAppOfArity ``VDec.IR.Op.storePair64 3 then
    let addrIdx := op.getArg! 0
    let v1Idx := op.getArg! 1
    let v2Idx := op.getArg! 2
    let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx)
    let targetAddr ← ergReduceValProj rawAddr
    let some (atom, base, _, bs, off, haddr, hbnd) ← findSliceCell addrIdx 16 true
      | throwError "ir_step_slice: no in-bounds `.full` `ptsTo` slice cell found for {targetAddr} (width 16)"
    let (frameR, hent) ← ergPullSingleAtomEnt P atom
    let (v1, hv1) ← ergExtractEnvValWithEq env v1Idx ``VDec.IR.Val.as64
    let (v2, hv2) ← ergExtractEnvValWithEq env v2Idx ``VDec.IR.Val.as64
    finishWithPartial <| mkAppN (mkConst ``VDec.IR.wpOps_storePair64_slice_off)
      #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, base, bs, off, v1, v2, k,
        hent, haddr, hv1, hv2, hbnd]
    return
  throwError "ir_step_slice: head operation {op} is not a supported slice load/store"

/-- Reduce `wpOps ... [] ... (.switch ...)` into `wpSwitch` if needed, and verify the goal is
    a `wpSwitch` judgment. -/
private def ensureWpSwitchGoal : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if tgt0.isAppOfArity ``VDec.IR.wpSwitch 5 then
    return
  if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then
    let saved ← Tactic.saveState
    try
      evalTactic (← `(tactic| (
        apply VDec.IR.wpOps_nil_switch_intro
        try dsimp only [VDec.IR.envGet, VDec.IR.Val.as64])))
      let tgt1 := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
      if tgt1.isAppOfArity ``VDec.IR.wpSwitch 5 then
        return
      saved.restore
    catch _ =>
      saved.restore
  if tgt0.isAppOfArity ``VDec.IR.wpTerm 9 then
    let saved ← Tactic.saveState
    try
      evalTactic (← `(tactic| (
        rw [VDec.IR.wpTerm_switch]
        try dsimp only [VDec.IR.envGet, VDec.IR.Val.as64])))
      let tgt1 := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
      if tgt1.isAppOfArity ``VDec.IR.wpSwitch 5 then
        return
      saved.restore
    catch _ =>
      saved.restore
  let tgtW := (← whnfR tgt0).cleanupAnnotations
  if tgtW.isAppOfArity ``VDec.IR.wpSwitch 5 then
    return
  throwError "ir_switch: goal is not a `wpSwitch` or `wpOps [] (.switch ...)` judgment"

/-- Try to prove `False` from the current local context to prune a dead switch arm. -/
private def ergTryCloseFalse : TacticM Bool := do
  let mvarId ← getMainGoal
  let saved ← Tactic.saveState
  try
    let savedGoals ← getGoals
    setGoals [mvarId]
    evalTactic (← `(tactic|
      (exfalso; first | contradiction | omega | bv_omega | decide | ir_bv_solve)))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Recursively split `wpSwitch` into one clean subgoal per live arm, pruning dead arms and
    bundling surviving default non-equalities into `hypName : scrut ≠ k1 ∧ ...`. -/
private partial def irSwitchSplitRec (mvarId : MVarId) (accNes : Array FVarId)
    (hypName : Name := `hsw) : TacticM (List MVarId) := do
  mvarId.withContext do
    let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpSwitch 5 then pure tgt0 else whnfR tgt0
    let tgt := tgt.cleanupAnnotations
    if !tgt.isAppOfArity ``VDec.IR.wpSwitch 5 then
      return [mvarId]
    let cases0 := (tgt.getArg! 4).cleanupAnnotations
    let cases ← if cases0.isAppOfArity ``List.cons 3 || cases0.isAppOfArity ``List.nil 1 then
      pure cases0
    else
      whnf cases0
    let cases := cases.cleanupAnnotations
    if cases.isAppOfArity ``List.nil 1 then
      -- Default (`False`) leaf: try pruning first; otherwise bundle accumulated `hne`s into `hypName`.
      setGoals [mvarId]
      evalTactic (← `(tactic| dsimp only [VDec.IR.wpSwitch]))
      let g ← getMainGoal
      let saved ← Tactic.saveState
      try
        setGoals [g]
        evalTactic (← `(tactic| first | contradiction | omega | bv_omega | decide | ir_bv_solve | simp_all))
        if (← getGoals).isEmpty then
          return []
        saved.restore
      catch _ =>
        saved.restore
      if accNes.isEmpty then
        return [g]
      -- Bundle `accNes` into a single conjunction `hypName : scrut ≠ k1 ∧ ...`
      let g' ← g.withContext do
        let mut conjPrf : Expr := mkFVar accNes.back!
        for i in [1:accNes.size] do
          let fv := accNes[accNes.size - 1 - i]!
          conjPrf ← mkAppM ``And.intro #[mkFVar fv, conjPrf]
        let conjTy ← inferType conjPrf
        let (_, g1) ← (← g.assert hypName conjTy conjPrf).intro1P
        let mut gCur := g1
        for fv in accNes do
          try
            gCur ← gCur.clear fv
          catch _ => pure ()
        return gCur
      return [g']
    if cases.isAppOfArity ``List.cons 3 then
      setGoals [mvarId]
      evalTactic (← `(tactic| apply VDec.IR.wpSwitch_cons_intro))
      let subgoals ← getGoals
      match subgoals with
      | [gArm, gRest] =>
        let liveArm ← do
          let (_, gArm') ← gArm.intro hypName
          setGoals [gArm']
          evalTactic (← `(tactic| try dsimp only [VDec.IR.envGetList, VDec.IR.envGet]))
          let gArm'' ← getMainGoal
          if ← (do setGoals [gArm'']; ergTryCloseFalse) then
            pure []
          else
            pure [gArm'']
        let (hneFv, gRest') ← gRest.intro1
        let liveRest ← irSwitchSplitRec gRest' (accNes.push hneFv) hypName
        return liveArm ++ liveRest
      | _ => return subgoals
    return [mvarId]

/-- Select a single `wpSwitch` arm matching `key` (or `h?`), proving `scrut ≠ earlier_keys`
    automatically. -/
private partial def irSwitchSelectRec (mvarId : MVarId) (targetKey? : Option Expr)
    (eqHyp? : Option FVarId) : TacticM Unit := do
  mvarId.withContext do
    let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpSwitch 5 then pure tgt0 else whnfR tgt0
    let tgt := tgt.cleanupAnnotations
    if !tgt.isAppOfArity ``VDec.IR.wpSwitch 5 then
      throwError "ir_switch: expected a `wpSwitch` goal"
    let scrut := tgt.getArg! 2
    let cases0 := (tgt.getArg! 4).cleanupAnnotations
    let cases ← if cases0.isAppOfArity ``List.cons 3 || cases0.isAppOfArity ``List.nil 1 then
      pure cases0
    else
      whnf cases0
    let cases := cases.cleanupAnnotations
    if cases.isAppOfArity ``List.nil 1 then
      throwError "ir_switch: no switch arm matched scrutinee {scrut}"
    if !cases.isAppOfArity ``List.cons 3 then
      throwError "ir_switch: switch case list is not a concrete list"
    let head := (cases.getArg! 1).cleanupAnnotations
    let headW ← if head.isAppOfArity ``Prod.mk 4 then pure head else whnf head
    if !headW.isAppOfArity ``Prod.mk 4 then
      throwError "ir_switch: switch arm entry is not a pair"
    let armKey := (headW.getArg! 2).cleanupAnnotations
    -- Check whether this arm matches
    let keyEqTy ← mkEq scrut armKey
    let isMatch ← do
      match targetKey? with
      | some tk =>
        if ← withReducible (isDefEq armKey tk) then
          pure true
        else
          let kEq ← mkEq tk armKey
          let prf? ← ergTrySolveProp kEq (evalTactic (← `(tactic| first | rfl | decide | bv_omega | omega)))
          pure prf?.isSome
      | none =>
        let prf? ← ergTrySolveProp keyEqTy do
          match eqHyp? with
          | some fv =>
            let hId := mkIdent (← fv.getUserName)
            evalTactic (← `(tactic|
              first | exact $hId | exact ($hId).symm | (try simp only [$hId:ident]; first | rfl | decide | bv_omega | omega)
                    | bv_omega | omega | decide | ir_bv_solve))
          | none =>
            evalTactic (← `(tactic| first | rfl | assumption | bv_omega | omega | decide | ir_bv_solve))
        pure prf?.isSome
    if isMatch then
      let eqPrf? ← ergTrySolveProp keyEqTy do
        match eqHyp? with
        | some fv =>
          let hId := mkIdent (← fv.getUserName)
          evalTactic (← `(tactic|
            first | exact $hId | exact ($hId).symm | (try simp only [$hId:ident]; first | rfl | decide | bv_omega | omega)
                  | bv_omega | omega | decide | ir_bv_solve))
        | none =>
          evalTactic (← `(tactic| first | rfl | assumption | bv_omega | omega | decide | ir_bv_solve))
      let some eqPrf := eqPrf?
        | throwError "ir_switch: matched arm {armKey}, but could not prove {scrut} = {armKey}"
      setGoals [mvarId]
      evalTactic (← `(tactic| refine VDec.IR.wpSwitch_select_head ?_ ?_))
      let gArm ← match ← getGoals with
        | [gEq, gBody] =>
          gEq.assign eqPrf
          pure gBody
        | _ => throwError "ir_switch: unexpected subgoals from `wpSwitch_select_head`"
      setGoals [gArm]
      evalTactic (← `(tactic| try dsimp only [VDec.IR.envGetList, VDec.IR.envGet]))
      return
    else
      let neTy ← mkAppM ``Ne #[scrut, armKey]
      let nePrf? ← ergTrySolveProp neTy do
        match eqHyp? with
        | some fv =>
          let hId := mkIdent (← fv.getUserName)
          evalTactic (← `(tactic|
            first | (rw [$hId:ident]; decide) | (rw [← $hId:ident]; decide)
                  | (try simp only [$hId:ident]; first | decide | bv_omega | omega)
                  | decide | bv_omega | omega | ir_bv_solve))
        | none =>
          evalTactic (← `(tactic| first | decide | bv_omega | omega | ir_bv_solve))
      let some nePrf := nePrf?
        | throwError "ir_switch: could not skip arm {armKey} (unable to prove {scrut} ≠ {armKey})"
      setGoals [mvarId]
      evalTactic (← `(tactic| refine VDec.IR.wpSwitch_skip_head ?_ ?_))
      match ← getGoals with
      | [gNe, gRest] =>
        gNe.assign nePrf
        irSwitchSelectRec gRest targetKey? eqHyp?
      | _ => throwError "ir_switch: unexpected subgoals from `wpSwitch_skip_head`"

/-- Normalize `abiCallPost*`, `abiCallPostSret*`, `abiCallSpec*`, `regsOfArgs*`, and
    `allocasUninit` in the current goal without requiring a direct import of `AbiBridge`. -/
private def irRetAbiSimpCore : TacticM Unit := do
  let mvarId ← getMainGoal
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.allocasUninit,
      `VDec.Lift.abiCallSpec, `VDec.Lift.abiCallSpecSret, `VDec.Lift.abiCallSpecAddr,
      `VDec.Lift.abiCallSpecAddrSret,
      `VDec.Lift.abiCallPost, `VDec.Lift.abiCallPostSret] do
    if env.contains decl then
      thms ← thms.addDeclToUnfold decl
  for lem in #[
      `VDec.Lift.abiCallPost_0, `VDec.Lift.abiCallPost_1, `VDec.Lift.abiCallPost_2,
      `VDec.Lift.abiCallPostSret_0, `VDec.Lift.abiCallPostSret_1, `VDec.Lift.abiCallPostSret_2,
      `VDec.Lift.abiCallPostAddr_0_0, `VDec.Lift.abiCallPostAddr_0_1, `VDec.Lift.abiCallPostAddr_0_2,
      `VDec.Lift.abiCallPostAddr_1_0, `VDec.Lift.abiCallPostAddr_1_1, `VDec.Lift.abiCallPostAddr_1_2,
      `VDec.Lift.abiCallPostAddr_2_0, `VDec.Lift.abiCallPostAddr_2_1, `VDec.Lift.abiCallPostAddr_2_2,
      `VDec.Lift.abiCallPostAddr_3_0, `VDec.Lift.abiCallPostAddr_3_1, `VDec.Lift.abiCallPostAddr_3_2,
      `VDec.Lift.abiCallPostAddr_4_0, `VDec.Lift.abiCallPostAddr_4_1, `VDec.Lift.abiCallPostAddr_4_2,
      `VDec.Lift.abiCallPostAddrSret_0_0, `VDec.Lift.abiCallPostAddrSret_0_1, `VDec.Lift.abiCallPostAddrSret_0_2,
      `VDec.Lift.abiCallPostAddrSret_1_0, `VDec.Lift.abiCallPostAddrSret_1_1, `VDec.Lift.abiCallPostAddrSret_1_2,
      `VDec.Lift.abiCallPostAddrSret_2_0, `VDec.Lift.abiCallPostAddrSret_2_1, `VDec.Lift.abiCallPostAddrSret_2_2,
      `VDec.Lift.abiCallPostAddrSret_3_0, `VDec.Lift.abiCallPostAddrSret_3_1, `VDec.Lift.abiCallPostAddrSret_3_2,
      `VDec.Lift.abiCallPostAddrSret_4_0, `VDec.Lift.abiCallPostAddrSret_4_1, `VDec.Lift.abiCallPostAddrSret_4_2,
      `VDec.Lift.regsOfArgs_0, `VDec.Lift.regsOfArgs_1, `VDec.Lift.regsOfArgs_2,
      `VDec.Lift.regsOfArgs_3, `VDec.Lift.regsOfArgs_4, `VDec.Lift.regsOfArgs_5,
      `VDec.Lift.regsOfArgs_6, `VDec.Lift.regsOfArgs_7, `VDec.Lift.regsOfArgs_8,
      `VDec.Lift.regsOfArgsSret_0, `VDec.Lift.regsOfArgsSret_1, `VDec.Lift.regsOfArgsSret_2,
      `VDec.Lift.regsOfArgsSret_3, `VDec.Lift.regsOfArgsSret_4, `VDec.Lift.regsOfArgsSret_5,
      `VDec.Lift.regsOfArgsSret_6, `VDec.Lift.regsOfArgsSret_7, `VDec.Lift.regsOfArgsSret_8,
      ``AtomSep.sepConj_emp, ``AtomSep.emp_sepConj] do
    if env.contains lem then
      thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r?, _) ← simpTarget mvarId ctx #[]
  match r? with
  | none => setGoals []
  | some g => setGoals [g]

end

/-! ## 6. Public Tactic Syntax (`ir_step_slice`, `ir_steps_slice`, `ir_switch`, `ir_loop`, `ir_ret_auto`) -/

/-- Step one scalar/pair load or store directly against an enclosing `ptsTo base dq bs` slice
    atom in `P`, inferring `off : Nat` and proving `addr = base + off` and bounds automatically. -/
syntax (name := irStepSliceTac) "ir_step_slice" : tactic

meta section
open Lean Elab Tactic
@[tactic irStepSliceTac]
def evalIrStepSlice : Tactic := fun _ => withMainContext do
  stepSliceCore
end

/-- Repeatedly step `.pure` ops, scalar/vector memory ops (`ir_step_mem`), and `ptsTo` byte-slice
    loads/stores (`ir_step_slice`), reducing a trailing `wpOps []` to its block terminator. -/
macro "ir_steps_slice" : tactic =>
  `(tactic| (
    try dsimp only [wpBlock, List.reverse, List.reverseAux, List.append]
    try ir_unfold_block_proj
    repeat (first | ir_step_mem | ir_step_slice)
    try (
      (first
        | apply wpOps_nil_jump_intro
        | apply wpOps_nil_condBr_intro
        | apply wpOps_nil_ret_intro
        | apply wpOps_nil_switch_intro
        | apply wpOps.nil)
      try dsimp only [evalPureOp, evalCond, envGet, envGetList,
        Val.as64, Val.as32, Val.as128, Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

/-- Split a `wpSwitch` (or `wpOps [] (.switch ...)`) goal into one subgoal per live arm with
    `hsw : scrut = key`, automatically pruning contradictory arms. -/
syntax (name := irSwitchSplitTac) "ir_switch" : tactic

/-- Select the matching arm of a `wpSwitch` (or `wpOps [] (.switch ...)`) goal using hypothesis `h`. -/
syntax (name := irSwitchAtTac) "ir_switch" "at" ident : tactic

/-- Select the arm of a `wpSwitch` (or `wpOps [] (.switch ...)`) goal whose key equals `key`. -/
syntax (name := irSwitchKeyTac) "ir_switch" ppSpace colGt term : tactic

meta section
open Lean Meta Elab Tactic

@[tactic irSwitchSplitTac]
def evalIrSwitchSplit : Tactic := fun _ => withMainContext do
  ensureWpSwitchGoal
  let mvarId ← getMainGoal
  let live ← irSwitchSplitRec mvarId #[]
  setGoals live

@[tactic irSwitchAtTac]
def evalIrSwitchAt : Tactic := fun stx => withMainContext do
  ensureWpSwitchGoal
  let hName := stx[2].getId
  let some ldecl := (← getLCtx).findFromUserName? hName
    | throwError "ir_switch: unknown hypothesis `{hName}`"
  irSwitchSelectRec (← getMainGoal) none (some ldecl.fvarId)

@[tactic irSwitchKeyTac]
def evalIrSwitchKey : Tactic := fun stx => withMainContext do
  ensureWpSwitchGoal
  if stx[1].isIdent then
    let nm := stx[1].getId
    match (← getLCtx).findFromUserName? nm with
    | some ldecl =>
      let hTy := (← whnfR (← instantiateMVars ldecl.type)).cleanupAnnotations
      if hTy.isAppOfArity ``Eq 3 then
        irSwitchSelectRec (← getMainGoal) none (some ldecl.fvarId)
        return
    | none =>
      let live ← irSwitchSplitRec (← getMainGoal) #[] nm
      setGoals live
      return
  let keyExpr ← elabTerm stx[1] (some ergBv64Ty)
  irSwitchSelectRec (← getMainGoal) (some keyExpr) none

end

/-- Internal helper tactic reducing `abiCallPost*` / `allocasUninit` for `ir_ret_auto`. -/
syntax (name := irRetAbiSimpTac) "ir_ret_abi_simp" : tactic

meta section
open Lean Elab Tactic
@[tactic irRetAbiSimpTac]
def evalIrRetAbiSimp : Tactic := fun _ => withMainContext do
  irRetAbiSimpCore
end

/-- Measure-based (`Nat`) strong-induction loop combinator over `IRReaches.nat_loop`,
    accepting `(measure := m) (args := a) (inv := inv) s0 [with s ih]` without reserving
    `measure`, `args`, or `inv` as parser keywords. -/
syntax (name := irLoopTac) "ir_loop" "(" ident ":=" term ")" "(" ident ":=" term ")"
    "(" ident ":=" term ")" term ("with" ident ident)? : tactic

macro_rules
  | `(tactic| ir_loop ($k1:ident := $v1:term) ($k2:ident := $v2:term) ($k3:ident := $v3:term)
        $s0:term $[with $s?:ident $ih?:ident]?) => do
    let mut mT? : Option (Lean.TSyntax `term) := none
    let mut aT? : Option (Lean.TSyntax `term) := none
    let mut invT? : Option (Lean.TSyntax `term) := none
    for (k, v) in #[(k1, v1), (k2, v2), (k3, v3)] do
      match k.getId with
      | `measure => mT? := some v
      | `args => aT? := some v
      | `inv => invT? := some v
      | other =>
        Lean.Macro.throwErrorAt k
          s!"ir_loop: unknown named argument `{other}`; expected `measure`, `args`, or `inv`"
    let some mT := mT?
      | Lean.Macro.throwError "ir_loop: missing `(measure := ...)` argument"
    let some aT := aT?
      | Lean.Macro.throwError "ir_loop: missing `(args := ...)` argument"
    let some invT := invT?
      | Lean.Macro.throwError "ir_loop: missing `(inv := ...)` argument"
    let sId := s?.getD (Lean.mkIdent `s)
    let ihId := ih?.getD (Lean.mkIdent `ih)
    `(tactic| (
      first
        | (refine VDec.IR.IRReaches.nat_loop ($mT) ($aT) ($invT) ?_ ($s0); intro $sId:ident $ihId:ident)
        | (refine VDec.IR.IRReaches.conseq (P' := ($invT) ($s0)) (by
             try dsimp only
             first
               | sep_frame
               | (refine VDec.IR.sepPure_intro
                    (by first | rfl | assumption | omega | bv_omega | decide) ?_
                  sep_frame))
            (VDec.IR.IRReaches.nat_loop ($mT) ($aT) ($invT) ?_ ($s0)); intro $sId:ident $ihId:ident)))

/-- Step any trailing pure/memory/slice ops on a return block, unfold `abiCallPost*` and
    `allocasUninit` if present, introduce `|==>` via `bupd_intro` if present, and close via
    `ir_ret` (`sep_frame`). -/
macro "ir_ret_auto" : tactic =>
  `(tactic| (
    try ir_steps_slice
    try ir_ret_abi_simp
    try refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _)
    first
      | (ir_ret; all_goals (try first | rfl | assumption | omega | bv_omega | ir_bv_solve))
      | (refine VDec.IR.sepPure_intro
           (by first | rfl | assumption | omega | bv_omega | ir_bv_solve) ?_
         ir_ret
         all_goals (try first | rfl | assumption | omega | bv_omega | ir_bv_solve))))

end VDec.IR
