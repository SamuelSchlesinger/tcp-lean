/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne

/-!
# Generalized Branch26 Atom Lifting & Parametric `RawVec<T>::grow_one` Templates

1. **Generalized `.call26` / `.jump26` Atom Lifting**: `isBranch26Reloc`,
   `codeAtomRealizesWords_branch26_map`, and `codeAtomLoaded_branch26_map_eq` (supporting both
   `BL` calls and tail-call `B` jumps);
2. **Immediate-Parametric AArch64 Instruction Encoders & Steppers**: `movzWWord`, `cmpXImm12Word`,
   `lslXImmWord`, `wordsToBytes`, kernel-checked `Arm64.decode` theorems, and `Reaches` steppers
   `step_movzW_in_ctx`, `step_cmpXImm12_in_ctx`, `step_lslXImm_in_ctx`;
3. **Parametric Crate-Local `104` B `RawVec<T>::grow_one` Template**: verified once for all valid
   `(elemSize, elemAlign, minCap)` in `crate_grow_one_template_atom_ok`;
4. **Parametric `libstd` `104` B `RawVec<T>::grow_one` Template**: verified once for all valid
   `(elemSize, elemAlign, minCap)` in `std_grow_one_template_atom_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Generalized `.call26` / `.jump26` Atom Lifting -/

/-- Predicate characterizing 26-bit PC-relative branch relocations (`.call26` or `.jump26`). -/
@[expose] def isBranch26Reloc (k : RelocKind) : Prop :=
  k = .call26 ∨ k = .jump26

private theorem relaxableAdrpAddAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
      (dsimp only []; rw [hk]; rfl)

private theorem relaxableGotPairAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
      (dsimp only []; rw [hk]; rfl)

private theorem relaxableTlsIePairAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
      (dsimp only []; rw [hk]; rfl)

private theorem singleRelocRealizesWord_branch26_congr (id1 id2 : AtomId) (pl pl' : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r1 r2 : RelocSite)
    (hbr1 : r1.kind = .call26 ∨ r1.kind = .jump26) (hk : r2.kind = r1.kind)
    (hv1 : pl.veneerAt id1 off = none) (hv2 : pl'.veneerAt id2 off = none)
    (ht : pl.resolveTarget r1.target r1.addend = pl'.resolveTarget r2.target r2.addend)
    (hw : pl.isUndefWeakTarget r1.target = pl'.isUndefWeakTarget r2.target) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl' pc off w0 wElf r2 := by
  unfold singleRelocRealizesWord
  rcases hbr1 with hk1 | hk1 <;> rw [hk, hk1, hv1, hv2, ht, hw]

theorem codeAtomRealizesWords_branch26_map (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite) (base : BitVec 64)
    (hrel_map : b.relocs = a.relocs.map f)
    (hbr : ∀ r ∈ a.relocs, r.kind = .call26 ∨ r.kind = .jump26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧
      (f r).kind = r.kind ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a pl base n off atomRest sliceRest =
        codeAtomRealizesWords b pl' base n off atomRest sliceRest := by
  have hbr_b : ∀ r' ∈ b.relocs, r'.kind = .call26 ∨ r'.kind = .jump26 := by
    rw [hrel_map]; intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    rw [(hf r hr).2.1]
    exact hbr r hr
  have hoff_f : ∀ r ∈ a.relocs, (f r).offset = r.offset := fun r hr => (hf r hr).1
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    cases n with
    | zero =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
      cases hr : relocSiteAt a.relocs off with
      | none => rfl
      | some r =>
        have hmem := List.mem_of_find?_eq_some hr
        obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
        exact singleRelocRealizesWord_branch26_congr a.id b.id pl pl' _ off _ _ r (f r)
          (hbr r hmem) hk2 (hv1 off) (hv2 off) ht hw
    | succ k' =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [relaxableAdrpAddAt_eq_none_of_branch26 a off hbr,
          relaxableAdrpAddAt_eq_none_of_branch26 b off hbr_b,
          relaxableGotPairAt_eq_none_of_branch26 a off hbr,
          relaxableGotPairAt_eq_none_of_branch26 b off hbr_b,
          relaxableTlsIePairAt_eq_none_of_branch26 a off hbr,
          relaxableTlsIePairAt_eq_none_of_branch26 b off hbr_b]
      dsimp only []
      rw [ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4)]
      congr 1
      rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
      cases hr : relocSiteAt a.relocs off with
      | none => rfl
      | some r =>
        have hmem := List.mem_of_find?_eq_some hr
        obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
        exact singleRelocRealizesWord_branch26_congr a.id b.id pl pl' _ off _ _ r (f r)
          (hbr r hmem) hk2 (hv1 off) (hv2 off) ht hw

private theorem list_all_map_congr_tpl {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool) (h : ∀ x ∈ xs, p x = q (f x)) :
    xs.all p = (xs.map f).all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.all_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Generic `.call26` / `.jump26` `CodeAtomLoaded` congruence under `LinkPlacement` remapping:
    any two `CodeAtom`s with identical `align`, `bytes`, base address, and `.call26`/`.jump26`
    relocation targets (with no veneers) yield equal `CodeAtomLoaded` propositions. -/
theorem codeAtomLoaded_branch26_map_eq (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite)
    (halign : a.align = b.align)
    (hbytes : a.bytes = b.bytes)
    (hbase : pl.atomAddr a.id = pl'.atomAddr b.id)
    (hrel_map : b.relocs = a.relocs.map f)
    (hbr : ∀ r ∈ a.relocs, r.kind = .call26 ∨ r.kind = .jump26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧
      (f r).kind = r.kind ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    CodeAtomLoaded a pl = CodeAtomLoaded b pl' := by
  unfold CodeAtomLoaded
  congr 1; funext slice
  rw [hbase]
  congr 2
  unfold codeAtomRealizesSlice
  have hall_eq :
      a.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a.bytes.length)) =
      b.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ b.bytes.length)) := by
    rw [hrel_map, hbytes]
    exact list_all_map_congr_tpl a.relocs f _ _ fun r hr => by rw [(hf r hr).1]
  have hw := codeAtomRealizesWords_branch26_map a b pl pl' f (pl'.atomAddr b.id)
    hrel_map hbr hf hv1 hv2 (b.bytes.length / 4) 0 b.bytes slice
  dsimp only []
  rw [hall_eq, halign, hbytes, hbase, hw]

/-! ## 2. Immediate-Parametric AArch64 Instruction Encoders, Decoders & Steppers -/

/-- Encode `MOVZ Wd, #imm16` (`sf = 0, opc = 10, hw = 0`). -/
@[expose] def movzWWord (rd : BitVec 5) (imm16 : Nat) : BitVec 32 :=
  0x52800000#32 ||| ((BitVec.ofNat 32 (imm16 % 65536)) <<< 5) ||| rd.zeroExtend 32

/-- Encode `CMP Xn, #imm12` (`SUBS XZR, Xn, #imm12`, `sf = 1, op = 1, S = 1, sh = 0`). -/
@[expose] def cmpXImm12Word (rn : BitVec 5) (imm12 : Nat) : BitVec 32 :=
  0xf100001f#32 ||| ((BitVec.ofNat 32 (imm12 % 4096)) <<< 10) ||| (rn.zeroExtend 32 <<< 5)

/-- Encode `LSL Xd, Xn, #shift` (`UBFM Xd, Xn, #(64 - shift), #(63 - shift)`, for `1 ≤ shift ≤ 63`). -/
@[expose] def lslXImmWord (rd rn : BitVec 5) (shift : Nat) : BitVec 32 :=
  0xd3400000#32 |||
    ((BitVec.ofNat 32 (64 - shift)) <<< 16) |||
    ((BitVec.ofNat 32 (63 - shift)) <<< 10) |||
    (rn.zeroExtend 32 <<< 5) |||
    rd.zeroExtend 32

theorem lslXImmWord_x9_x9_1 : lslXImmWord 9#5 9#5 1 = 0xd37ff929#32 := by decide

theorem lslXImmWord_x1_x8_3 : lslXImmWord 1#5 8#5 3 = 0xd37df101#32 := by decide

/-- Convert a list of 32-bit AArch64 instruction words into little-endian bytes. -/
@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

private theorem wordsToBytes_length (ws : List (BitVec 32)) :
    (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Arm64.leBytes32 w ++ wordsToBytes rest).length = 4 * (rest.length + 1)
    rw [List.length_append, ih]
    change 4 + 4 * rest.length = 4 * (rest.length + 1)
    omega

private theorem word32OfBytesLE_wordsToBytes (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    word32OfBytesLE (wordsToBytes ws) (4 * i) = ws[i]'hi := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ wordsToBytes rest) 0 = w
      exact word32OfBytesLE_append_leBytes32_zero w (wordsToBytes rest)
    | succ k =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ wordsToBytes rest) (4 * (k + 1)) =
        rest[k]'(Nat.lt_of_succ_lt_succ hi)
      rw [show 4 * (k + 1) = 4 + 4 * k by omega,
          ← word32OfBytesLE_drop (Arm64.leBytes32 w ++ wordsToBytes rest) 4 (4 * k)]
      have hdrop : (Arm64.leBytes32 w ++ wordsToBytes rest).drop 4 = wordsToBytes rest := by
        simp [Arm64.leBytes32]
      rw [hdrop]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

/-- Extract a single instruction word `ws[i]` at byte offset `4 * i` from a `wordsToBytes`-backed
    `CodeAtomLoaded`. -/
theorem codeAtomLoaded_wordAt_wordsToBytes {atom : CodeAtom} {pl : LinkPlacement}
    {ws : List (BitVec 32)} {i : Nat}
    (halign : atom.align = 4)
    (hbytes : atom.bytes = wordsToBytes ws)
    (hi : i < ws.length)
    (hnone : relocSiteAt atom.relocs (4 * i) = none) :
    CodeAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (4 * i)) (leBytes32 (ws[i]'hi)) := by
  have hlen : 4 * i + 4 ≤ atom.bytes.length := by
    rw [hbytes, wordsToBytes_length]; omega
  have hw : word32OfBytesLE atom.bytes (4 * i) = ws[i]'hi := by
    rw [hbytes]; exact word32OfBytesLE_wordsToBytes ws i hi
  have hbase := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) (off := 4 * i)
    (by omega) hlen hnone (by rw [halign]; decide)
  rw [hw] at hbase
  exact hbase

/-! ### Bit-Routing Helpers & Kernel-Checked `Arm64.decode` Theorems -/

private theorem and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hM : M' &&& M = M') (hV : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M' = u &&& (M' &&& M) := by rw [hM]
    _ = (u &&& M) &&& M' := by rw [BitVec.and_comm M' M, BitVec.and_assoc]
    _ = V &&& M' := by rw [hu]
    _ = V' := hV

private theorem beq_false_of_and_ne {u M V M' target : BitVec 32}
    (hu : u &&& M = V) (hsub : M' &&& M = M) (hne : target &&& M ≠ V) :
    ((u &&& M') == target) = false := by
  refine beq_false_of_ne fun heq => hne ?_
  rw [← heq, BitVec.and_assoc, hsub, hu]

private theorem beq_false_of_hdr_ne {u M V target : BitVec 32}
    (hu : u &&& M = V) (hne : target &&& M ≠ V) : (u == target) = false :=
  beq_false_of_ne fun heq => hne (heq ▸ hu)

private theorem getLsbD_of_mask {u M V : BitVec 32} {i : Nat}
    (hu : u &&& M = V) (hm : M.getLsbD i = true) :
    u.getLsbD i = V.getLsbD i := by
  have h := congrArg (fun x => x.getLsbD i) hu
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at h
  exact h

private theorem extractLsb'_of_mask {u M V : BitVec 32} {lo len : Nat}
    (hu : u &&& M = V) (hm : M.extractLsb' lo len = BitVec.allOnes len) :
    u.extractLsb' lo len = V.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmi : M.getLsbD (lo + i) = true := by
    have h := congrArg (fun x => x.getLsbD i) hm
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hi, decide_true,
      Bool.true_and] at h
    exact h
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_of_mask hu hmi

private theorem getLsbD_ofNat32_false_ge {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    (BitVec.ofNat 32 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    rfl
  · simp [h32]

private theorem getLsbD_ofNat32_eq {n k i : Nat} (hi : i < k) (hk : k ≤ 32) :
    (BitVec.ofNat 32 n).getLsbD i = (BitVec.ofNat k n).getLsbD i := by
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hi, show i < 32 by omega]

private theorem getLsbD_setWidth32_bv5_false_ge (r : BitVec 5) {i : Nat} (hi : 5 ≤ i) :
    (r.zeroExtend 32).getLsbD i = false := by
  change (BitVec.setWidth 32 r).getLsbD i = false
  rw [BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    unfold BitVec.getLsbD
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) hi))]
    rfl
  · simp [h32]

private theorem getLsbD_setWidth32_bv5_lt (r : BitVec 5) {i : Nat} (hi : i < 5) :
    (r.zeroExtend 32).getLsbD i = r.getLsbD i := by
  change (BitVec.setWidth 32 r).getLsbD i = r.getLsbD i
  rw [BitVec.getLsbD_setWidth]
  simp [show i < 32 by omega]

private theorem movzWWord_and_hdr (rd : BitVec 5) (imm16 : Nat) :
    movzWWord rd imm16 &&& 0xffe00000#32 = 0x52800000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold movzWWord
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h21 : i < 21
  · have hm : (0xffe00000#32).getLsbD i = false :=
      (show ∀ j < 21, (0xffe00000#32).getLsbD j = false by decide) i h21
    have hv : (0x52800000#32).getLsbD i = false :=
      (show ∀ j < 21, (0x52800000#32).getLsbD j = false by decide) i h21
    simp [hm, hv]
  · have himm : (BitVec.ofNat 32 (imm16 % 65536)).getLsbD (i - 5) = false :=
      getLsbD_ofNat32_false_ge (k := 16) (Nat.mod_lt _ (by decide)) (by omega)
    have hrd : (rd.zeroExtend 32).getLsbD i = false :=
      getLsbD_setWidth32_bv5_false_ge rd (by omega)
    have hm : (0xffe00000#32).getLsbD i = true :=
      (show ∀ j < 32, 21 ≤ j → (0xffe00000#32).getLsbD j = true by decide) i hi (by omega)
    simp [show ¬ i < 5 by omega, himm, hrd, hm]

theorem decode_movzWWord (rd : BitVec 5) (imm16 : Nat) (himm : imm16 < 65536) :
    Arm64.decode (movzWWord rd imm16) =
      some (.moveWide .W32 .MOVZ (Reg.fromZRBits rd) (BitVec.ofNat 16 imm16) 0) := by
  have hu := movzWWord_and_hdr rd imm16
  have h1 := beq_false_of_hdr_ne hu (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c := beq_false_of_and_ne hu (M' := 0xfffff01f#32) (target := 0xd503201f#32) rfl (by decide)
  have h2d := beq_false_of_and_ne hu (M' := 0xffff0000#32) (target := 0x00000000#32) rfl (by decide)
  have h2e := beq_false_of_and_ne hu (M' := 0xffffffe0#32) (target := 0xd50b7420#32) rfl (by decide)
  have h3 : (movzWWord rd imm16 &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask hu (M' := 0x1f000000#32) (V' := 0x12000000#32) rfl rfl]; rfl
  have h4 : (movzWWord rd imm16 &&& 0x1f800000#32 == 0x11000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have h5 : (movzWWord rd imm16 &&& 0x1f800000#32 == 0x12000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have h6 : (movzWWord rd imm16 &&& 0x1f800000#32 == 0x12800000#32) = true := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have hsf : (movzWWord rd imm16).getLsbD 31 = false := getLsbD_of_mask hu rfl
  have hopc : (movzWWord rd imm16).extractLsb' 29 2 = 2#2 := extractLsb'_of_mask hu rfl
  have hhw : (movzWWord rd imm16).extractLsb' 21 2 = 0#2 := extractLsb'_of_mask hu rfl
  have hext5 : (movzWWord rd imm16).extractLsb' 5 16 = BitVec.ofNat 16 imm16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold movzWWord; rw [Nat.mod_eq_of_lt himm]
    have hbase := (show ∀ j < 16, (0x52800000#32).getLsbD (5 + j) = false by decide) i hi
    have hrd := getLsbD_setWidth32_bv5_false_ge rd (i := 5 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show ¬ (5 + i < 5) by omega, hbase, hrd, decide_true,
      decide_false, Bool.true_and, Bool.false_or, Bool.or_false, Bool.not_false,
      Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq hi (by decide)
  have hext0 : (movzWWord rd imm16).extractLsb' 0 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold movzWWord
    have hbase := (show ∀ j < 5, (0x52800000#32).getLsbD j = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show i < 32 by omega, hbase, decide_true, Nat.zero_add,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    exact getLsbD_setWidth32_bv5_lt rd hi
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h3, h4, h5, h6, hsf, hopc, hhw, hext5, hext0,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem cmpXImm12Word_and_hdr (rn : BitVec 5) (imm12 : Nat) :
    cmpXImm12Word rn imm12 &&& 0xffc0001f#32 = 0xf100001f#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold cmpXImm12Word
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h5 : i < 5
  · have hm := (show ∀ j < 5, (0xffc0001f#32).getLsbD j = true by decide) i h5
    simp [h5, show i < 10 by omega, hm]
  · by_cases h22 : i < 22
    · have hm := (show ∀ j < 22, 5 ≤ j → (0xffc0001f#32).getLsbD j = false by decide) i h22 (by omega)
      have hv := (show ∀ j < 22, 5 ≤ j → (0xf100001f#32).getLsbD j = false by decide) i h22 (by omega)
      simp [hm, hv]
    · have himm := getLsbD_ofNat32_false_ge (n := imm12 % 4096) (k := 12) (i := i - 10)
        (Nat.mod_lt _ (by decide)) (by omega)
      have hrn := getLsbD_setWidth32_bv5_false_ge rn (i := i - 5) (by omega)
      have hm := (show ∀ j < 32, 22 ≤ j → (0xffc0001f#32).getLsbD j = true by decide) i hi (by omega)
      simp [h5, show ¬ i < 10 by omega, himm, hrn, hm]

theorem decode_cmpXImm12Word (rn : BitVec 5) (imm12 : Nat) (himm : imm12 < 4096) :
    Arm64.decode (cmpXImm12Word rn imm12) =
      some (.addSubImm .W64 .SUBS .xzr (Reg.fromSPBits rn) (BitVec.ofNat 12 imm12) false) := by
  have hu := cmpXImm12Word_and_hdr rn imm12
  have huTop : cmpXImm12Word rn imm12 &&& 0xffc00000#32 = 0xf1000000#32 :=
    and_submask hu rfl rfl
  have h1 := beq_false_of_hdr_ne huTop (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne huTop (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne huTop (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c := beq_false_of_and_ne huTop (M' := 0xfffff01f#32) (target := 0xd503201f#32) rfl (by decide)
  have h2d := beq_false_of_and_ne huTop (M' := 0xffff0000#32) (target := 0x00000000#32) rfl (by decide)
  have h2e := beq_false_of_and_ne huTop (M' := 0xffffffe0#32) (target := 0xd50b7420#32) rfl (by decide)
  have h3 : (cmpXImm12Word rn imm12 &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask huTop (M' := 0x1f000000#32) (V' := 0x11000000#32) rfl rfl]; rfl
  have h4 : (cmpXImm12Word rn imm12 &&& 0x1f800000#32 == 0x11000000#32) = true := by
    rw [and_submask huTop (M' := 0x1f800000#32) (V' := 0x11000000#32) rfl rfl]; rfl
  have hsf : (cmpXImm12Word rn imm12).getLsbD 31 = true := getLsbD_of_mask hu rfl
  have hb30 : (cmpXImm12Word rn imm12).getLsbD 30 = true := getLsbD_of_mask hu rfl
  have hb29 : (cmpXImm12Word rn imm12).getLsbD 29 = true := getLsbD_of_mask hu rfl
  have hsh : (cmpXImm12Word rn imm12).getLsbD 22 = false := getLsbD_of_mask hu rfl
  have hrd : (cmpXImm12Word rn imm12).extractLsb' 0 5 = 31#5 := extractLsb'_of_mask hu rfl
  have hext10 : (cmpXImm12Word rn imm12).extractLsb' 10 12 = BitVec.ofNat 12 imm12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold cmpXImm12Word; rw [Nat.mod_eq_of_lt himm]
    have hbase := (show ∀ j < 12, (0xf100001f#32).getLsbD (10 + j) = false by decide) i hi
    have hrn := getLsbD_setWidth32_bv5_false_ge rn (i := 10 + i - 5) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 10 + i < 32 by omega, show ¬ (10 + i < 10) by omega, show ¬ (10 + i < 5) by omega,
      hbase, hrn, decide_true, decide_false, Bool.true_and, Bool.false_or, Bool.or_false,
      Bool.not_false, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq hi (by decide)
  have hext5 : (cmpXImm12Word rn imm12).extractLsb' 5 5 = rn := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold cmpXImm12Word
    have hbase := (show ∀ j < 5, (0xf100001f#32).getLsbD (5 + j) = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show 5 + i < 10 by omega, show ¬ (5 + i < 5) by omega,
      hbase, decide_true, decide_false, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.false_or, Nat.add_sub_cancel_left]
    exact getLsbD_setWidth32_bv5_lt rn hi
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h3, h4, hsf, hb30, hb29, hsh, hrd, hext10, hext5,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem lslXImmWord_and_hdr (rd rn : BitVec 5) (shift : Nat)
    (hlo : 1 ≤ shift) (hhi : shift < 64) :
    lslXImmWord rd rn shift &&& 0xffc00000#32 = 0xd3400000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold lslXImmWord
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h22 : i < 22
  · have hm := (show ∀ j < 22, (0xffc00000#32).getLsbD j = false by decide) i h22
    have hv := (show ∀ j < 22, (0xd3400000#32).getLsbD j = false by decide) i h22
    simp [hm, hv]
  · have ha := getLsbD_ofNat32_false_ge (n := 64 - shift) (k := 6) (i := i - 16) (by omega) (by omega)
    have hb := getLsbD_ofNat32_false_ge (n := 63 - shift) (k := 6) (i := i - 10) (by omega) (by omega)
    have hrn := getLsbD_setWidth32_bv5_false_ge rn (i := i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge rd (i := i) (by omega)
    have hm := (show ∀ j < 32, 22 ≤ j → (0xffc00000#32).getLsbD j = true by decide) i hi (by omega)
    simp [show ¬ i < 16 by omega, show ¬ i < 10 by omega, show ¬ i < 5 by omega, ha, hb, hrn, hrd, hm]

theorem decode_lslXImmWord (rd rn : BitVec 5) (shift : Nat) (hlo : 1 ≤ shift) (hhi : shift < 64) :
    Arm64.decode (lslXImmWord rd rn shift) =
      some (.bitfield .W64 .UBFM (Reg.fromZRBits rd) (Reg.fromZRBits rn) (64 - shift) (63 - shift)) := by
  have hu := lslXImmWord_and_hdr rd rn shift hlo hhi
  have h1 := beq_false_of_hdr_ne hu (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c := beq_false_of_and_ne hu (M' := 0xfffff01f#32) (target := 0xd503201f#32) rfl (by decide)
  have h2d := beq_false_of_and_ne hu (M' := 0xffff0000#32) (target := 0x00000000#32) rfl (by decide)
  have h2e := beq_false_of_and_ne hu (M' := 0xffffffe0#32) (target := 0xd50b7420#32) rfl (by decide)
  have h3 : (lslXImmWord rd rn shift &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask hu (M' := 0x1f000000#32) (V' := 0x13000000#32) rfl rfl]; rfl
  have h4 : (lslXImmWord rd rn shift &&& 0x1f800000#32 == 0x11000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x13000000#32) rfl rfl]; rfl
  have h5 : (lslXImmWord rd rn shift &&& 0x1f800000#32 == 0x12000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x13000000#32) rfl rfl]; rfl
  have h6 : (lslXImmWord rd rn shift &&& 0x1f800000#32 == 0x12800000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x13000000#32) rfl rfl]; rfl
  have h7 : (lslXImmWord rd rn shift &&& 0x1f800000#32 == 0x13000000#32) = true := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x13000000#32) rfl rfl]; rfl
  have hsf : (lslXImmWord rd rn shift).getLsbD 31 = true := getLsbD_of_mask hu rfl
  have hnbit : (lslXImmWord rd rn shift).getLsbD 22 = true := getLsbD_of_mask hu rfl
  have hopc : (lslXImmWord rd rn shift).extractLsb' 29 2 = 2#2 := extractLsb'_of_mask hu rfl
  have hext16 : (lslXImmWord rd rn shift).extractLsb' 16 6 = BitVec.ofNat 6 (64 - shift) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold lslXImmWord
    have hbase := (show ∀ j < 6, (0xd3400000#32).getLsbD (16 + j) = false by decide) i hi
    have hb := getLsbD_ofNat32_false_ge (n := 63 - shift) (k := 6) (i := 16 + i - 10) (by omega) (by omega)
    have hrn := getLsbD_setWidth32_bv5_false_ge rn (i := 16 + i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge rd (i := 16 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show ¬ (16 + i < 10) by omega,
      show ¬ (16 + i < 5) by omega, hbase, hb, hrn, hrd, decide_true, decide_false,
      Bool.true_and, Bool.false_or, Bool.or_false, Bool.not_false, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq hi (by decide)
  have hext10 : (lslXImmWord rd rn shift).extractLsb' 10 6 = BitVec.ofNat 6 (63 - shift) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold lslXImmWord
    have hbase := (show ∀ j < 6, (0xd3400000#32).getLsbD (10 + j) = false by decide) i hi
    have hrn := getLsbD_setWidth32_bv5_false_ge rn (i := 10 + i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge rd (i := 10 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 10 + i < 32 by omega, show 10 + i < 16 by omega, show ¬ (10 + i < 10) by omega,
      show ¬ (10 + i < 5) by omega, hbase, hrn, hrd, decide_true, decide_false,
      Bool.true_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq hi (by decide)
  have hext5 : (lslXImmWord rd rn shift).extractLsb' 5 5 = rn := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold lslXImmWord
    have hbase := (show ∀ j < 5, (0xd3400000#32).getLsbD (5 + j) = false by decide) i hi
    have hrd := getLsbD_setWidth32_bv5_false_ge rd (i := 5 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show 5 + i < 16 by omega, show 5 + i < 10 by omega,
      show ¬ (5 + i < 5) by omega, hbase, hrd, decide_true, decide_false,
      Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or,
      Bool.or_false, Nat.add_sub_cancel_left]
    exact getLsbD_setWidth32_bv5_lt rn hi
  have hext0 : (lslXImmWord rd rn shift).extractLsb' 0 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold lslXImmWord
    have hbase := (show ∀ j < 5, (0xd3400000#32).getLsbD j = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show i < 32 by omega, show i < 16 by omega, show i < 10 by omega, hbase,
      decide_true, Nat.zero_add, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    exact getLsbD_setWidth32_bv5_lt rd hi
  have h16_toNat : (BitVec.ofNat 6 (64 - shift)).toNat = 64 - shift := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h10_toNat : (BitVec.ofNat 6 (63 - shift)).toNat = 63 - shift := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h3, h4, h5, h6, h7, hsf, hnbit, hopc, hext16, hext10,
    hext5, hext0, h16_toNat, h10_toNat, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### Single-Instruction `Reaches` Steppers for Parametric Words -/

/-- Step `MOVZ Wd, #imm16` from persistent code context `ctx` for arbitrary `imm16 < 65536`. -/
theorem step_movzW_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rd : BitVec 5} {imm16 : Nat} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (himm : imm16 < 65536)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (movzWWord rd imm16)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits rd) (BitVec.ofNat 64 imm16)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.moveWide .W32 .MOVZ (Reg.fromZRBits rd) (BitVec.ofNat 16 imm16) 0) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (BitVec.ofNat 64 imm16)) := by
    dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
    have hval : (((BitVec.ofNat 16 imm16).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64 =
        BitVec.ofNat 64 imm16 := by
      apply BitVec.eq_of_toNat_eq
      change (((BitVec.setWidth 64 (BitVec.ofNat 16 imm16) <<< 0).setWidth 32).setWidth 64).toNat =
        (BitVec.ofNat 64 imm16).toNat
      simp only [BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt himm, Nat.mod_eq_of_lt (by omega : imm16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : imm16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : imm16 < 2 ^ 64)]
    rw [hval]
  exact Reaches.step_pure_in_ctx hcode halign (decode_movzWWord rd imm16 himm) heval hcont

/-- Step `CMP Xn, #imm12` (`SUBS XZR, Xn, #imm12`) from persistent code context `ctx` for
    arbitrary `imm12 < 4096`. -/
theorem step_cmpXImm12_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rn : BitVec 5} {imm12 : Nat} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (himm : imm12 < 4096)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (cmpXImm12Word rn imm12)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.setPState (subPState (rb.readReg64 (Reg.fromSPBits rn))
        (BitVec.ofNat 64 imm12))) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.addSubImm .W64 .SUBS .xzr (Reg.fromSPBits rn) (BitVec.ofNat 12 imm12) false) rb =
      some (pc + 4#64,
        rb.setPState (subPState (rb.readReg64 (Reg.fromSPBits rn)) (BitVec.ofNat 64 imm12))) := by
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState]
    have himm64 : (BitVec.ofNat 12 imm12).zeroExtend 64 = BitVec.ofNat 64 imm12 := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (BitVec.ofNat 12 imm12)).toNat = (BitVec.ofNat 64 imm12).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt himm, Nat.mod_eq_of_lt (by omega : imm12 < 2 ^ 64)]
    have hwr : ∀ v, rb.writeReg .W64 .xzr v = rb := fun _ => rfl
    have hrd : rb.readReg .W64 (Reg.fromSPBits rn) = rb.readReg64 (Reg.fromSPBits rn) := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, himm64, hrd, hwr]
  exact Reaches.step_pure_in_ctx hcode halign (decode_cmpXImm12Word rn imm12 himm) heval hcont

/-- Step `LSL Xd, Xn, #shift` (`UBFM Xd, Xn, #(64 - shift), #(63 - shift)`) from persistent code
    context `ctx` for arbitrary `1 ≤ shift < 64`. -/
theorem step_lslXImm_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rd rn : BitVec 5} {shift : Nat} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hlo : 1 ≤ shift) (hhi : shift < 64)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (lslXImmWord rd rn shift)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits rd)
        (rb.readReg64 (Reg.fromZRBits rn) <<< shift)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.bitfield .W64 .UBFM (Reg.fromZRBits rd) (Reg.fromZRBits rn) (64 - shift) (63 - shift)) rb =
      some (pc + 4#64,
        rb.writeReg64 (Reg.fromZRBits rd) (rb.readReg64 (Reg.fromZRBits rn) <<< shift)) := by
    dsimp only [evalPureInstr?, evalBitfieldPure, Arm64.evalBitfield]
    have hmod1 : (64 - shift) % 64 = 64 - shift := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (63 - shift) % 64 = 63 - shift := Nat.mod_eq_of_lt (by omega)
    have hsucc : 63 - shift + 1 = 64 - shift := by omega
    have hne : (64 - shift == 64) = false := beq_false_of_ne (by omega)
    have hgt : 64 - shift > 63 - shift := by omega
    have hself : (64 - shift == 64 - shift) = true := beq_self_eq_true _
    have hsub : 64 - (64 - shift) = shift := by omega
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have hnsbfm : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl
    have hrd : rb.readReg .W64 (Reg.fromZRBits rn) = rb.readReg64 (Reg.fromZRBits rn) := rfl
    have hwr : ∀ v, rb.writeReg .W64 (Reg.fromZRBits rd) v =
        rb.writeReg64 (Reg.fromZRBits rd) v := fun _ => rfl
    simp only [hmod1, hmod2, hsucc, hne, hgt, hself, hsub, hubfm, hnsbfm, hrd, hwr,
      decide_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  exact Reaches.step_pure_in_ctx hcode halign (decode_lslXImmWord rd rn shift hlo hhi) heval hcont

/-! ## 3. Parametric Crate-Local `104` B `RawVec<T>::grow_one` Template -/

/-- Monomorphization parameters `(elemSize, elemAlign, minCap)` for a `RawVec<T>::grow_one`
    instruction template. -/
structure RawVecGrowOneParams where
  elemSize : Nat
  elemAlign : Nat
  minCap : Nat
  deriving DecidableEq, Repr

/-- Validity bounds ensuring `elemAlign ∈ {1, 2, 4, 8, 16}`, `elemSize` fits in `MOVZ Wd, #imm16`,
    and `minCap` fits in `CMP Xn, #imm12`. -/
@[expose] def RawVecGrowOneParams.Valid (p : RawVecGrowOneParams) : Prop :=
  Pure.IsPow2Align16 p.elemAlign ∧
  0 < p.elemSize ∧ p.elemSize < 65536 ∧
  0 < p.minCap ∧ p.minCap < 4096

/-- Crate-local `104` B `RawVec<T>::grow_one` 26-word instruction template for `p`. -/
@[expose] def crateGrowOneTemplateWords (p : RawVecGrowOneParams) : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xa9027bfd#32, 0xa9034ff4#32, 0x910083fd#32,
    0xf9400009#32, movzWWord 8#5 p.minCap, movzWWord 2#5 p.elemAlign, movzWWord 3#5 p.elemSize,
    0xaa0003f3#32, 0xd37ff929#32, cmpXImm12Word 9#5 p.minCap, 0x9a888134#32,
    0x910023e8#32, 0xaa1403e1#32, 0x94000000#32, 0xf94007e8#32,
    0xf100051f#32, 0x540000e0#32, 0xf9400be8#32, 0xa9002274#32,
    0xa9434ff4#32, 0xa9427bfd#32, 0x910103ff#32, 0xd65f03c0#32,
    0xa94107e0#32, 0x94000000#32 ]

/-- Crate-local `104` B `RawVec<T>::grow_one` byte template for `p`. -/
@[expose] def crateGrowOneTemplateBytes (p : RawVecGrowOneParams) : List (BitVec 8) :=
  wordsToBytes (crateGrowOneTemplateWords p)

theorem crateGrowOneTemplateBytes_32_8_4_eq :
    crateGrowOneTemplateBytes ⟨32, 8, 4⟩ = crateGrowOne32Align8CanonBytes := by
  decide

/-- Shape-matching predicate pairing a crate's 184-byte `finish_grow` atom with its 104-byte
    `RawVec<T>::grow_one` atom for layout parameters `p`. -/
structure CrateGrowOneTemplateAtomsOk (p : RawVecGrowOneParams) (fgAtom goAtom : CodeAtom) :
    Prop extends CrateFinishGrowAtomOk fgAtom where
  go_align : goAtom.align = 4 := by rfl
  go_bytes : goAtom.bytes = crateGrowOneTemplateBytes p := by decide
  go_relocs : goAtom.relocs = crateGrowOne32Align8RelocsOf fgAtom.id := by rfl

/-- Unified pool-polymorphic `AbiSpec` for crate-local 104-byte `RawVec<T>::grow_one` with
    parameters `p`. -/
@[expose] def crateGrowOneTemplatePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap oldCap bs b 112 maxReq

#derive_abi_frames crateGrowOneTemplatePoolSpec

private def crateGrowOneTplAtomId : AtomId := ⟨"__ruststd_rawvec_tpl", 0⟩

private def crateGrowOneTplAtom (p : RawVecGrowOneParams) : CodeAtom where
  id := crateGrowOneTplAtomId
  debugName := ".text.unlikely.crate_grow_one_template"
  align := 4
  bytes := crateGrowOneTemplateBytes p
  relocs := crateGrowOne32Align8RelocsOf crateFinishGrowCanonAtomId

private def crateGrowOneTplPrefixAtom : CodeAtom where
  id := crateGrowOneTplAtomId
  debugName := ".text.unlikely.crate_grow_one_tpl_prefix"
  align := 4
  bytes := wordsToBytes [0xd10103ff#32, 0xa9027bfd#32, 0xa9034ff4#32, 0x910083fd#32, 0xf9400009#32]
  relocs := []

private def crateGrowOneTplMidAtom : CodeAtom where
  id := crateGrowOneTplAtomId
  debugName := ".text.unlikely.crate_grow_one_tpl_mid"
  align := 4
  bytes := wordsToBytes [0xaa0003f3#32, 0xd37ff929#32]
  relocs := []

private def crateGrowOneTplTailAtom : CodeAtom where
  id := crateGrowOneTplAtomId
  debugName := ".text.unlikely.crate_grow_one_tpl_tail"
  align := 4
  bytes := wordsToBytes
    [ 0x9a888134#32, 0x910023e8#32, 0xaa1403e1#32, 0x94000000#32,
      0xf94007e8#32, 0xf100051f#32, 0x540000e0#32, 0xf9400be8#32,
      0xa9002274#32, 0xa9434ff4#32, 0xa9427bfd#32, 0x910103ff#32, 0xd65f03c0#32 ]
  relocs :=
    [ { offset := 0x38, kind := .call26, target := .atom crateFinishGrowCanonAtomId 0, addend := 0 } ]

private theorem crateGrowOneTpl_slice_prefix (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (crateGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded crateGrowOneTplPrefixAtom pl 0x0 0x14 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := crateGrowOneTplAtom p)
    (sub := crateGrowOneTplPrefixAtom) (startOff := 0x0) (endOff := 0x14)
    rfl rfl (by decide) rfl (by
      simp only [crateGrowOneTplAtom, crateGrowOneTplPrefixAtom, crateGrowOneTemplateBytes,
        crateGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem crateGrowOneTpl_slice_mid (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (crateGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded crateGrowOneTplMidAtom pl 0x20 0x28 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := crateGrowOneTplAtom p)
    (sub := crateGrowOneTplMidAtom) (startOff := 0x20) (endOff := 0x28)
    rfl rfl (by decide) rfl (by
      simp only [crateGrowOneTplAtom, crateGrowOneTplMidAtom, crateGrowOneTemplateBytes,
        crateGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem crateGrowOneTpl_slice_tail (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (crateGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded crateGrowOneTplTailAtom pl 0x2c 0x60 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := crateGrowOneTplAtom p)
    (sub := crateGrowOneTplTailAtom) (startOff := 0x2c) (endOff := 0x60)
    rfl rfl (by decide) rfl (by
      simp only [crateGrowOneTplAtom, crateGrowOneTplTailAtom, crateGrowOneTemplateBytes,
        crateGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem reaches_pure_4th_tpl {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem reaches_pure_4th_nested_tpl {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E))
    (Reaches.pure_left hk)

private theorem fold_raw_vec_entails_tpl (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat)
    (hself : selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (selfPtr + 8#64) .full ptr ∗
      RustVecBufOwn block elemSize cap ptr bs maxReq) ⊢
    RustRawVecAt block elemSize selfPtr cap ptr bs maxReq := by
  unfold RustRawVecAt
  exact pure_sepConj_intro_left hself Entails.rfl

private theorem reaches_with_word_ent {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {w : BitVec 32}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hw : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 w))
    (hcont : pc.toNat % 4 = 0 → (ctx ⊢ codeAt pc (leBytes32 w)) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hpc_al : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ := Entails.trans hw (sepConj_elim_left _ _)
  have hcode_w : ctx ⊢ codeAt pc (leBytes32 w) := Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : (ctx ∗ regsOwn rb ∗ R) ⊢ ctx ∗ (regsOwn rb ∗ R))
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (extract_pers_eq hpc_al)))
        (by sep_perm :
          (⌜pc.toNat % 4 = 0⌝ ∗ ctx) ∗ (regsOwn rb ∗ R) ⊢
          ⌜pc.toNat % 4 = 0⌝ ∗ (ctx ∗ regsOwn rb ∗ R))))
    (Reaches.pure_left fun hal => hcont hal hcode_w)

private def crateTplPlacement (pl : LinkPlacement) (fgId goId : AtomId) : LinkPlacement where
  atomAddr id :=
    if id == crateFinishGrowCanonAtomId then pl.atomAddr fgId
    else if id == crateGrowOneTplAtomId then pl.atomAddr goId
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private def remapBranch26AtomReloc (srcId dstId : AtomId) (r : RelocSite) : RelocSite :=
  { r with
    target :=
      match r.target with
      | .atom id off => if id == srcId then .atom dstId off else .atom id off
      | .sym nm wk => .sym nm wk }

attribute [local simp]
  crateFinishGrowPoolSpec_frameX16 crateFinishGrowPoolSpec_frameX30
  finishGrowFreshPoolSpec_frameX16 finishGrowFreshPoolSpec_frameX30
  finishGrowReallocPoolSpec_frameX16 finishGrowReallocPoolSpec_frameX30

private theorem writeReg64_x2 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 2#5) v = { rb with x2 := v } := rfl
private theorem writeReg64_x3 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 3#5) v = { rb with x3 := v } := rfl
private theorem writeReg64_x4 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 4#5) v = { rb with x4 := v } := rfl
private theorem writeReg64_x5 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 5#5) v = { rb with x5 := v } := rfl
private theorem writeReg64_x8 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 8#5) v = { rb with x8 := v } := rfl
private theorem writeReg64_x9 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 9#5) v = { rb with x9 := v } := rfl
private theorem readReg64_x1 (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 1#5) = rb.x1 := rfl
private theorem readReg64_x9_sp (rb : MachineRegs) :
    rb.readReg64 (Reg.fromSPBits 9#5) = rb.x9 := rfl
private theorem setPState_eq (rb : MachineRegs) (ps : PState) :
    rb.setPState ps = { rb with pstate := ps } := rfl

private theorem crate_grow_one_tpl_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven_go : ∀ off, pl.veneerAt (crateGrowOneTplAtom p).id off = none)
    (hven_fg : ∀ off, pl.veneerAt crateFinishGrowCanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded (crateGrowOneTplAtom p) pl) :
    AbiCallOk onExit (pl.atomAddr (crateGrowOneTplAtom p).id) ctx
      (crateGrowOneTemplatePoolSpec ops p selfPtr oldPtr oldCap bs b maxReq) := by
  obtain ⟨hal_pow2, hsz_pos, hsz_lt, hmin_pos, hmin_lt⟩ := hp
  have hal_le16 : p.elemAlign ≤ 16 := Pure.isPow2Align16_le_16 hal_pow2
  have hven_call : pl.veneerAt crateGrowOneTplTailAtom.id 0x38 = none := hven_go 0x38
  let newCap := Pure.rawVecGrowOneCap p.minCap oldCap
  have hnew_pos : 1 ≤ newCap := Pure.rawVecGrowOneCap_pos hmin_pos oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double p.minCap oldCap
  have hcode_pre : ctx ⊢ CodeAtomRangeLoaded crateGrowOneTplPrefixAtom pl 0x0 0x14 :=
    Entails.trans hcode_go (crateGrowOneTpl_slice_prefix p pl)
  have hcode_mid : ctx ⊢ CodeAtomRangeLoaded crateGrowOneTplMidAtom pl 0x20 0x28 :=
    Entails.trans hcode_go (crateGrowOneTpl_slice_mid p pl)
  have hcode_tail : ctx ⊢ CodeAtomRangeLoaded crateGrowOneTplTailAtom pl 0x2c 0x60 :=
    Entails.trans hcode_go (crateGrowOneTpl_slice_tail p pl)
  have hlen_ws : (crateGrowOneTemplateWords p).length = 26 := by
    simp [crateGrowOneTemplateWords]
  have hw5 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := crateGrowOneTplAtom p) (pl := pl)
      (ws := crateGrowOneTemplateWords p) (i := 5) rfl rfl (by omega) rfl)
  have hw6 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := crateGrowOneTplAtom p) (pl := pl)
      (ws := crateGrowOneTemplateWords p) (i := 6) rfl rfl (by omega) rfl)
  have hw7 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := crateGrowOneTplAtom p) (pl := pl)
      (ws := crateGrowOneTemplateWords p) (i := 7) rfl rfl (by omega) rfl)
  have hw10 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := crateGrowOneTplAtom p) (pl := pl)
      (ws := crateGrowOneTemplateWords p) (i := 10) rfl rfl (by omega) rfl)
  have hfg := crate_finish_grow_atom_ok ops crateFinishGrowCanonAtom ⟨rfl, rfl, rfl⟩ hven_fg
    selfPtr oldPtr p.elemAlign p.elemSize oldCap newCap bs b maxReq hops_ctx hcode_fg
  clear hcode_go
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [crateGrowOneTemplatePoolSpec, rawVecGrowOnePoolSpec]
  refine reaches_pure_4th_tpl fun ⟨hx0, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  have hreq62' : p.elemSize * newCap ≤ 2 ^ 62 := hreq62
  have hdbl_lt64 : 2 * oldCap < 2 ^ 64 := by
    have : newCap ≤ p.elemSize * newCap := Nat.le_mul_of_pos_left newCap hsz_pos
    omega
  unfold RustRawVecAt
  refine reaches_pure_4th_nested_tpl fun ⟨hv_nz, hv_al, hv_bnd⟩ => ?_
  sym_stack_alloc 64; sym_steps
  clear hcode_pre
  -- 0x14: mov w8, #p.minCap
  refine reaches_with_word_ent hw5 fun hal5 hcw5 => ?_
  refine step_movzW_in_ctx (by omega : p.minCap < 65536) hcw5 hal5 ?_
  rw [BitVec.add_assoc, writeReg64_x8]
  change Reaches _ (pl.atomAddr crateGrowOneTplAtomId + 24#64) _ _
  dsimp only []
  -- 0x18: mov w2, #p.elemAlign
  refine reaches_with_word_ent hw6 fun hal6 hcw6 => ?_
  refine step_movzW_in_ctx (by omega : p.elemAlign < 65536) hcw6 hal6 ?_
  rw [BitVec.add_assoc, writeReg64_x2]
  change Reaches _ (pl.atomAddr crateGrowOneTplAtomId + 28#64) _ _
  dsimp only []
  -- 0x1c: mov w3, #p.elemSize
  refine reaches_with_word_ent hw7 fun hal7 hcw7 => ?_
  refine step_movzW_in_ctx hsz_lt hcw7 hal7 ?_
  rw [BitVec.add_assoc, writeReg64_x3]
  change Reaches _ (pl.atomAddr crateGrowOneTplAtomId + 32#64) _ _
  dsimp only []
  -- 0x20..0x27: mov x19, x0; lsl x9, x9, #1
  sym_steps
  clear hcode_mid
  -- 0x28: cmp x9, #p.minCap
  refine reaches_with_word_ent hw10 fun hal10 hcw10 => ?_
  refine step_cmpXImm12_in_ctx hmin_lt hcw10 hal10 ?_
  rw [BitVec.add_assoc, readReg64_x9_sp, setPState_eq]
  change Reaches _ (pl.atomAddr crateGrowOneTplAtomId + 44#64) _ _
  dsimp only []
  -- 0x2c..0x37: csel x20, x9, x8, hi; add x8, sp, #8; mov x1, x20
  sym_steps
  have hgrow :
      (if decide
          (BitVec.ofNat 64 p.minCap <
            if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
              BitVec.ofNat 64 oldCap <<< 1
            else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) =
          true then
        if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
          BitVec.ofNat 64 oldCap <<< 1
        else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
      else BitVec.ofNat 64 p.minCap) =
        BitVec.ofNat 64 newCap := by
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    simpa [newCap, hubfm] using Pure.grow_one_cap_eval (minCap := p.minCap) (oldCap := oldCap)
      (by omega) hdbl_lt64
  rw [hgrow]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  have halign_toNat : (BitVec.ofNat 64 p.elemAlign).toNat = p.elemAlign := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsize_toNat : (BitVec.ofNat 64 p.elemSize).toNat = p.elemSize := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpre_fg :
      True ∧ True ∧
      (BitVec.ofNat 64 p.elemAlign).toNat = p.elemAlign ∧
      (BitVec.ofNat 64 p.elemSize).toNat = p.elemSize ∧
      rb.sp - 64#64 + 8#64 ≠ 0#64 ∧ (rb.sp - 64#64 + 8#64).toNat % 8 = 0 ∧
      (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ p.elemSize ∧ p.elemAlign ≤ 16 ∧ p.elemAlign ≤ p.elemSize ∧
      1 ≤ newCap ∧ oldCap ≤ newCap ∧
      p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b p.elemAlign p.elemSize oldCap newCap :=
    ⟨trivial, trivial, halign_toNat, hsize_toNat, hsret_nz, hsret_al, hsret_bnd,
      hsz_pos, hal_le16, halign_le, hnew_pos, by omega, hmax, hreq62, hcan⟩
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
        RustVecBufOwn ops.Block p.elemSize oldCap oldPtr bs maxReq) ∗ _)
      (sepConj_mono_left _ (fold_raw_vec_entails_tpl ops.Block p.elemSize rb.x0 oldCap oldPtr bs
        maxReq ⟨hv_nz, hv_al, hv_bnd⟩))) ?_
  sym_call hfg; sym_open_inv as ⟨newPtr⟩
  sym_steps; sym_stack_free; sym_ret
  sym_pack_post [newPtr]

/-- Pool-polymorphic theorem for ANY crate's 104-byte `RawVec<T>::grow_one` atom with valid
    parameters `p = ⟨elemSize, elemAlign, minCap⟩` (proved once for all valid `p`). -/
theorem crate_grow_one_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom)
    (hok : CrateGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (crateGrowOneTemplatePoolSpec ops p selfPtr oldPtr oldCap bs b maxReq) := by
  let pl' := crateTplPlacement pl fgAtom.id goAtom.id
  let ops' : RawVecPoolOps B onExit pl' :=
    { Ctx := ops.Ctx, ctx_persistent := ops.ctx_persistent, Heap := ops.Heap, Block := ops.Block,
      allocStackNeed := ops.allocStackNeed, reallocStackNeed := ops.reallocStackNeed,
      CanAlloc := ops.CanAlloc, afterAlloc := ops.afterAlloc,
      CanRealloc := ops.CanRealloc, afterRealloc := ops.afterRealloc,
      no_alloc_shim_ok := ops.no_alloc_shim_ok, rust_alloc_ok := ops.rust_alloc_ok,
      rust_realloc_ok := ops.rust_realloc_ok }
  have hfg_eq : CodeAtomLoaded fgAtom pl = CodeAtomLoaded crateFinishGrowCanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq fgAtom crateFinishGrowCanonAtom pl pl' id
      hok.fg_align hok.fg_bytes rfl (by rw [hok.fg_relocs]; rfl)
      (by rw [hok.fg_relocs]; intro r hr; simp [crateFinishGrowCanonRelocs] at hr
          rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl)
      (by rw [hok.fg_relocs]; intro r hr; simp [crateFinishGrowCanonRelocs] at hr
          rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_fg (fun _ => rfl)
  have hgo_eq : CodeAtomLoaded goAtom pl = CodeAtomLoaded (crateGrowOneTplAtom p) pl' := by
    refine codeAtomLoaded_branch26_map_eq goAtom (crateGrowOneTplAtom p) pl pl'
      (remapBranch26AtomReloc fgAtom.id crateFinishGrowCanonAtomId)
      hok.go_align hok.go_bytes rfl
      (by change crateGrowOne32Align8RelocsOf crateFinishGrowCanonAtomId = _
          rw [hok.go_relocs]; simp [crateGrowOne32Align8RelocsOf, remapBranch26AtomReloc])
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl <;> exact Or.inl rfl)
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl
          · refine ⟨rfl, rfl, ?_, ?_⟩
            · simp [remapBranch26AtomReloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                pl', crateTplPlacement]
            · simp [remapBranch26AtomReloc, LinkPlacement.isUndefWeakTarget]
          · exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_go (fun _ => rfl)
  have hcode_fg' : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl' := by
    rw [← hfg_eq]; exact hcode_fg
  have hcode_go' : ctx ⊢ CodeAtomLoaded (crateGrowOneTplAtom p) pl' := by
    rw [← hgo_eq]; exact hcode_go
  exact crate_grow_one_tpl_canon_ok ops' p hp halign_le selfPtr oldPtr oldCap bs b maxReq
    (fun _ => rfl) (fun _ => rfl) hops_ctx hcode_fg' hcode_go'

/-! ## 4. Parametric `libstd` `104` B `RawVec<T>::grow_one` Template -/

/-- Canonical `libstd` 180-byte `RawVecInner::finish_grow` atom. -/
abbrev stdFinishGrowCanonAtom : CodeAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

/-- `libstd` `104` B `RawVec<T>::grow_one` 26-word instruction template for `p`. -/
@[expose] def stdGrowOneTemplateWords (p : RawVecGrowOneParams) : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xa9027bfd#32, 0xa9034ff4#32, 0x910083fd#32,
    0xa9400801#32, movzWWord 8#5 p.minCap, 0xaa0003f3#32, 0x910023e0#32,
    movzWWord 4#5 p.elemAlign, movzWWord 5#5 p.elemSize, 0xd37ff829#32,
    cmpXImm12Word 9#5 p.minCap, 0x9a888134#32, 0xaa1403e3#32, 0x94000000#32, 0xf94007e8#32,
    0xf100051f#32, 0x540000e0#32, 0xf9400be8#32, 0xa9002274#32,
    0xa9434ff4#32, 0xa9427bfd#32, 0x910103ff#32, 0xd65f03c0#32,
    0xa94107e0#32, 0x94000000#32 ]

/-- `libstd` `104` B `RawVec<T>::grow_one` byte template for `p`. -/
@[expose] def stdGrowOneTemplateBytes (p : RawVecGrowOneParams) : List (BitVec 8) :=
  wordsToBytes (stdGrowOneTemplateWords p)

/-- Shape-matching predicate for a binary's carved `libstd` 180-byte `RawVecInner::finish_grow`
    atom. -/
structure StdFinishGrowAtomOk (fgAtom : CodeAtom) : Prop where
  fg_align : fgAtom.align = stdFinishGrowCanonAtom.align := by rfl
  fg_bytes : fgAtom.bytes = stdFinishGrowCanonAtom.bytes := by decide
  fg_relocs : fgAtom.relocs = stdFinishGrowCanonAtom.relocs := by rfl

/-- Shape-matching predicate pairing a binary's carved `libstd` 180-byte `finish_grow` atom with a
    104-byte `libstd` `RawVec<T>::grow_one` atom for layout parameters `p`. -/
structure StdGrowOneTemplateAtomsOk (p : RawVecGrowOneParams) (fgAtom goAtom : CodeAtom) :
    Prop extends StdFinishGrowAtomOk fgAtom where
  go_align : goAtom.align = 4 := by rfl
  go_bytes : goAtom.bytes = stdGrowOneTemplateBytes p := by decide
  go_relocs : goAtom.relocs = crateGrowOne32Align8RelocsOf fgAtom.id := by rfl

/-- Unified pool-polymorphic `AbiSpec` for `libstd`'s 104-byte `RawVec<T>::grow_one` with
    parameters `p`. -/
@[expose] def stdGrowOneTemplatePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap oldCap bs b 112 maxReq

#derive_abi_frames stdGrowOneTemplatePoolSpec

private def stdGrowOneTplAtomId : AtomId := ⟨"__ruststd_rawvec_tpl", 1⟩

private def stdGrowOneTplAtom (p : RawVecGrowOneParams) : CodeAtom where
  id := stdGrowOneTplAtomId
  debugName := ".text.unlikely.std_grow_one_template"
  align := 4
  bytes := stdGrowOneTemplateBytes p
  relocs := crateGrowOne32Align8RelocsOf stdFinishGrowCanonAtom.id

private def stdGrowOneTplPrefixAtom : CodeAtom where
  id := stdGrowOneTplAtomId
  debugName := ".text.unlikely.std_grow_one_tpl_prefix"
  align := 4
  bytes := wordsToBytes [0xd10103ff#32, 0xa9027bfd#32, 0xa9034ff4#32, 0x910083fd#32, 0xa9400801#32]
  relocs := []

private def stdGrowOneTplMidAtom : CodeAtom where
  id := stdGrowOneTplAtomId
  debugName := ".text.unlikely.std_grow_one_tpl_mid"
  align := 4
  bytes := wordsToBytes [0xaa0003f3#32, 0x910023e0#32]
  relocs := []

private def stdGrowOneTplTailAtom : CodeAtom where
  id := stdGrowOneTplAtomId
  debugName := ".text.unlikely.std_grow_one_tpl_tail"
  align := 4
  bytes := wordsToBytes
    [ 0x9a888134#32, 0xaa1403e3#32, 0x94000000#32, 0xf94007e8#32,
      0xf100051f#32, 0x540000e0#32, 0xf9400be8#32, 0xa9002274#32,
      0xa9434ff4#32, 0xa9427bfd#32, 0x910103ff#32, 0xd65f03c0#32 ]
  relocs :=
    [ { offset := 0x38, kind := .call26, target := .atom stdFinishGrowCanonAtom.id 0, addend := 0 } ]

private theorem stdGrowOneTpl_slice_prefix (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (stdGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded stdGrowOneTplPrefixAtom pl 0x0 0x14 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := stdGrowOneTplAtom p)
    (sub := stdGrowOneTplPrefixAtom) (startOff := 0x0) (endOff := 0x14)
    rfl rfl (by decide) rfl (by
      simp only [stdGrowOneTplAtom, stdGrowOneTplPrefixAtom, stdGrowOneTemplateBytes,
        stdGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem stdGrowOneTpl_slice_mid (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (stdGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded stdGrowOneTplMidAtom pl 0x18 0x20 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := stdGrowOneTplAtom p)
    (sub := stdGrowOneTplMidAtom) (startOff := 0x18) (endOff := 0x20)
    rfl rfl (by decide) rfl (by
      simp only [stdGrowOneTplAtom, stdGrowOneTplMidAtom, stdGrowOneTemplateBytes,
        stdGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem stdGrowOneTpl_slice_tail (p : RawVecGrowOneParams) (pl : LinkPlacement) :
    CodeAtomLoaded (stdGrowOneTplAtom p) pl ⊢
      CodeAtomRangeLoaded stdGrowOneTplTailAtom pl 0x30 0x60 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := stdGrowOneTplAtom p)
    (sub := stdGrowOneTplTailAtom) (startOff := 0x30) (endOff := 0x60)
    rfl rfl (by decide) rfl (by
      simp only [stdGrowOneTplAtom, stdGrowOneTplTailAtom, stdGrowOneTemplateBytes,
        stdGrowOneTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem lslXImmWord_x9_x1_1 : lslXImmWord 9#5 1#5 1 = 0xd37ff829#32 := by decide

private def stdTplPlacement (pl : LinkPlacement) (fgId goId : AtomId) : LinkPlacement where
  atomAddr id :=
    if id == stdFinishGrowCanonAtom.id then pl.atomAddr fgId
    else if id == stdGrowOneTplAtomId then pl.atomAddr goId
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem std_grow_one_tpl_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven_go : ∀ off, pl.veneerAt (stdGrowOneTplAtom p).id off = none)
    (hven_fg : ∀ off, pl.veneerAt stdFinishGrowCanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded stdFinishGrowCanonAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded (stdGrowOneTplAtom p) pl) :
    AbiCallOk onExit (pl.atomAddr (stdGrowOneTplAtom p).id) ctx
      (stdGrowOneTemplatePoolSpec ops p selfPtr oldPtr oldCap bs b maxReq) := by
  obtain ⟨hal_pow2, hsz_pos, hsz_lt, hmin_pos, hmin_lt⟩ := hp
  have hal_le16 : p.elemAlign ≤ 16 := Pure.isPow2Align16_le_16 hal_pow2
  have hven_call : pl.veneerAt stdGrowOneTplTailAtom.id 0x38 = none := hven_go 0x38
  let newCap := Pure.rawVecGrowOneCap p.minCap oldCap
  have hnew_pos : 1 ≤ newCap := Pure.rawVecGrowOneCap_pos hmin_pos oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double p.minCap oldCap
  have hcode_pre : ctx ⊢ CodeAtomRangeLoaded stdGrowOneTplPrefixAtom pl 0x0 0x14 :=
    Entails.trans hcode_go (stdGrowOneTpl_slice_prefix p pl)
  have hcode_mid : ctx ⊢ CodeAtomRangeLoaded stdGrowOneTplMidAtom pl 0x18 0x20 :=
    Entails.trans hcode_go (stdGrowOneTpl_slice_mid p pl)
  have hcode_tail : ctx ⊢ CodeAtomRangeLoaded stdGrowOneTplTailAtom pl 0x30 0x60 :=
    Entails.trans hcode_go (stdGrowOneTpl_slice_tail p pl)
  have hlen_ws : (stdGrowOneTemplateWords p).length = 26 := by
    simp [stdGrowOneTemplateWords]
  have hw5 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := stdGrowOneTplAtom p) (pl := pl)
      (ws := stdGrowOneTemplateWords p) (i := 5) rfl rfl (by omega) rfl)
  have hw8 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := stdGrowOneTplAtom p) (pl := pl)
      (ws := stdGrowOneTemplateWords p) (i := 8) rfl rfl (by omega) rfl)
  have hw9 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := stdGrowOneTplAtom p) (pl := pl)
      (ws := stdGrowOneTemplateWords p) (i := 9) rfl rfl (by omega) rfl)
  have hw10 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := stdGrowOneTplAtom p) (pl := pl)
      (ws := stdGrowOneTemplateWords p) (i := 10) rfl rfl (by omega) rfl)
  have hw11 := Entails.trans hcode_go
    (codeAtomLoaded_wordAt_wordsToBytes (atom := stdGrowOneTplAtom p) (pl := pl)
      (ws := stdGrowOneTemplateWords p) (i := 11) rfl rfl (by omega) rfl)
  clear hcode_go
  have halign_toNat : (BitVec.ofNat 64 p.elemAlign).toNat = p.elemAlign := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsize_toNat : (BitVec.ofNat 64 p.elemSize).toNat = p.elemSize := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdGrowOneTemplatePoolSpec, rawVecGrowOnePoolSpec]
  refine reaches_pure_4th_tpl fun ⟨hx0, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  have hreq62' : p.elemSize * newCap ≤ 2 ^ 62 := hreq62
  have hnew_lt64 : newCap < 2 ^ 64 := by
    have : newCap ≤ p.elemSize * newCap := Nat.le_mul_of_pos_left newCap hsz_pos
    omega
  have hdbl_lt64 : 2 * oldCap < 2 ^ 64 := by omega
  have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnew_lt64
  have hnewReq_pos : 1 ≤ p.elemSize * newCap := Nat.mul_pos hsz_pos hnew_pos
  have hal_le_newReq : p.elemAlign ≤ p.elemSize * newCap :=
    Nat.le_trans halign_le (Nat.le_mul_of_pos_right p.elemSize hnew_pos)
  unfold RustRawVecAt
  refine reaches_pure_4th_nested_tpl fun ⟨hv_nz, hv_al, hv_bnd⟩ => ?_
  by_cases hold_pos : 0 < oldCap
  · simp only [RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow, hold_pos, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.pos_eq hold_pos]
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜bs.length ≤ p.elemSize * oldCap ∧ p.elemSize * oldCap ≤ maxReq ∧
          oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
            oldPtr.toNat + p.elemSize * oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + p.elemSize * oldCap ≤ 2 ^ 64)⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
    have hfg_raw := finish_grow_realloc_pool_atom_ok (ops.Heap b)
      (fun oldReq newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
      ops.Block (ops.CanRealloc b) (rb.sp - 64#64 + 8#64) oldPtr bs ops.reallocStackNeed
      hcode_fg (hven_fg 0x58)
      (fun oldReq => AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldReq b))
    have hfg := abiCallOk_mono_stack
      (s₂ := 48 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
      (Nat.add_le_add_left (Nat.le_max_right _ _) 48) hfg_raw
    sym_stack_alloc 64; sym_steps
    clear hcode_pre
    -- 0x14: mov w8, #p.minCap
    refine reaches_with_word_ent hw5 fun hal5 hcw5 => ?_
    refine step_movzW_in_ctx (by omega : p.minCap < 65536) hcw5 hal5 ?_
    rw [BitVec.add_assoc, writeReg64_x8]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 24#64) _ _
    dsimp only []
    -- 0x18..0x1f: mov x19, x0; add x0, sp, #8
    sym_steps
    clear hcode_mid
    -- 0x20: mov w4, #p.elemAlign
    refine reaches_with_word_ent hw8 fun hal8 hcw8 => ?_
    refine step_movzW_in_ctx (by omega : p.elemAlign < 65536) hcw8 hal8 ?_
    rw [BitVec.add_assoc, writeReg64_x4]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 36#64) _ _
    dsimp only []
    -- 0x24: mov w5, #p.elemSize
    refine reaches_with_word_ent hw9 fun hal9 hcw9 => ?_
    refine step_movzW_in_ctx hsz_lt hcw9 hal9 ?_
    rw [BitVec.add_assoc, writeReg64_x5]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 40#64) _ _
    dsimp only []
    -- 0x28: lsl x9, x1, #1
    refine reaches_with_word_ent hw10 fun hal10 hcw10 => ?_
    change ctx ⊢ codeAt _ (leBytes32 0xd37ff829#32) at hcw10
    rw [← lslXImmWord_x9_x1_1] at hcw10
    refine step_lslXImm_in_ctx (by decide) (by decide) hcw10 hal10 ?_
    rw [BitVec.add_assoc, readReg64_x1, writeReg64_x9]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 44#64) _ _
    dsimp only []
    -- 0x2c: cmp x9, #p.minCap
    refine reaches_with_word_ent hw11 fun hal11 hcw11 => ?_
    refine step_cmpXImm12_in_ctx hmin_lt hcw11 hal11 ?_
    rw [BitVec.add_assoc, readReg64_x9_sp, setPState_eq]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 48#64) _ _
    dsimp only []
    -- 0x30..0x37: csel x20, x9, x8, hi; mov x3, x20
    sym_steps
    have hgrow :
        (if decide (BitVec.ofNat 64 p.minCap < BitVec.ofNat 64 oldCap <<< 1) = true then
          BitVec.ofNat 64 oldCap <<< 1 else BitVec.ofNat 64 p.minCap) =
        BitVec.ofNat 64 newCap :=
      Pure.grow_one_cap_eval (minCap := p.minCap) (oldCap := oldCap) (by omega) hdbl_lt64
    rw [hgrow]
    obtain ⟨_, _, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
    have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hold_bv_nz : BitVec.ofNat 64 oldCap ≠ 0#64 := by
      intro h; have h0 := congrArg BitVec.toNat h; rw [hold_toNat] at h0; simp at h0; omega
    have holdReq_pos : 1 ≤ p.elemSize * oldCap := Nat.mul_pos hsz_pos hold_pos
    have hold_le_newReq : p.elemSize * oldCap ≤ p.elemSize * newCap :=
      Nat.mul_le_mul_left p.elemSize (by omega)
    have hcan_fg : ops.CanRealloc b
        ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat)
        ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat)
        (BitVec.ofNat 64 p.elemAlign).toNat := by
      rw [hsize_toNat, hold_toNat, hnew_toNat, halign_toNat]; exact hcan
    have hpre_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        BitVec.ofNat 64 oldCap ≠ 0#64 ∧ True ∧ oldPtr ≠ 0#64 ∧
        bs.length ≤ (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
        1 ≤ (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
        (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
          (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
        (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ 2 ^ 62 ∧
        (BitVec.ofNat 64 p.elemAlign).toNat ≤ 16 ∧
        (BitVec.ofNat 64 p.elemAlign).toNat ≤
          (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
        ops.CanRealloc b
          ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat)
          ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat)
          (BitVec.ofNat 64 p.elemAlign).toNat := by
      rw [hsize_toNat, hold_toNat, hnew_toNat, halign_toNat]
      exact ⟨trivial, hsret_bnd, hold_bv_nz, trivial, hold_nz, hbs_le, holdReq_pos,
        hold_le_newReq, hreq62', hal_le16, hal_le_newReq, hcan⟩
    rw [show p.elemSize * oldCap =
        (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat by
      rw [hsize_toNat, hold_toNat]]
    sym_call hfg
    rw [hsize_toNat, hold_toNat, hnew_toNat]
    sym_steps; sym_stack_free; sym_ret
    have hnew_pos' : 0 < Pure.rawVecGrowOneCap p.minCap oldCap := hnew_pos
    simp only [RustVecBufOwn.pos_eq hnew_pos']
    obtain ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ := hpure
    have hnew_lt63 : rb_ret.x0.toNat < 2 ^ 63 :=
      AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
    have hbs_le_new : bs.length ≤ p.elemSize * Pure.rawVecGrowOneCap p.minCap oldCap :=
      Nat.le_trans hbs_le hold_le_newReq
    sym_pack_post [rb_ret.x0]
    exact fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩
  · obtain rfl : oldCap = 0 := by omega
    simp only [RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow, Nat.lt_irrefl, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.zero_eq]
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs = []⌝ ∗ _) ?_
    refine Reaches.pure_left fun hbs => ?_
    subst hbs
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜([] : List (BitVec 8)).length ≤ p.elemSize * 0 ∧ p.elemSize * 0 ≤ maxReq ∧
          oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
          (0 < 0 → oldPtr.toNat % 16 = 0 ∧
            oldPtr.toNat + p.elemSize * 0 ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + p.elemSize * 0 ≤ 2 ^ 64)⌝ ∗ _) ?_
    refine Reaches.pure_left fun _ => ?_
    have hfg_raw := finish_grow_fresh_pool_atom_ok (ops.Heap b)
      (fun newReq => ops.Heap (ops.afterAlloc b newReq))
      ops.Block (ops.CanAlloc b) (rb.sp - 64#64 + 8#64) ops.allocStackNeed
      hcode_fg (hven_fg 0x68) (hven_fg 0x74)
      (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    have hfg := abiCallOk_mono_stack
      (s₂ := 48 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
      (Nat.add_le_add_left (Nat.le_max_left _ _) 48) hfg_raw
    sym_stack_alloc 64; sym_steps
    clear hcode_pre
    -- 0x14: mov w8, #p.minCap
    refine reaches_with_word_ent hw5 fun hal5 hcw5 => ?_
    refine step_movzW_in_ctx (by omega : p.minCap < 65536) hcw5 hal5 ?_
    rw [BitVec.add_assoc, writeReg64_x8]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 24#64) _ _
    dsimp only []
    -- 0x18..0x1f: mov x19, x0; add x0, sp, #8
    sym_steps
    clear hcode_mid
    -- 0x20: mov w4, #p.elemAlign
    refine reaches_with_word_ent hw8 fun hal8 hcw8 => ?_
    refine step_movzW_in_ctx (by omega : p.elemAlign < 65536) hcw8 hal8 ?_
    rw [BitVec.add_assoc, writeReg64_x4]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 36#64) _ _
    dsimp only []
    -- 0x24: mov w5, #p.elemSize
    refine reaches_with_word_ent hw9 fun hal9 hcw9 => ?_
    refine step_movzW_in_ctx hsz_lt hcw9 hal9 ?_
    rw [BitVec.add_assoc, writeReg64_x5]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 40#64) _ _
    dsimp only []
    -- 0x28: lsl x9, x1, #1
    refine reaches_with_word_ent hw10 fun hal10 hcw10 => ?_
    change ctx ⊢ codeAt _ (leBytes32 0xd37ff829#32) at hcw10
    rw [← lslXImmWord_x9_x1_1] at hcw10
    refine step_lslXImm_in_ctx (by decide) (by decide) hcw10 hal10 ?_
    rw [BitVec.add_assoc, readReg64_x1, writeReg64_x9]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 44#64) _ _
    dsimp only []
    -- 0x2c: cmp x9, #p.minCap
    refine reaches_with_word_ent hw11 fun hal11 hcw11 => ?_
    refine step_cmpXImm12_in_ctx hmin_lt hcw11 hal11 ?_
    rw [BitVec.add_assoc, readReg64_x9_sp, setPState_eq]
    change Reaches _ (pl.atomAddr stdGrowOneTplAtomId + 48#64) _ _
    dsimp only []
    -- 0x30..0x37: csel x20, x9, x8, hi; mov x3, x20
    sym_steps
    have hgrow :
        (if decide (BitVec.ofNat 64 p.minCap < 0#64) = true then 0#64
         else BitVec.ofNat 64 p.minCap) =
        BitVec.ofNat 64 newCap := by
      have hnot : ¬ (BitVec.ofNat 64 p.minCap < 0#64) := by
        rw [BitVec.lt_def]; simp
      simp [hnot, newCap, Pure.rawVecGrowOneCap]
    rw [hgrow]
    obtain ⟨_, _, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
    have hcan_fg : ops.CanAlloc b
        ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat)
        (BitVec.ofNat 64 p.elemAlign).toNat := by
      rw [hsize_toNat, hnew_toNat, halign_toNat]; exact hcan
    have hpre_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ True ∧
        1 ≤ (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
        (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ 2 ^ 62 ∧
        (BitVec.ofNat 64 p.elemAlign).toNat ≤ 16 ∧
        (BitVec.ofNat 64 p.elemAlign).toNat ≤
          (BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
        ops.CanAlloc b
          ((BitVec.ofNat 64 p.elemSize).toNat * (BitVec.ofNat 64 newCap).toNat)
          (BitVec.ofNat 64 p.elemAlign).toNat := by
      rw [hsize_toNat, hnew_toNat, halign_toNat]
      exact ⟨trivial, hsret_bnd, trivial, hnewReq_pos, hreq62', hal_le16, hal_le_newReq, hcan⟩
    sym_call hfg
    rw [hsize_toNat, hnew_toNat]
    sym_steps; sym_stack_free; sym_ret
    have hnew_pos' : 0 < Pure.rawVecGrowOneCap p.minCap 0 := hnew_pos
    simp only [RustVecBufOwn.pos_eq hnew_pos', List.length_nil, Nat.sub_zero,
      ptsTo_nil, emp_sepConj, BitVec.add_zero]
    obtain ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ := hpure
    have hnew_lt63 : rb_ret.x0.toNat < 2 ^ 63 :=
      AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
    sym_pack_post [rb_ret.x0]
    exact fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩

/-- Pool-polymorphic theorem for ANY `libstd` 104-byte `RawVec<T>::grow_one` atom with valid
    parameters `p = ⟨elemSize, elemAlign, minCap⟩` (proved once for all valid `p`). -/
theorem std_grow_one_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom)
    (hok : StdGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (stdGrowOneTemplatePoolSpec ops p selfPtr oldPtr oldCap bs b maxReq) := by
  let pl' := stdTplPlacement pl fgAtom.id goAtom.id
  let ops' : RawVecPoolOps B onExit pl' :=
    { Ctx := ops.Ctx, ctx_persistent := ops.ctx_persistent, Heap := ops.Heap, Block := ops.Block,
      allocStackNeed := ops.allocStackNeed, reallocStackNeed := ops.reallocStackNeed,
      CanAlloc := ops.CanAlloc, afterAlloc := ops.afterAlloc,
      CanRealloc := ops.CanRealloc, afterRealloc := ops.afterRealloc,
      no_alloc_shim_ok := ops.no_alloc_shim_ok, rust_alloc_ok := ops.rust_alloc_ok,
      rust_realloc_ok := ops.rust_realloc_ok }
  have hfg_eq : CodeAtomLoaded fgAtom pl = CodeAtomLoaded stdFinishGrowCanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq fgAtom stdFinishGrowCanonAtom pl pl' id
      hok.fg_align hok.fg_bytes rfl (by rw [hok.fg_relocs]; rfl)
      (by rw [hok.fg_relocs]; intro r hr
          simp [stdFinishGrowCanonAtom,
            rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom] at hr
          rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl)
      (by rw [hok.fg_relocs]; intro r hr
          simp [stdFinishGrowCanonAtom,
            rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom] at hr
          rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_fg (fun _ => rfl)
  have hgo_eq : CodeAtomLoaded goAtom pl = CodeAtomLoaded (stdGrowOneTplAtom p) pl' := by
    refine codeAtomLoaded_branch26_map_eq goAtom (stdGrowOneTplAtom p) pl pl'
      (remapBranch26AtomReloc fgAtom.id stdFinishGrowCanonAtom.id)
      hok.go_align hok.go_bytes rfl
      (by change crateGrowOne32Align8RelocsOf stdFinishGrowCanonAtom.id = _
          rw [hok.go_relocs]; simp [crateGrowOne32Align8RelocsOf, remapBranch26AtomReloc])
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl <;> exact Or.inl rfl)
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl
          · refine ⟨rfl, rfl, ?_, ?_⟩
            · simp [remapBranch26AtomReloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                pl', stdTplPlacement]
            · simp [remapBranch26AtomReloc, LinkPlacement.isUndefWeakTarget]
          · exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_go (fun _ => rfl)
  have hcode_fg' : ctx ⊢ CodeAtomLoaded stdFinishGrowCanonAtom pl' := by
    rw [← hfg_eq]; exact hcode_fg
  have hcode_go' : ctx ⊢ CodeAtomLoaded (stdGrowOneTplAtom p) pl' := by
    rw [← hgo_eq]; exact hcode_go
  exact std_grow_one_tpl_canon_ok ops' p hp halign_le selfPtr oldPtr oldCap bs b maxReq
    (fun _ => rfl) (fun _ => rfl) hops_ctx hcode_fg' hcode_go'

end VerifiedLibraries.RustStd

end
