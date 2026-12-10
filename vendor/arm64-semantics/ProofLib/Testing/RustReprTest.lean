/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.RustRepr

/-!
# Rust ABI Layouts, Niche Discrimination, Drop Framing, & Jump-Table Regression Suite (`ProofLib.Testing.RustReprTest`)

- **Layer / Role**: Positive and negative (`#guard_msgs`) regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises all 6 surfaces of `ProofLib.ABI.RustRepr` (`AtomSep.ABI.Rust`):
  1. **`RustSliceOwn` & `RustStringBufOwn`**: empty/dangling (`1#64`), split/join/subslice, and
     UTF-8 string refinement.
  2. **`RustVecOwn` Signed `sgt 0` Guard & `drop_in_place<Option<Vec<u8>>>`**: end-to-end
     `AbiCallOk` proof over a synthetic AArch64 `drop_in_place<Option<Vec<u8>>>` `CodeAtom`
     executing `ldr x8, [x0, #8]; cmp x8, #0; b.le .Lskip; ldr x1, [x0]; cbz x1, .Lskip; ...; bl __test_mock_dealloc`
     against `drop_option_vec_spec` (proving `Some(vec)` is never misclassified as `None` under
     signed `b.le`, both when `cap = 0` with `ptr = 1#64` and when `0 < cap`), plus
     `NicheOptionVecCapMaxAt` `cmn cap, #1; b.eq` discrimination.
  3. **Cascading Signed-Tag `NicheResultAt` (`-1`, `-2`, `-3`) & `NicheResultReg`**: end-to-end
     AArch64 `?`-operator discrimination over a 3-variant `AppError` table (`-1`, `-2`, `-3`)
     returning either `bs.length` (`Ok`) or distinct error codes (`Err`).
  4. **`SretSlotOwn` & `drop_noop_ret_ok`**: `sret` slot framing and 1-instruction `RET` drop stub.
  5. **PC-Relative `.rodata` Jump-Table Dispatch**: 4-way AArch64 `ADRP + ADD :lo12: + LDRSB + ADR + ADD lsl #2 + BR`
     dispatch over `CodeAtomLoaded` + `RODataAtomLoaded` (exercising negative `-2`, zero `0`, and
     positive `+2`, `+4` signed byte entries) proved via both `step_br_table_in_ctx` (symbolic index)
     and `sym_br_table` (end-to-end `Reaches`).
  6. **Negative `#guard_msgs` Tests**: `checkJumpTableTargets` rejecting out-of-bounds target
     offsets and `case_br_table` rejecting malformed upper-bound hypotheses.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.RustRepr

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.Rust

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. `RustSliceOwn`, `RustStringBufOwn`, & `NicheOptionVecCapMaxAt` Unit Checks -/

theorem test_slice_split_join (dq : Dfrac) (ptr : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) :
    (RustSliceOwn dq ptr (BitVec.ofNat 64 bs1.length) bs1 ∗
      RustSliceOwn dq (ptr + BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 bs2.length) bs2) ⊢
      RustSliceOwn dq ptr (BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs2.length) (bs1 ++ bs2) :=
  RustSliceOwn.join

theorem test_slice_subslice_discarded (ptr len : BitVec 64) (bs : List (BitVec 8))
    (off subLen : Nat) (hsub : off + subLen ≤ bs.length) :
    RustSliceOwn .discarded ptr len bs ⊢
      RustSliceOwn .discarded (ptr + BitVec.ofNat 64 off) (BitVec.ofNat 64 subLen)
        ((bs.drop off).take subLen) :=
  RustSliceOwn.subslice_discarded off subLen hsub

theorem test_slice_dangling_align_one :
    emp ⊢ RustSliceOwn .full 1#64 0#64 [] :=
  RustSliceOwn.empty_intro .full (by decide) (by decide)

theorem test_string_new_empty (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ RustStringBufOwn block 0 1#64 [] :=
  RustStringBufOwn.new_dangling block

theorem test_string_literal_utf8 :
    IsValidUtf8Bytes (stringUtf8Bytes "alpha-widget") :=
  isValidUtf8Bytes_stringUtf8Bytes "alpha-widget"

theorem test_cap_max_niche_some_branch (block : BitVec 64 → Nat → SepProp)
    (slotAddr capWord : BitVec 64) (opt : Option (List (BitVec 8)))
    (hncmn : ConditionHolds .EQ (addPState capWord 1#64) = false) :
    (ptsTo slotAddr .full (Arm64.leBytes64 capWord) ∗
      NicheOptionVecCapMaxRest block slotAddr opt capWord) ⊢
      ∃ₛ bs cap ptr,
        ⌜opt = some bs ∧ capWord = BitVec.ofNat 64 cap⌝ ∗
        RustVecAtPtr block slotAddr cap ptr bs := by
  rw [conditionHolds_EQ_addPState] at hncmn
  exact NicheOptionVecCapMaxAt.is_some_of_cmn_one_ne hncmn

theorem test_cap_max_niche_none_branch (block : BitVec 64 → Nat → SepProp)
    (slotAddr capWord : BitVec 64) (opt : Option (List (BitVec 8)))
    (hcmn : ConditionHolds .EQ (addPState capWord 1#64) = true) :
    (ptsTo slotAddr .full (Arm64.leBytes64 capWord) ∗
      NicheOptionVecCapMaxRest block slotAddr opt capWord) ⊢
      (⌜opt = none ∧ capWord = 0xffff_ffff_ffff_ffff#64⌝ ∗
        NicheNoneSlotAt 24 0 0xffff_ffff_ffff_ffff#64 slotAddr) := by
  rw [conditionHolds_EQ_addPState] at hcmn
  exact NicheOptionVecCapMaxAt.is_none_of_cmn_one_eq hcmn

/-! ## 2. Positive Test 1: `RustVecOwn` Signed `sgt 0` & `drop_in_place<Option<Vec<u8>>>` -/

/-- Mock allocator deallocation contract: `mock_dealloc(ptr, cap, align=1)` consumes
    `ptsToUninit ptr cap ∗ block ptr cap ∗ heapInv` and restores `heapInv`. -/
def mockRustDeallocSpec (heapInv : SepProp) (block : BitVec 64 → Nat → SepProp) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜0 < rb.x1.toNat ∧ rb.x2 = 1#64⌝ ∗
    ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heapInv
  post := fun _ _ => heapInv

/-- Reclaim three adjacent 8-byte `Vec` header words `[cap, ptr, len]` into `ptsToUninit addr 24`. -/
private theorem reclaim_vec_hdr_24 (addr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    (ptsTo addr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (addr + 8#64) .full (Arm64.leBytes64 ptr) ∗
      ptsTo (addr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 len))) ⊢
      |==> ptsToUninit addr 24 := by
  rw [← ptsTo_rustVecBytes_split]
  exact rustVecSlot_reclaim_uninit addr cap ptr len

/-- Reclaim initialized prefix `ptsTo ptr .full bs` + uninitialized tail into `ptsToUninit ptr cap`. -/
private theorem reclaim_vec_buf_to_uninit (ptr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans
    (Entails.trans
      (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
      (bupd_frame_r (ptsToUninit ptr bs.length)
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)))) ?_
  apply bupd_mono
  rw [← ptsToUninit_add (by omega)]
  have hsum : bs.length + (cap - bs.length) = cap := by omega
  rw [hsum]
  exact Entails.rfl

/-- Synthetic AArch64 `drop_in_place<Option<Vec<u8>>>`:
    uses `rustc`'s signed pointer niche test (`ldr x8, [x0, #8]; cmp x8, #0; b.le .Lskip`),
    followed by `ldr x1, [x0]; cbz x1, .Lskip` for zero-capacity vectors, and calls
    `__test_mock_dealloc(ptr, cap, 1)` when `Some` has `0 < cap`. -/
@[expose] def dropOptionVecAtom : CodeAtom :=
  { id := { unit := "rust_repr_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xf9400408#32, -- 0x00: ldr x8, [x0, #8]
      0xf100011f#32, -- 0x04: cmp x8, #0
      0x5400016d#32, -- 0x08: b.le .Lskip (+0x34)
      0xf9400001#32, -- 0x0c: ldr x1, [x0]
      0xb4000121#32, -- 0x10: cbz x1, .Lskip (+0x34)
      0xd10043ff#32, -- 0x14: sub sp, sp, #16
      0xa9007bf3#32, -- 0x18: stp x19, x30, [sp]
      0xaa0003f3#32, -- 0x1c: mov x19, x0
      0xaa0803e0#32, -- 0x20: mov x0, x8
      0xd2800022#32, -- 0x24: mov x2, #1
      0x94000000#32, -- 0x28: bl  __test_mock_dealloc
      0xa9407bf3#32, -- 0x2c: ldp x19, x30, [sp]
      0x910043ff#32, -- 0x30: add sp, sp, #16
      0xd65f03c0#32  -- 0x34: ret (.Lskip)
    ]
    relocs := [
      { offset := 0x28, kind := .call26, target := .sym "__test_mock_dealloc" false, addend := 0 }
    ] }

theorem test_drop_option_vec_sgt_zero_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (heapInv : SepProp) (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8)))
    (hdealloc : AbiCallOk onExit (pl.symAddr "__test_mock_dealloc")
      (CodeAtomLoaded dropOptionVecAtom pl) (mockRustDeallocSpec heapInv block))
    (hven : pl.veneerAt dropOptionVecAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr dropOptionVecAtom.id)
      (CodeAtomLoaded dropOptionVecAtom pl)
      (drop_option_vec_spec heapInv block opt 16) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [drop_option_vec_spec, dropInPlaceSpec]
  sep_apply NicheOptionVecPtrAt.extract_ptr_word
  sym_open_inv as ⟨ptrWord⟩
  sym_block to 0x08
  sym_branch hle
  · -- Taken (`b.le`): `ptrWord.sle 0#64 = true` forces `opt = none`!
    sep_apply (NicheOptionVecPtrAt.is_none_of_sle_zero hle)
    sym_open_inv as ⟨_hopt, _hpw⟩
    sep_apply (NicheNoneSlotAt.reclaim_uninit (totalSize := 24) (nicheOff := 8)
      (noneTag := 0#64) (slotAddr := rb.x0) (by decide))
    sym_block
    sym_ret
  · -- Not taken (`¬ b.le`): `(0#64).slt ptrWord = true` forces `opt = some bs`!
    sep_apply (NicheOptionVecPtrAt.is_some_of_sle_zero_false hle)
    sym_open_inv RustVecAtPtr as ⟨bs, cap, _hopt⟩
    sep_rw [ptsTo_rustVecBytes_split]
    by_cases hcap0 : cap = 0
    · -- `Some` with `cap = 0` (e.g. `Vec::new()` with `ptrWord = 1#64`): `cbz x1` skips `dealloc`!
      subst hcap0
      sep_rw [RustVecBufOwn.zero_eq]
      sym_open_inv as ⟨_hbs, _hptr_ne, _hptr_lt⟩
      have hcbz_true : (BitVec.ofNat 64 0 == 0#64) = true := rfl
      sym_block to 0x10
      sym_branch _hcbz
      sep_apply (reclaim_vec_hdr_24 rb.x0 0 ptrWord bs.length)
      sym_step
      sym_ret
    · -- `Some` with `0 < cap`: `cbz x1` falls through and calls `__test_mock_dealloc`!
      have hcap_pos : 0 < cap := Nat.pos_of_ne_zero hcap0
      sep_rw [RustVecBufOwn.pos_eq hcap_pos]
      sym_open_inv as ⟨hbs_le, _hptr_pos, _hptr_va, _hptr_lt, hcap_lt⟩
      have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcbz_false : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [cap_word_beq_zero_iff hcap_lt]
        simp [hcap0]
      sym_block to 0x10
      sym_branch _hcbz
      sym_stack_alloc 16
      sym_block to 0x28
      sep_apply (reclaim_vec_buf_to_uninit ptrWord bs cap hbs_le hcap_lt)
      have hdealloc_pre :
          ptsToUninit ptrWord cap ∗ block ptrWord cap ⊢
            ptsToUninit ptrWord (BitVec.ofNat 64 cap).toNat ∗
              block ptrWord (BitVec.ofNat 64 cap).toNat := by
        rw [hcap_toNat]
        exact Entails.rfl
      sep_apply hdealloc_pre
      sym_call hdealloc
      sym_block to 0x34
      stack_frame join (rb.sp - 16#64)
      sym_stack_free
      sep_apply (reclaim_vec_hdr_24 rb.x0 cap ptrWord bs.length)
      sym_step
      sym_ret

/-! ## 3. Positive Test 2: Cascading Signed-Tag `NicheResultAt` (`-1`, `-2`, `-3`) `?`-Snippet -/

inductive AppError where
  | badHeader
  | truncated
  | badChecksum
  deriving DecidableEq, Repr

@[expose] def appErrEntries : List (NicheTagEntry AppError) :=
  [ nicheErrUnit 24 8 .badHeader   (negNicheTag 1),
    nicheErrUnit 24 8 .truncated   (negNicheTag 2),
    nicheErrUnit 24 8 .badChecksum (negNicheTag 3) ]

theorem test_niche_result_ok_vec_intro (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) :
    RustVecAt block slotAddr bs cap ⊢
      NicheResultAt 24 8 (RustVecAnyCapAt block) appErrEntries slotAddr (.ok bs) := by
  refine NicheResultAt.intro_ok_vec_ptr (by decide) ?_
  intro tag hmem
  simp only [appErrEntries, nicheErrUnit, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide

@[expose] def regErrEntries : List (NicheTagEntry AppError) :=
  [ (AppError.badHeader, negNicheTag 1, fun _ => emp),
    (AppError.truncated, negNicheTag 2, fun _ => emp) ]

theorem test_niche_result_reg_roundtrip :
    emp ⊢ NicheResultReg
      (fun (x0 x1 : BitVec 64) (n : Nat) => ⌜x0.toNat < 2 ^ 63 ∧ x1 = BitVec.ofNat 64 n⌝)
      regErrEntries
      (negNicheTag 2) 0#64 (.error AppError.truncated) .x0 :=
  NicheResultReg.intro_err (errEntries := regErrEntries) ⟨1, by decide⟩ (by decide) rfl

/-- Synthetic AArch64 `?`-operator snippet dispatching on `Result<Vec<u8>, AppError>` at `x0`:
    checks `tag` at `x0 + 8` against `-1`, `-2`, `-3` via `cmn x8, #k; b.eq`, returning
    `bs.length` on `Ok(bs)` and `101` / `102` / `103` on the three `AppError` variants. -/
@[expose] def tryUnwrapLenAtom : CodeAtom :=
  { id := { unit := "rust_repr_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0xf9400408#32, -- 0x00: ldr x8, [x0, #8]
      0xb100051f#32, -- 0x04: cmn x8, #1
      0x540000e0#32, -- 0x08: b.eq .Lbad_hdr (+0x24)
      0xb100091f#32, -- 0x0c: cmn x8, #2
      0x540000e0#32, -- 0x10: b.eq .Ltrunc (+0x2c)
      0xb1000d1f#32, -- 0x14: cmn x8, #3
      0x540000e0#32, -- 0x18: b.eq .Lbad_csum (+0x34)
      0xf9400800#32, -- 0x1c: ldr x0, [x0, #16]
      0xd65f03c0#32, -- 0x20: ret
      0xd2800ca0#32, -- 0x24: mov x0, #101 (.Lbad_hdr)
      0xd65f03c0#32, -- 0x28: ret
      0xd2800cc0#32, -- 0x2c: mov x0, #102 (.Ltrunc)
      0xd65f03c0#32, -- 0x30: ret
      0xd2800ce0#32, -- 0x34: mov x0, #103 (.Lbad_csum)
      0xd65f03c0#32  -- 0x38: ret
    ] }

@[expose] def expectedTryCode (res : Except AppError (List (BitVec 8))) : BitVec 64 :=
  match res with
  | .ok bs               => BitVec.ofNat 64 bs.length
  | .error .badHeader    => 101#64
  | .error .truncated    => 102#64
  | .error .badChecksum  => 103#64

@[expose] def expectedTrySlotPost (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (res : Except AppError (List (BitVec 8))) : SepProp :=
  match res with
  | .ok bs    => RustVecAnyCapAt block slotAddr bs
  | .error _  => ptsToUninit slotAddr 24

theorem test_cascading_niche_result_try_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp)
    (rb0 : MachineRegs) (res : Except AppError (List (BitVec 8))) :
    Reaches onExit (pl.atomAddr tryUnwrapLenAtom.id)
      (CodeAtomLoaded tryUnwrapLenAtom pl ∗ regsOwn rb0 ∗
        NicheResultAt 24 8 (RustVecAnyCapAt block) appErrEntries rb0.x0 res)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ⌜rb'.x0 = expectedTryCode res⌝ ∗
          expectedTrySlotPost block rb0.x0 res) := by
  norm_regs
  sep_apply extract_tag_u64
  sym_open_inv as ⟨tag⟩
  sym_block to 0x08
  sym_branch h1
  · -- `tag == -1` (`.badHeader`)
    rw [cmn_eq_iff_eq_negNicheTag tag 1] at h1
    have htag1 : tag = negNicheTag 1 := eq_of_beq h1
    sep_apply (is_err_of_tag_eq (errEntries := appErrEntries) ⟨0, by decide⟩ htag1)
    simp only [appErrEntries, nicheErrUnit, Fin.getElem_fin, List.getElem_cons_zero]
    sym_open_inv as ⟨hres⟩
    subst hres
    dsimp only [expectedTryCode, expectedTrySlotPost]
    sep_apply (uninitAroundTag_reclaim_uninit (totalSize := 24) (tagOff := 8)
      (tag := negNicheTag 1) (slotAddr := rb0.x0) (by decide) (by decide))
    sym_block
    sym_ret
  · -- `tag ≠ -1`: test `-2`
    rw [cmn_eq_iff_eq_negNicheTag tag 1] at h1
    have hne1 : tag ≠ negNicheTag 1 := ne_of_beq_false h1
    sym_block to 0x10
    sym_branch h2
    · -- `tag == -2` (`.truncated`)
      rw [cmn_eq_iff_eq_negNicheTag tag 2] at h2
      have htag2 : tag = negNicheTag 2 := eq_of_beq h2
      sep_apply (is_err_of_tag_eq (errEntries := appErrEntries) ⟨1, by decide⟩ htag2)
      simp only [appErrEntries, nicheErrUnit, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
      sym_open_inv as ⟨hres⟩
      subst hres
      dsimp only [expectedTryCode, expectedTrySlotPost]
      sep_apply (uninitAroundTag_reclaim_uninit (totalSize := 24) (tagOff := 8)
        (tag := negNicheTag 2) (slotAddr := rb0.x0) (by decide) (by decide))
      sym_block
      sym_ret
    · -- `tag ≠ -2`: test `-3`
      rw [cmn_eq_iff_eq_negNicheTag tag 2] at h2
      have hne2 : tag ≠ negNicheTag 2 := ne_of_beq_false h2
      sym_block to 0x18
      sym_branch h3
      · -- `tag == -3` (`.badChecksum`)
        rw [cmn_eq_iff_eq_negNicheTag tag 3] at h3
        have htag3 : tag = negNicheTag 3 := eq_of_beq h3
        sep_apply (is_err_of_tag_eq (errEntries := appErrEntries) ⟨2, by decide⟩ htag3)
        simp only [appErrEntries, nicheErrUnit, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        sym_open_inv as ⟨hres⟩
        subst hres
        dsimp only [expectedTryCode, expectedTrySlotPost]
        sep_apply (uninitAroundTag_reclaim_uninit (totalSize := 24) (tagOff := 8)
          (tag := negNicheTag 3) (slotAddr := rb0.x0) (by decide) (by decide))
        sym_block
        sym_ret
      · -- `tag ∉ [-1, -2, -3]` -> `Ok(bs)`!
        rw [cmn_eq_iff_eq_negNicheTag tag 3] at h3
        have hne3 : tag ≠ negNicheTag 3 := ne_of_beq_false h3
        have hnot_err : tag ∉ appErrEntries.map (·.2.1) := by
          simp only [appErrEntries, nicheErrUnit, List.map, List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · exact hne1 h
          · exact hne2 h
          · exact hne3 h
        sep_apply (is_ok_of_tag_not_in_errs (errEntries := appErrEntries) hnot_err)
        sym_open_inv RustVecAnyCapAt as ⟨bs, cap, hres⟩
        subst hres
        dsimp only [expectedTryCode, expectedTrySlotPost]
        sym_open_inv RustVecAt as ⟨ptr⟩
        unfold RustVecAtPtr
        sep_rw [ptsTo_rustVecBytes_split]
        sym_block to 0x20
        sep_rw [← ptsTo_rustVecBytes_split]
        sym_step
        sym_pack_post unfold [RustVecAnyCapAt, RustVecAt, RustVecAtPtr] [cap, ptr]

/-! ## 4. `SretSlotOwn` & `drop_noop_ret_ok` Positive Checks -/

@[expose] def dropNoopRetAtom : CodeAtom :=
  { id := { unit := "rust_repr_test.o", idx := 3 }
    align := 4
    bytes := wordsToBytes [0xd65f03c0#32] } -- ret

theorem test_drop_noop_ret_stub_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (v : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr dropNoopRetAtom.id)
      (CodeAtomLoaded dropNoopRetAtom pl)
      (drop_noop_spec 8 (fun addr => ptsTo addr .full (Arm64.leBytes64 v)) 0) :=
  drop_noop_ret_ok Entails.rfl (by decide) (by decide) (by decide) (by decide) fun addr => by
    have hlen : (Arm64.leBytes64 v).length = 8 := by simp
    rw [← hlen]
    exact ptsTo_uninit_of_full addr (Arm64.leBytes64 v)

theorem test_sret_slot_spec_framing (rep : BitVec 64 → Nat → SepProp) :
    (sretSlotSpec 16 24 (fun _ => emp) rep (fun rb _ => rb.x0.toNat)).FrameX16 ∧
    (sretSlotSpec 16 24 (fun _ => emp) rep (fun rb _ => rb.x0.toNat)).FrameX30 :=
  ⟨sretSlotSpec_frameX16, sretSlotSpec_frameX30⟩

/-! ## 5. Positive Test 3: 4-Way PC-Relative `.rodata` Jump-Table Dispatch -/

/-- 4-entry signed 1-byte `.rodata` jump table with negative (`-2 = 0xfe`), zero (`0`),
    and positive (`+2`, `+4`) offsets relative to `.Lanchor = 0x20`. -/
@[expose] def jumpTableAtom : ObjDataAtom :=
  { id := { unit := "rust_repr_test.o", idx := 4 }
    kind := .rodata
    align := 4
    size := 4
    bytes := [0xfe#8, 0x00#8, 0x02#8, 0x04#8]
    relocs := [] }

@[expose] def jumpDispatchAtom : CodeAtom :=
  { id := { unit := "rust_repr_test.o", idx := 5 }
    align := 4
    bytes := wordsToBytes [
      0x90000009#32, -- 0x00: adrp x9, jumpTableAtom
      0x91000129#32, -- 0x04: add  x9, x9, :lo12:jumpTableAtom
      0x38a0692a#32, -- 0x08: ldrsb x10, [x9, x0]
      0x100000a8#32, -- 0x0c: adr  x8, .Lanchor (+0x20)
      0x8b0a0908#32, -- 0x10: add  x8, x8, x10, lsl #2
      0xd61f0100#32, -- 0x14: br   x8
      0xd2800140#32, -- 0x18: mov  x0, #10 (arm 0: 0x20 - 8)
      0xd65f03c0#32, -- 0x1c: ret
      0xd2800280#32, -- 0x20: mov  x0, #20 (arm 1 / .Lanchor: 0x20 + 0)
      0xd65f03c0#32, -- 0x24: ret
      0xd28003c0#32, -- 0x28: mov  x0, #30 (arm 2: 0x20 + 8)
      0xd65f03c0#32, -- 0x2c: ret
      0xd2800500#32, -- 0x30: mov  x0, #40 (arm 3: 0x20 + 16)
      0xd65f03c0#32  -- 0x34: ret
    ]
    relocs := [
      { offset := 0x00, kind := .adrpHi21, target := .atom jumpTableAtom.id 0, addend := 0 },
      { offset := 0x04, kind := .addLo12,  target := .atom jumpTableAtom.id 0, addend := 0 }
    ] }

@[expose] def jumpExpectedOffs : List Nat := [0x18, 0x20, 0x28, 0x30]

theorem test_check_jump_table_targets :
    checkJumpTableTargets jumpDispatchAtom jumpTableAtom 0 1 true 0x20 jumpExpectedOffs = true := by
  decide

/-- Symbolic `step_br_table_in_ctx` test for arbitrary bounded `idx < 4`. -/
theorem test_step_br_table_symbolic
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (idx : Nat) (hidx : idx < jumpExpectedOffs.length)
    (entryVal : BitVec 64)
    (hentry : readJumpTableEntry jumpTableAtom 0 1 true idx = some entryVal)
    (hx8 : rb.x8 = (pl.atomAddr jumpDispatchAtom.id + 0x20#64) + (entryVal <<< 2))
    (post : BitVec 64 → SepProp)
    (hcont : Reaches onExit
      (pl.atomAddr jumpDispatchAtom.id + BitVec.ofNat 64 (jumpExpectedOffs[idx]'hidx))
      (CodeAtomLoaded jumpDispatchAtom pl ∗ regsOwn rb ∗ emp) post) :
    Reaches onExit (pl.atomAddr jumpDispatchAtom.id + 0x14#64)
      (CodeAtomLoaded jumpDispatchAtom pl ∗ regsOwn rb ∗ emp) post :=
  step_br_table_in_ctx (.gpr 8#5) Entails.rfl test_check_jump_table_targets
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hidx hentry hx8 hcont

@[expose] def expectedJumpArmResult (idx : Nat) : BitVec 64 :=
  match idx with
  | 0 => 10#64
  | 1 => 20#64
  | 2 => 30#64
  | _ => 40#64

/-- End-to-end 4-way AArch64 `.rodata` jump-table dispatch (`ADRP + ADD :lo12: + LDRSB + ADR + ADD lsl #2 + BR`)
    proved end-to-end with `sym_br_table`. -/
theorem test_jump_table_dispatch_end_to_end
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (hlt : rb0.x0.toNat < 4) :
    Reaches onExit (pl.atomAddr jumpDispatchAtom.id)
      ((CodeAtomLoaded jumpDispatchAtom pl ∗ RODataAtomLoaded jumpTableAtom pl) ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = expectedJumpArmResult rb0.x0.toNat⌝) := by
  norm_regs
  sym_br_table rb0.x0 hlt
  · sym_block; sym_ret
  · sym_block; sym_ret
  · sym_block; sym_ret
  · sym_block; sym_ret

/-! ## 6. Negative `#guard_msgs` Regression Tests -/

-- 6A. Out-of-bounds target offset (`0x200 > jumpDispatchAtom.bytes.length`) rejected by `checkJumpTableTargets`
/--
error: Tactic `decide` proved that the proposition
  checkJumpTableTargets jumpDispatchAtom jumpTableAtom 0 1 true 32 [24, 32, 40, 512] = true
is false
-/
#guard_msgs in
example :
    checkJumpTableTargets jumpDispatchAtom jumpTableAtom 0 1 true 0x20 [0x18, 0x20, 0x28, 0x200] = true := by
  decide

-- 6B. `case_br_table` rejects a non-`<` hypothesis with a clear diagnostic
/-- error: case_br_table: expected `heq` to have type `<idx>.toNat < <N>` -/
#guard_msgs (substring := true) in
example (x : BitVec 64) (heq : x = 0#64) : True := by
  case_br_table x heq

-- 6C. `case_br_table` rejects a symbolic (non-closed) upper bound `n`
/-- error: case_br_table: upper bound `n` is not a closed `Nat` literal -/
#guard_msgs (substring := true) in
example (x : BitVec 64) (n : Nat) (hlt : x.toNat < n) : True := by
  case_br_table x hlt

end AtomSep.Testing.RustRepr

end
