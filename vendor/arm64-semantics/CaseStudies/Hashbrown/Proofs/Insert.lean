/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.RehashInPlace

/-!
# Machine Verification of `hashbrown_insert` (`CaseStudies.Hashbrown.Proofs.Insert`)

Verifies `hashbrown_insert(&mut map, k, v)` (`hbInsertAtom`, `0x225cf8..0x225e78`, 97 instructions)
against `hbInsertSpec`, parameterized by `hreserve : AbiCallOk ... (reserveRehashOneSpec ...)` so
`Insert.lean` and `ReserveRehash.lean` compile cleanly in parallel:
- Prologue (`+0x00..+0x30`) & `growthLeft == 0` slow path (`+0x13c..+0x160`, `bl reserve_rehash`).
- Shared non-empty body (`+0x34..+0x180`, `entries₁ ≠ []`, `0 < h₁.growthLeft.toNat`):
  - Triangular 8-byte NEON probe loop (`cmeq` key-tag inner loop, `cmlt` first-special-slot tracker
    in `(x13, x11)`, and `cmeq + umaxv` `TAG_EMPTY` termination check).
  - Key-hit overwrite (`+0xdc..+0xe8` via `Pure.SwissTableInv_insert_overwrite`).
  - Vacant-slot insertion (`+0xec..+0x124`, plus `buckets = 4` padding fallback `+0x164..+0x180`
    via `Pure.four_fallback_slot_spec` and `Pure.SwissTableInv_insert_vacant`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-! ## 1. Pure, Address, SIMD, & Stack-Frame Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (k', v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (k', v') :: rest => by
    unfold assocErase cliMapErase
    split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem assocInsert_eq_cliMapInsert (k v : BitVec 64) (m : CliMap) :
    assocInsert k v m = cliMapInsert k v m := by
  unfold assocInsert cliMapInsert
  rw [assocErase_eq_cliMapErase]

private theorem liveTableCost_of_length_eq {e1 e2 : List BucketEntry} (h : e1.length = e2.length) :
    liveTableCost e1 = liveTableCost e2 := by
  unfold liveTableCost
  cases e1 <;> cases e2 <;> simp_all

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    have hassoc : assocLookup key m = some val := (assocLookup_eq_cliMapLookup key m).trans hlook
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hassoc
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _htStep_lt, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ :=
        hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte
          simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]
          rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem sub_add_of_add_eq_zero_ins (a b c d : BitVec 64) (h : c + d = 0#64) :
    (a - b) + d = a - (b + c) := by
  calc
    (a - b) + d = ((a - b) + d + (b + c)) - (b + c) := by rw [BitVec.add_sub_cancel]
    _ = ((a - b) + b + (c + d)) - (b + c) := by
      congr 1
      calc
        (a - b) + d + (b + c) = (a - b) + (d + (b + c)) := by rw [BitVec.add_assoc]
        _ = (a - b) + (b + (c + d)) := by
          congr 1
          rw [BitVec.add_comm d (b + c), BitVec.add_assoc]
        _ = (a - b) + b + (c + d) := by rw [← BitVec.add_assoc]
    _ = a - (b + c) := by rw [BitVec.sub_add_cancel, h, BitVec.add_zero]

private theorem inner_val_addr_eq_ins (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64 = bucketSlotAddr ctrl idx + 8#64 ∧
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + (-8#64) = bucketSlotAddr ctrl idx + 8#64 ∧
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  have _ := hidx
  unfold bucketSlotAddr
  let b := ((BitVec.ofNat 64 idx) <<< 4) + 8#64
  have h16 : b + 8#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    dsimp only [b]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  have rhs_eq : (ctrl - (b + 8#64)) + 8#64 = ctrl - b := by
    have hmid : (ctrl - (b + 8#64)) + (b + 8#64) = ((ctrl - (b + 8#64)) + 8#64) + b := by
      conv => lhs; arg 2; rw [BitVec.add_comm b 8#64]
      rw [← BitVec.add_assoc]
    calc
      (ctrl - (b + 8#64)) + 8#64
        = (((ctrl - (b + 8#64)) + 8#64) + b) - b := by rw [BitVec.add_sub_cancel]
      _ = ((ctrl - (b + 8#64)) + (b + 8#64)) - b := by rw [hmid]
      _ = ctrl - b := by rw [BitVec.sub_add_cancel]
  have hsub8 : (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64 =
      (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + (-8#64) := BitVec.sub_eq_add_neg _ _
  have hneg8 : (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + (-8#64) = ctrl - b :=
    sub_add_of_add_eq_zero_ins ctrl _ 8#64 (-8#64) rfl
  have hlit8 : (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 = ctrl - b :=
    sub_add_of_add_eq_zero_ins ctrl _ 8#64 0xfffffffffffffff8#64 rfl
  rw [← h16, rhs_eq]
  exact ⟨hsub8.trans hneg8, hneg8, hlit8⟩

private theorem and_two_pow_sub_one_eq_ins (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem probeGroupPos_step_succ_ins (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    let pos := probeGroupPos hash (2 ^ k) step
    (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  intro pos
  rw [and_two_pow_sub_one_eq_ins _ hk]
  congr 1
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
  have htoNat :
      (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos).toNat =
        pos + 8 * (step + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [htoNat]
  unfold pos probeGroupPos
  rw [Nat.mod_add_mod, Nat.add_assoc]
  congr 1; congr 1
  have htri : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + 8 * (step + 1) := by
    simp only [Nat.left_distrib, Nat.right_distrib]; omega
  exact htri.symm

private theorem packMask8_congr_ins (p q : Nat → Bool) (h : ∀ i : Nat, i < 8 → p i = q i) :
    packMask8 p = packMask8 q := by
  unfold packMask8
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem dup_h2Tag_eq_ins (tag : BitVec 8) :
    ((tag.zeroExtend 64).zeroExtend 128) &&& 0xff#128 = tag.zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : tag.toNat < 256 := tag.isLt
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
  have hm : (0xff#128 : BitVec 128).toNat = 255 := rfl
  rw [hm, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

attribute [local simp]
  reserveRehashOneSpec_frameX16 reserveRehashOneSpec_frameX30
  hbInsertSpec_frameX16 hbInsertSpec_frameX30

set_option maxRecDepth 8192

/-- `+0x98: cmlt v3.8b, v2.8b, #0` in `hbInsertAtom`. -/
private theorem step_insert_cmlt_0x98 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hcont : Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x9c)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v3 := Pure.pureCmltZero8b rb.simd.v2 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x98)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v2_to_v3 0x98 hctx (hcont := hcont)

/-- `+0xb8: umaxv b2, v2.8b` in `hbInsertAtom`. -/
private theorem step_insert_umaxv_0xb8 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hcont : Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xbc)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v2 := Pure.pureUmaxv8b rb.simd.v2 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xb8)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_umaxv8b_v2 0xb8 hctx (hcont := hcont)

/-- `+0x168: cmlt v0.8b, v0.8b, #0` in `hbInsertAtom`. -/
private theorem step_insert_cmlt_0x168 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hcont : Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x16c)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x168)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x168 hctx (hcont := hcont)

/-- Callee-saved registers NOT spilled in `hashbrown_insert`'s 64-byte stack frame (`x24..x28`, `d8..d15`). -/
private structure InsertUnsavedPreserved (rb0 rb : MachineRegs) : Prop where
  x24_eq : rb.x24 = rb0.x24 := by rfl
  x25_eq : rb.x25 = rb0.x25 := by rfl
  x26_eq : rb.x26 = rb0.x26 := by rfl
  x27_eq : rb.x27 = rb0.x27 := by rfl
  x28_eq : rb.x28 = rb0.x28 := by rfl
  d8_eq  : rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64  := by rfl
  d9_eq  : rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64  := by rfl
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by rfl
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by rfl
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by rfl
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by rfl
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by rfl
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by rfl

private theorem insertUnsaved_trans {a b c : MachineRegs}
    (h1 : InsertUnsavedPreserved a b) (h2 : InsertUnsavedPreserved b c) :
    InsertUnsavedPreserved a c :=
  { x24_eq := h2.x24_eq.trans h1.x24_eq, x25_eq := h2.x25_eq.trans h1.x25_eq
    x26_eq := h2.x26_eq.trans h1.x26_eq, x27_eq := h2.x27_eq.trans h1.x27_eq
    x28_eq := h2.x28_eq.trans h1.x28_eq
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

/-- 64-byte saved-register stack frame established by `hashbrown_insert`'s prologue (`+0x00..+0x0c`). -/
private def insertSavedStackOwn (rb0 : MachineRegs) : SepProp :=
  let sp1 := rb0.sp - 64#64
  ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x23) ∗
  ptsToUninit (sp1 + 24#64) 8 ∗
  ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private def insertResOk (res : Option (BitVec 64)) (rb' : MachineRegs) : Prop :=
  match res with
  | some oldV => rb'.x0 = 1#64 ∧ rb'.x1 = oldV
  | none => rb'.x0 = 0#64

private abbrev insertExitPost (rb0 : MachineRegs) (stackExtra : Nat)
    (res : Option (BitVec 64)) (Q : SepProp) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp (64 + stackExtra) ∗
      ⌜insertResOk res rb'⌝ ∗
      Q

/-- Shared epilogue (`+0x128..+0x138`: `ldp x20,x19; ldr x23; ldp x22,x21; ldp x29,x30,[sp],#0x40; ret`). -/
private theorem insert_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Q : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat) (res : Option (BitVec 64))
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hres : insertResOk res rb) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x128)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        Q)
      (insertExitPost rb0 stackExtra res Q) := by
  have hsp_lt : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
  have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
  have hsub_toNat : (rb0.sp - 64#64).toNat = rb0.sp.toNat - 64 := by
    have hle : (64#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def, h64]; omega
    rw [BitVec.toNat_sub_of_le hle, h64]
  have hsp1_al : (rb0.sp - 64#64).toNat % 16 = 0 := by omega
  have hsp1_bnd : (rb0.sp - 64#64).toNat + 64 ≤ 2 ^ 64 := by omega
  have hx24 := hunsaved.x24_eq; have hx25 := hunsaved.x25_eq
  have hx26 := hunsaved.x26_eq; have hx27 := hunsaved.x27_eq; have hx28 := hunsaved.x28_eq
  have hrb_norm :
      rb = { rb with
        sp := rb0.sp - 64#64,
        x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28 } := by
    cases rb; simp only at hrb_sp hx24 hx25 hx26 hx27 hx28
    subst hrb_sp hx24 hx25 hx26 hx27 hx28; rfl
  have hd8 := hunsaved.d8_eq; have hd9 := hunsaved.d9_eq
  have hd10 := hunsaved.d10_eq; have hd11 := hunsaved.d11_eq
  have hd12 := hunsaved.d12_eq; have hd13 := hunsaved.d13_eq
  have hd14 := hunsaved.d14_eq; have hd15 := hunsaved.d15_eq
  unfold insertSavedStackOwn
  dsimp only
  conv => arg 3; rw [hrb_norm]
  sym_steps 4
  sym_stack_free
  rw [show stackExtra + 64 = 64 + stackExtra by omega]
  sym_ret

/-! ## 2. Overwrite & Vacant-Slot Exit Tails (`+0xdc..+0x124`, `+0x164..+0x180`) -/

private def insertBodyRes (mapPtr ctrl key val : BitVec 64) (k : Nat)
    (entries₁ : List BucketEntry) (mapM : CliMap) (frame : SepProp) : SepProp :=
  ∃ₛ (entries' : List BucketEntry) (gl' items' : BitVec 64),
    ⌜entries'.length = 2 ^ k ∧
      entries'.countP BucketEntry.isDeleted ≤ entries₁.countP BucketEntry.isDeleted ∧
      gl' = BitVec.ofNat 64 gl'.toNat ∧
      items' = BitVec.ofNat 64 items'.toNat ∧
      SwissTableInv entries' gl'.toNat items'.toNat ∧
      RefinesAssocMap entries' (cliMapInsert key val mapM)⌝ ∗
    ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
    TableBucketsOwn ctrl entries' ∗
    ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)) ∗
    frame

private abbrev insertLoopPost (rb0 : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val : BitVec 64) (k : Nat)
    (entries₁ : List BucketEntry) (mapM : CliMap) (frame : SepProp) :
    BitVec 64 → SepProp :=
  insertExitPost rb0 stackExtra (cliMapLookup key mapM)
    (insertBodyRes mapPtr ctrl key val k entries₁ mapM frame)

/-- Key-hit overwrite tail (`+0xdc..+0xe8`: `ldur x1,[x16,#-8]; mov w0,#1; stur x2,[x16,#-8]; b +0x128`). -/
private theorem insert_overwrite_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val oldV h₁_gl h₁_items : BitVec 64)
    (k idx : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hidx_lt : idx < 2 ^ k)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_va : ctrl.toNat ≤ 2 ^ 64)
    (hgl_bv : h₁_gl = BitVec.ofNat 64 h₁_gl.toNat)
    (hitems_bv : h₁_items = BitVec.ofNat 64 h₁_items.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hfull : entries₁[idx]? = some (.full key oldV))
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx2 : rb.x2 = val)
    (hx16 : rb.x16 = ctrl - ((BitVec.ofNat 64 idx) <<< 4)) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xdc)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame)
      (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  have _ := hk2
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  obtain ⟨hass_some, hinv', href_ass, hlen', hdel_eq, hctrl_map⟩ :=
    SwissTableInv_insert_overwrite hinv href hfull
  have hlook : cliMapLookup key mapM = some oldV :=
    (assocLookup_eq_cliMapLookup key mapM).symm.trans hass_some
  have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
    assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
  have hidx_len : idx < entries₁.length := by omega
  have hget_full : entries₁[idx]'hidx_len = .full key oldV :=
    Option.some.inj ((List.getElem?_eq_getElem hidx_len).symm.trans hfull)
  have hslot_focus := tableBucketsOwn_focus ctrl entries₁ hidx_len
  rw [hget_full] at hslot_focus
  dsimp only [BucketSlotOwn] at hslot_focus
  have hslot_va : (bucketSlotAddr ctrl idx).toNat + 16 ≤ 2 ^ 64 :=
    bucketSlotAddr_va_bound hidx_lt hctrl_lo hctrl_va
  have hpair_split := ptsTo16_split_u64_pair (bucketSlotAddr ctrl idx) key oldV hslot_va
  have hval_addr :
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 oldV) =
        ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64) .full (leBytes64 oldV) := by
    rw [(inner_val_addr_eq_ins ctrl (show idx < 2 ^ 30 by omega)).1]
  have hrb_norm :
      rb = { rb with x2 := val, x16 := ctrl - ((BitVec.ofNat 64 idx) <<< 4) } := by
    cases rb; simp only at hx2 hx16; subst hx2 hx16; rfl
  conv => arg 3; rw [hrb_norm, hslot_focus, hpair_split, hval_addr]
  -- `+0xdc: ldur x1, [x16, #-8]; +0xe0: mov w0, #1; +0xe4: stur x2, [x16, #-8]; +0xe8: b +0x128`
  sym_steps 4
  let entries' := entries₁.set idx (.full key val)
  have hval_addr' :
      ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64) .full (leBytes64 val) =
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 val) := by
    rw [(inner_val_addr_eq_ins ctrl (show idx < 2 ^ 30 by omega)).1]
  have hpair_merge := (ptsTo16_split_u64_pair (bucketSlotAddr ctrl idx) key val hslot_va).symm
  have hunfocus := tableBucketsOwn_unfocus ctrl entries₁ hidx_len (.full key val)
  dsimp only [BucketSlotOwn] at hunfocus
  have hmem_pack : ∀ r1 : MachineRegs,
      (ctx ∗ regsOwn r1 ∗
        ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64) .full (leBytes64 val) ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
        TableBucketsHole ctrl entries₁ idx entries₁.length ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame) ⊢
      (ctx ∗ regsOwn r1 ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        insertBodyRes mapPtr ctrl key val k entries₁ mapM frame) := by
    intro r1
    have hrearr :
        (ctx ∗ regsOwn r1 ∗
          ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 8#64) .full (leBytes64 val) ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
          TableBucketsHole ctrl entries₁ idx entries₁.length ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
          frame) =
        (ctx ∗ regsOwn r1 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
            ((ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
                ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 val)) ∗
              TableBucketsHole ctrl entries₁ idx entries₁.length) ∗
            ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)) ∗
            frame)) := by
      rw [hval_addr', ← hctrl_map]; ac_rfl
    rw [hrearr, hpair_merge, hunfocus]
    refine sepConj_mono_right ctx
      (sepConj_mono_right (regsOwn r1)
        (sepConj_mono_right (insertSavedStackOwn rb0)
          (sepConj_mono_right (StackBelow (rb0.sp - 64#64) stackExtra) ?_)))
    unfold insertBodyRes
    refine Entails.trans ?_ (sepExists_intro _ entries')
    refine Entails.trans ?_ (sepExists_intro _ h₁_gl)
    refine Entails.trans ?_ (sepExists_intro _ h₁_items)
    exact pure_sepConj_intro_left
      ⟨hlen'.trans hlen, Nat.le_of_eq hdel_eq, hgl_bv, hitems_bv, hinv', href'⟩ Entails.rfl
  refine Reaches.mono_pre (hmem_pack _) ?_
  unfold insertLoopPost
  rw [hlook]
  exact insert_epilogue_ok rb0 _ stackExtra (some oldV) hcode hsp_al hsp_bnd hrb_sp
    (insertUnsaved_trans hunsaved {}) ⟨rfl, rfl⟩

/-- Vacant-slot write tail (`+0xf4..+0x124`: `set_ctrl`, `stp (key, val)`, header `growthLeft`/`items`
    update, `mov x0, xzr`, and fallthrough into `insert_epilogue_ok` at `+0x128`). -/
private theorem insert_vacant_write_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k idx : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hidx_lt : idx < 2 ^ k)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_bnd : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hgrow : 0 < h₁_gl.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hmiss : cliMapLookup key mapM = none)
    (hspec : (entries₁[idx]'(by omega)).isSpecial = true)
    (hreach :
      entries₁.length = 4 ∨
      ∃ step lane : Nat,
        step < entries₁.length ∧
        lane < 8 ∧
        (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY))
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = key)
    (hx2 : rb.x2 = val)
    (hx8 : rb.x8 = (h2Tag key).zeroExtend 64)
    (hx9 : rb.x9 = ctrl)
    (hx10 : rb.x10 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx11 : rb.x11 = BitVec.ofNat 64 idx)
    (hx12_and : rb.x12 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xf4)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame)
      (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hidx_len : idx < entries₁.length := by omega
  have hass_miss : assocLookup key mapM = none :=
    (assocLookup_eq_cliMapLookup key mapM).trans hmiss
  obtain ⟨hinv', href_ass, hlen', hdel_eq, _hmir_eq⟩ :=
    SwissTableInv_insert_vacant hinv href hgrow hass_miss hidx_len hspec hreach
  have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
    assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
  have hdel' : (entries₁.set idx (.full key val)).countP BucketEntry.isDeleted ≤
      entries₁.countP BucketEntry.isDeleted := by omega
  have hitems_ub : h₁_items.toNat < 2 ^ 30 := by
    rcases hinv with ⟨hnil, _⟩ | ⟨k', hk2', hk30', _, hitems_eq, hcap_eq, _⟩
    · simp [hnil] at hlen; have := Nat.two_pow_pos k; omega
    · have hp : 2 ^ k' ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30'
      have hfc := fullCapacity_lt_pow2 hk2'
      omega
  let bs := mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)
  have hbs_len : bs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
  have hf1 := ptsTo_focus_u8 ctrl .full bs (off := idx)
    (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
  have hrb_norm :
      rb = { rb with
        x0 := mapPtr, x1 := key, x2 := val,
        x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
        x10 := BitVec.ofNat 64 (2 ^ k - 1), x11 := BitVec.ofNat 64 idx } := by
    cases rb; simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx11
    subst hx0 hx1 hx2 hx8 hx9 hx10 hx11; rfl
  conv =>
    arg 3
    rw [hrb_norm,
        show mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte) = bs from rfl,
        hf1]
  -- `+0xf4: sub x14, x11, #8; +0xf8: and x12, x12, #1; +0xfc: strb w8, [x9, x11]`
  sym_steps 3
  have htag_tr : ((h2Tag key).zeroExtend 64 : BitVec 64).truncate 8 = h2Tag key := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  let bs1 := bs.set idx (h2Tag key)
  have hbs1_len : bs1.length = 2 ^ k + 8 := by simp [bs1, hbs_len]
  have hu1 := ptsTo_unfocus_u8 ctrl .full bs (h2Tag key) (off := idx)
    (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
  let mOff := mirrorWriteOffset (2 ^ k) idx
  have hmOff_lt : mOff < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
  have hf2 := ptsTo_focus_u8 ctrl .full bs1 (off := mOff)
    (by rw [hbs1_len]; omega) (by rw [hbs1_len]; omega)
  have h16_lt : mapPtr.toNat + 16 < 2 ^ 64 := by omega
  have h16_al : (mapPtr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  have h16_bnd : (mapPtr + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  -- `+0x100: and x10, x14, x10; +0x104: ldp x15, x14, [x0, #0x10];`
  -- `+0x108: add x10, x9, x10; +0x10c: sub x9, x9, x11, lsl #4`
  sym_steps 4
  have hmir_addr := mirror_write_addr_eq ctrl (idx := idx) hk30
  have hprep_strb2 : ∀ r1 : MachineRegs,
      (ctx ∗ regsOwn r1 ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        ptsTo (ctrl + BitVec.ofNat 64 idx) .full [((h2Tag key).zeroExtend 64 : BitVec 64).truncate 8] ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsToSliceHole ctrl .full bs idx 1 ∗
        frame) =
      (ctx ∗ regsOwn r1 ∗
        ptsTo ((ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1))) + 8#64) .full
          [bs1[mOff]'(by rw [hbs1_len]; omega)] ∗
        ptsToSliceHole ctrl .full bs1 mOff 1 ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        TableBucketsOwn ctrl entries₁ ∗
        frame) := by
    intro r1
    rw [htag_tr]
    have hc1 :
        (ctx ∗ regsOwn r1 ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          ptsTo (ctrl + BitVec.ofNat 64 idx) .full [h2Tag key] ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsToSliceHole ctrl .full bs idx 1 ∗
          frame) =
        (ctx ∗ regsOwn r1 ∗
          (ptsTo (ctrl + BitVec.ofNat 64 idx) .full [h2Tag key] ∗
            ptsToSliceHole ctrl .full bs idx 1) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          TableBucketsOwn ctrl entries₁ ∗
          frame) := by ac_rfl
    rw [hc1, hu1]
    change (ctx ∗ regsOwn r1 ∗ ptsTo ctrl .full bs1 ∗ _) = _
    rw [hf2, hmir_addr]
    ac_rfl
  rw [hprep_strb2]
  -- `+0x110: strb w8, [x10, #8]; +0x114: sub x8, x15, x12; +0x118: add x10, x14, #1`
  sym_steps 3
  -- Focus special slot `idx` (`ptsToUninit (bucketSlotAddr ctrl idx) 16`) for `+0x11c: stp x1, x2, [x9, #-0x10]`
  have hslot_focus := tableBucketsOwn_focus ctrl entries₁ hidx_len
  have hslot_uninit : BucketSlotOwn (bucketSlotAddr ctrl idx) (entries₁[idx]'hidx_len) =
      ptsToUninit (bucketSlotAddr ctrl idx) 16 := by
    cases he : entries₁[idx]'hidx_len with
    | empty => rfl
    | deleted => rfl
    | full _ _ => rw [he] at hspec; exact Bool.noConfusion hspec
  rw [hslot_uninit] at hslot_focus
  have hslot_sub := (slot_addr_sub_16_eq ctrl (idx := idx) (show idx < 2 ^ 30 by omega)).1
  have hslot_va : (bucketSlotAddr ctrl idx).toNat + 16 ≤ 2 ^ 64 :=
    bucketSlotAddr_va_bound hidx_lt hctrl_lo (by omega)
  have hu2 := ptsTo_unfocus_u8 ctrl .full bs1 (h2Tag key) (off := mOff)
    (by rw [hbs1_len]; omega) (by rw [hbs1_len]; omega)
  have hmir_final :
      bs1.set mOff (h2Tag key) =
        mirrorCtrlBytes (2 ^ k) ((entries₁.set idx (.full key val)).map BucketEntry.ctrlByte) :=
    mirrorCtrlBytes_set_entry (.full key val) hk2 hk30 hlen hidx_lt
  conv =>
    arg 3
    rw [htag_tr, hmir_addr, hslot_focus, ← hslot_sub]
  -- `+0x11c: stp x1, x2, [x9, #-0x10]; +0x120: stp x8, x10, [x0, #0x10]; +0x124: mov x0, xzr`
  sym_steps 3
  let oldE := entries₁[idx]'hidx_len
  let entries' := entries₁.set idx (.full key val)
  let gl' := h₁_gl - (rb.x12 &&& 1#64)
  let items' := h₁_items + 1#64
  have hgl'_nat : gl'.toNat = h₁_gl.toNat - (if oldE = .empty then 1 else 0) := by
    dsimp only [gl', oldE]
    rw [hx12_and]
    by_cases he : entries₁[idx]'hidx_len = .empty
    · simp only [he, ↓reduceIte]
      have hle1 : (1#64 : BitVec 64) ≤ h₁_gl := by
        rw [BitVec.le_def]; change 1 ≤ h₁_gl.toNat; omega
      rw [BitVec.toNat_sub_of_le hle1]; rfl
    · simp [he]
  have hitems'_nat : items'.toNat = h₁_items.toNat + 1 := by
    dsimp only [items']
    rw [BitVec.toNat_add]
    have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [c1, Nat.mod_eq_of_lt (by omega)]
  have hgl'_bv : gl' = BitVec.ofNat 64 gl'.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt gl'.isLt]
  have hitems'_bv : items' = BitVec.ofNat 64 items'.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt items'.isLt]
  have hinv'_bv : SwissTableInv entries' gl'.toNat items'.toNat := by
    rw [hgl'_nat, hitems'_nat]; exact hinv'
  have hunfocus_slot := tableBucketsOwn_unfocus ctrl entries₁ hidx_len (.full key val)
  dsimp only [BucketSlotOwn] at hunfocus_slot
  have hmem_pack : ∀ r2 : MachineRegs,
      (ctx ∗ regsOwn r2 ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
        ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64) .full (leBytes64 key ++ leBytes64 val) ∗
        ptsTo (ctrl + BitVec.ofNat 64 mOff) .full [h2Tag key] ∗
        ptsToSliceHole ctrl .full bs1 mOff 1 ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        TableBucketsHole ctrl entries₁ idx entries₁.length ∗
        frame) ⊢
      (ctx ∗ regsOwn r2 ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        insertBodyRes mapPtr ctrl key val k entries₁ mapM frame) := by
    intro r2
    have hc2 :
        (ctx ∗ regsOwn r2 ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
          ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64) .full (leBytes64 key ++ leBytes64 val) ∗
          ptsTo (ctrl + BitVec.ofNat 64 mOff) .full [h2Tag key] ∗
          ptsToSliceHole ctrl .full bs1 mOff 1 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          TableBucketsHole ctrl entries₁ idx entries₁.length ∗
          frame) =
        (ctx ∗ regsOwn r2 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          (ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
            (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key ++ leBytes64 val) ∗
              TableBucketsHole ctrl entries₁ idx entries₁.length) ∗
            (ptsTo (ctrl + BitVec.ofNat 64 mOff) .full [h2Tag key] ∗
              ptsToSliceHole ctrl .full bs1 mOff 1) ∗
            frame)) := by
      rw [hslot_sub]; ac_rfl
    rw [hc2, hunfocus_slot, hu2, hmir_final]
    refine sepConj_mono_right ctx
      (sepConj_mono_right (regsOwn r2)
        (sepConj_mono_right (insertSavedStackOwn rb0)
          (sepConj_mono_right (StackBelow (rb0.sp - 64#64) stackExtra) ?_)))
    unfold insertBodyRes
    refine Entails.trans ?_ (sepExists_intro _ entries')
    refine Entails.trans ?_ (sepExists_intro _ gl')
    refine Entails.trans ?_ (sepExists_intro _ items')
    exact pure_sepConj_intro_left
      ⟨hlen'.trans hlen, hdel', hgl'_bv, hitems'_bv, hinv'_bv, href'⟩ Entails.rfl
  refine Reaches.mono_pre (hmem_pack _) ?_
  unfold insertLoopPost
  rw [hmiss]
  exact insert_epilogue_ok rb0 _ stackExtra none hcode hsp_al hsp_bnd hrb_sp
    (insertUnsaved_trans hunsaved {}) rfl

/-- Vacant-slot entry (`+0xec..+0xf0` plus `+0x164..+0x180` `buckets = 4` fallback), dispatching
    into `insert_vacant_write_tail_ok` at `+0xf4`. -/
private theorem insert_vacant_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k)
    (hs₀_lt : s₀ < 2 ^ k)
    (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hprev_s₀ : ∀ s l : Nat, s < s₀ → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_bnd : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hgrow : 0 < h₁_gl.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hmiss : cliMapLookup key mapM = none)
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = key)
    (hx2 : rb.x2 = val)
    (hx8 : rb.x8 = (h2Tag key).zeroExtend 64)
    (hx9 : rb.x9 = ctrl)
    (hx10 : rb.x10 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx11 : rb.x11 = BitVec.ofNat 64 candIdx) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xec)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame)
      (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  let bs := mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)
  have hbs_len : bs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
  have hf_cand := ptsTo_focus_u8 ctrl .full bs (off := candIdx)
    (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
  have hb_cand : bs[candIdx]'(by rw [hbs_len]; omega) =
      (entries₁[candIdx]'(by omega)).ctrlByte :=
    mirrorCtrlBytes_getElem_primary hk2 hlen hcand_lt
  rw [hb_cand] at hf_cand
  have hrb_norm :
      rb = { rb with
        x0 := mapPtr, x1 := key, x2 := val,
        x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
        x10 := BitVec.ofNat 64 (2 ^ k - 1), x11 := BitVec.ofNat 64 candIdx } := by
    cases rb; simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx11
    subst hx0 hx1 hx2 hx8 hx9 hx10 hx11; rfl
  conv =>
    arg 3
    rw [hrb_norm,
        show mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte) = bs from rfl,
        hf_cand]
  -- `+0xec: ldrsb w12, [x9, x11]`
  sym_step
  have hrefold_cand : ∀ r1 : MachineRegs,
      (ctx ∗ regsOwn r1 ∗
        ptsTo (ctrl + BitVec.ofNat 64 candIdx) .full [(entries₁[candIdx]'(by omega)).ctrlByte] ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsToSliceHole ctrl .full bs candIdx 1 ∗
        frame) =
      (ctx ∗ regsOwn r1 ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full bs ∗
        frame) :=
    fun _ => by rw [hf_cand]; ac_rfl
  rw [hrefold_cand]
  -- `+0xf0: tbz w12, #0x1f, +0x164`
  sym_branch htbz
  · -- `tbz` TAKEN: `(entries₁[candIdx]).isSpecial = false`, forcing `k = 2` (`entries₁.length = 4`)
    simp only [ctrlByte_getLsbD_7] at htbz
    have hnot_spec : (entries₁[candIdx]'(by omega)).isSpecial = false := by
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · rfl
      · rw [h] at htbz; simp at htbz
    have hk_eq2 : k = 2 := by
      apply Classical.byContradiction
      intro hne2
      have hk3 : 3 ≤ k := by omega
      have hb8 : 8 ≤ entries₁.length := by
        rw [hlen]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
      have hgl := groupLaneByte_of_ge_eight
        (pos := probeGroupPos (fxHash key) (2 ^ k) s₀) (lane := l₀) hb8
      simp only [hlen, hcand_eq] at hgl
      rw [hgl, ctrlByte_getLsbD_7] at hl₀_spec
      rw [hl₀_spec] at hnot_spec
      exact Bool.noConfusion hnot_spec
    -- Execute `+0x164: ldr d0, [x9]`
    have hf0 := ptsTo_focus_u64 ctrl .full bs (off := 0)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    have hadd0 : ctrl + BitVec.ofNat 64 0 = ctrl := by simp
    rw [hadd0] at hf0
    conv => arg 3; rw [hf0]
    sym_step
    have hrefold0 : ∀ r2 : MachineRegs,
        (ctx ∗ regsOwn r2 ∗
          ptsTo ctrl .full (leBytes64 (leWord64 bs 0)) ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsToSliceHole ctrl .full bs 0 8 ∗
          frame) =
        (ctx ∗ regsOwn r2 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full bs ∗
          frame) :=
      fun _ => by rw [hf0]; ac_rfl
    rw [hrefold0]
    -- `+0x168: cmlt v0.8b, v0.8b, #0`
    refine step_insert_cmlt_0x168 hcode ?_
    -- `+0x16c: fmov x11, d0; +0x170: rbit x11, x11; +0x174: clz x11, x11; +0x178: lsr x11, x11, #3`
    sym_steps 4
    have hcmlt0 := cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen (pos := 0) (by omega)
    let m8_0 := groupSpecialMask entries₁ 0
    let fbIdx := lowestSetBit8 m8_0
    have hx11_fb :
        (BitVec.ofNat 64
          (countLeadingZeros
            (reverseBits
              ((pureCmltZero8b ((leWord64 bs 0).zeroExtend 128)).truncate 64)))) >>> 3 =
          BitVec.ofNat 64 fbIdx := by
      rw [hcmlt0, reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64,
          clz64_rbit64_expandByteMask_shr3]
    have hb4 : entries₁.length = 4 := by rw [hlen, hk_eq2]
    obtain ⟨hlt4, hspec4⟩ := four_fallback_slot_spec hinv hb4
    have hfb_lt : fbIdx < 2 ^ k := by rw [hk_eq2]; exact hlt4
    have hf_fb := ptsTo_focus_u8 ctrl .full bs (off := fbIdx)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    have hb_fb : bs[fbIdx]'(by rw [hbs_len]; omega) =
        (entries₁[fbIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary hk2 hlen hfb_lt
    rw [hb_fb] at hf_fb
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    conv => arg 3; simp only [hubfm, ↓reduceIte]; rw [hx11_fb, hf_fb]
    -- `+0x17c: ldrb w12, [x9, x11]; +0x180: b +0xf4`
    sym_steps 2
    have hrefold_fb : ∀ r3 : MachineRegs,
        (ctx ∗ regsOwn r3 ∗
          ptsTo (ctrl + BitVec.ofNat 64 fbIdx) .full [(entries₁[fbIdx]'(by omega)).ctrlByte] ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsToSliceHole ctrl .full bs fbIdx 1 ∗
          frame) =
        (ctx ∗ regsOwn r3 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full bs ∗
          frame) :=
      fun _ => by rw [hf_fb]; ac_rfl
    rw [hrefold_fb]
    have hx12_fb :
        ((((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 32).zeroExtend 64) &&& 1#64 =
          if entries₁[fbIdx]'(by omega) = .empty then 1#64 else 0#64 := by
      have hze :
          (((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 32).zeroExtend 64 =
            ((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hze]
      exact special_zeroExtend_and_one hspec4
    exact insert_vacant_write_tail_ok rb0 _ stackExtra
      mapPtr ctrl key val h₁_gl h₁_items k fbIdx entries₁ mapM
      hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen hfb_lt
      hctrl_lo hctrl_bnd hgrow hinv href hmiss hspec4 (Or.inl hb4)
      hrb_sp (insertUnsaved_trans hunsaved {})
      rfl rfl rfl rfl rfl rfl rfl hx12_fb
  · -- `tbz` NOT taken: `(entries₁[candIdx]).isSpecial = true`!
    simp only [ctrlByte_getLsbD_7] at htbz
    have hspec_cand : (entries₁[candIdx]'(by omega)).isSpecial = true := by
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · rw [h] at htbz; simp at htbz
      · rfl
    have hreach_cand :
        entries₁.length = 4 ∨
        ∃ step lane : Nat,
          step < entries₁.length ∧
          lane < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = candIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY) := by
      right
      refine ⟨s₀, l₀, by rw [hlen]; exact hs₀_lt, hl₀_lt, ?_, ?_⟩
      · simpa only [hlen] using hcand_eq
      · intro s l hs hl
        simpa only [hlen] using hprev_s₀ s l hs hl
    exact insert_vacant_write_tail_ok rb0 _ stackExtra
      mapPtr ctrl key val h₁_gl h₁_items k candIdx entries₁ mapM
      hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen hcand_lt
      hctrl_lo hctrl_bnd hgrow hinv href hmiss hspec_cand hreach_cand
      hrb_sp (insertUnsaved_trans hunsaved {})
      rfl rfl rfl rfl rfl rfl rfl (special_signExtend_and_one hspec_cand)

/-! ## 3. Inner Key-Match Loop & Outer Probe Loop (`+0x4c..+0xd8`) -/

/-- Inner key-comparison loop (`+0x64..+0x8c`): checks each candidate `h2Tag`-matching lane in
    `curMask`, dispatching to `insert_overwrite_tail_ok` on `key == k'` (`+0xdc`) or continuing
    to `hcont_after` at `+0x90` once all bits of `curMask` are exhausted without a match. -/
private theorem insert_inner_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items x11_val x13_val : BitVec 64)
    (k pos step : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hpos : pos < 2 ^ k)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_va : ctrl.toNat ≤ 2 ^ 64)
    (hgl_bv : h₁_gl = BitVec.ofNat 64 h₁_gl.toNat)
    (hitems_bv : h₁_items = BitVec.ofNat 64 h₁_items.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hcont_after :
      (∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
        ∀ v' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v')) →
      ∀ rb_mid : MachineRegs,
        rb_mid.sp = rb0.sp - 64#64 →
        InsertUnsavedPreserved rb0 rb_mid →
        rb_mid.x0 = mapPtr →
        rb_mid.x1 = key →
        rb_mid.x2 = val →
        rb_mid.x8 = (h2Tag key).zeroExtend 64 →
        rb_mid.x9 = ctrl →
        rb_mid.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
        rb_mid.x11 = x11_val →
        rb_mid.x12 = BitVec.ofNat 64 (step * 8) →
        rb_mid.x13 = x13_val →
        rb_mid.x14 = BitVec.ofNat 64 pos →
        rb_mid.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
        rb_mid.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
        rb_mid.simd.v2 =
          (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128 →
        Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x90)
          (ctx ∗ regsOwn rb_mid ∗
            insertSavedStackOwn rb0 ∗
            StackBelow (rb0.sp - 64#64) stackExtra ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
            TableBucketsOwn ctrl entries₁ ∗
            ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
            frame)
          (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame)) :
    ∀ (fuel : Nat) (curMask : BitVec 8) (rb : MachineRegs),
      curMask.toNat < fuel →
      curMask ≠ 0#8 →
      (∀ l : Nat, l < 8 → curMask.getLsbD l = true → groupLaneByte entries₁ pos l = h2Tag key) →
      (∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
        curMask.getLsbD l = false →
        ∀ v' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v')) →
      rb.sp = rb0.sp - 64#64 →
      InsertUnsavedPreserved rb0 rb →
      rb.x0 = mapPtr →
      rb.x1 = key →
      rb.x2 = val →
      rb.x8 = (h2Tag key).zeroExtend 64 →
      rb.x9 = ctrl →
      rb.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb.x11 = x11_val →
      rb.x12 = BitVec.ofNat 64 (step * 8) →
      rb.x13 = x13_val →
      rb.x14 = BitVec.ofNat 64 pos →
      rb.x15 = expandHighBitMask curMask →
      rb.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
      rb.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
      rb.simd.v2 =
        (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128 →
      Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x64)
        (ctx ∗ regsOwn rb ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
          frame)
        (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ hfuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    omega
  | succ fuel ih =>
    intro curMask rb hfuel hcur_ne hsub hdels
      hrb_sp hunsaved hx0 hx1 hx2 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
      hv0 hv1 hv2
    have _ := hk2
    have _ := hpos
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    obtain ⟨hlane_lt, hlane_set, _⟩ := lowestSetBit8_spec hcur_ne
    let lane := lowestSetBit8 curMask
    have hgl : groupLaneByte entries₁ pos lane = h2Tag key := hsub lane hlane_lt hlane_set
    have hnot_pad : ¬ (entries₁.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
      intro ⟨hb4, hlo, hhi⟩
      have he := groupLaneByte_of_four_pad hb4 hlo hhi
      exact h2Tag_ne_tagEmpty key (hgl.symm.trans he)
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ hpow_pos
    have hidx_len : idx < entries₁.length := by omega
    have hctrl_idx : (entries₁[idx]'hidx_len).ctrlByte = h2Tag key := by
      unfold groupLaneByte at hgl
      dsimp only at hgl
      simp only [hnot_pad, ↓reduceIte] at hgl
      have hget_some : entries₁[(pos + lane) % entries₁.length]? = some (entries₁[idx]'hidx_len) := by
        simp only [hlen]
        exact List.getElem?_eq_getElem hidx_len
      rw [hget_some] at hgl
      exact hgl
    obtain ⟨k', v', hent_eq, _⟩ := isFull_of_ctrlByte_eq_h2Tag hctrl_idx
    have hget_kv : entries₁[idx]? = some (.full k' v') := by
      rw [List.getElem?_eq_getElem hidx_len, hent_eq]
    have hfocus := tableBucketsOwn_focus ctrl entries₁ hidx_len
    rw [hent_eq] at hfocus
    dsimp only [BucketSlotOwn] at hfocus
    have hslot_va : (bucketSlotAddr ctrl idx).toNat + 16 ≤ 2 ^ 64 :=
      bucketSlotAddr_va_bound hidx_lt hctrl_lo hctrl_va
    have hsplit_kv := ptsTo16_split_u64_pair (bucketSlotAddr ctrl idx) k' v' hslot_va
    have hrb_norm :
        rb = { rb with
          x0 := mapPtr, x1 := key, x2 := val,
          x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
          x10 := BitVec.ofNat 64 (2 ^ k - 1), x11 := x11_val,
          x12 := BitVec.ofNat 64 (step * 8), x13 := x13_val,
          x14 := BitVec.ofNat 64 pos, x15 := expandHighBitMask curMask } := by
      cases rb
      simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
      subst hx0 hx1 hx2 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15; rfl
    conv => arg 3; rw [hrb_norm, hfocus, hsplit_kv]
    -- `+0x64: rbit x16, x15; +0x68: clz x16, x16; +0x6c: add x16, x14, x16, lsr #3;`
    -- `+0x70: and x16, x16, x10; +0x74: sub x16, x9, x16, lsl #4`
    sym_steps 5
    have hx16_idx :
        ((BitVec.ofNat 64 pos +
            ((BitVec.ofNat 64 (countLeadingZeros (reverseBits (expandHighBitMask curMask)))) >>> 3)) &&&
          BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 idx := by
      have hrbit : reverseBits (expandHighBitMask curMask) = rbit64 (expandHighBitMask curMask) := rfl
      rw [hrbit, countLeadingZeros64_eq_clz64, clz64_rbit64_expandHighBitMask_shr3,
          and_two_pow_sub_one_eq_ins _ hk30]
      congr 1
      have hsum : (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [hsum]
    have hkey_addr := (slot_addr_sub_16_eq ctrl (idx := idx) (show idx < 2 ^ 30 by omega)).1
    conv => arg 3; rw [hx16_idx, ← hkey_addr]
    -- `+0x78: ldur x17, [x16, #-0x10]; +0x7c: cmp x1, x17`
    sym_steps 2
    have hrefold_slot : ∀ r1 : MachineRegs,
        (ctx ∗ regsOwn r1 ∗
          ptsTo ((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64) .full (leBytes64 k') ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          ptsTo (((ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64) + 8#64) .full (leBytes64 v') ∗
          TableBucketsHole ctrl entries₁ idx entries₁.length ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
          frame) =
        (ctx ∗ regsOwn r1 ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
          frame) :=
      fun _ => by rw [hkey_addr, hfocus, hsplit_kv]; ac_rfl
    rw [hrefold_slot]
    -- `+0x80: b.eq +0xdc`
    sym_branch hmatch
    · -- Match (`key == k'`): overwrite at `+0xdc`!
      have hk_eq : key = k' := eq_of_beq hmatch
      subst hk_eq
      exact insert_overwrite_tail_ok rb0 _ stackExtra
        mapPtr ctrl key val v' h₁_gl h₁_items k idx entries₁ mapM
        hcode hsp_al hsp_bnd hk2 hk30 hlen hidx_lt hctrl_lo hctrl_va
        hgl_bv hitems_bv hinv href hget_kv
        hrb_sp (insertUnsaved_trans hunsaved {}) rfl rfl
    · -- Mismatch (`key != k'`): clear lowest bit (`+0x84..+0x8c`)
      have hk_ne : k' ≠ key := fun heq => by
        subst heq; rw [beq_self_eq_true] at hmatch; cases hmatch
      -- `+0x84: sub x16, x15, #1; +0x88: ands x15, x16, x15`
      sym_steps 2
      let nextMask : BitVec 8 := (curMask - 1#8) &&& curMask
      have hclr :
          (expandHighBitMask curMask - 1#64) &&& expandHighBitMask curMask =
            expandHighBitMask nextMask := clearLowest_expandHighBitMask curMask
      conv => arg 3; rw [hclr]
      obtain ⟨hnext_lt, hnext_bits⟩ := clearLowest8_spec hcur_ne
      change nextMask.toNat < curMask.toNat at hnext_lt
      have hdels' :
          ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
            nextMask.getLsbD l = false →
            ∀ v'' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v'') := by
        intro l hl hgl_l hnb v'' hbad
        rw [hnext_bits l hl] at hnb
        by_cases hll : l = lane
        · subst hll
          change entries₁[idx]? = some (.full key v'') at hbad
          rw [hget_kv] at hbad
          injection hbad with hfull
          injection hfull with hkeq _
          exact hk_ne hkeq
        · have hdec : decide (l ≠ lowestSetBit8 curMask) = true := decide_eq_true hll
          rw [hdec, Bool.true_and] at hnb
          exact hdels l hl hgl_l hnb v'' hbad
      -- `+0x8c: b.ne +0x64`
      sym_branch hmore
      · -- `expandHighBitMask nextMask != 0#64`: back-edge to `+0x64`
        have hnext_ne : nextMask ≠ 0#8 := by
          intro hz; rw [hz] at hmore; simp at hmore
        have hsub' :
            ∀ l : Nat, l < 8 → nextMask.getLsbD l = true → groupLaneByte entries₁ pos l = h2Tag key := by
          intro l hl hnb
          rw [hnext_bits l hl, Bool.and_eq_true] at hnb
          exact hsub l hl hnb.2
        exact ih nextMask _ (by omega) hnext_ne hsub' hdels'
          hrb_sp (insertUnsaved_trans hunsaved {})
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv0 hv1 hv2
      · -- `expandHighBitMask nextMask == 0#64`: fall through to `+0x90`
        have hnext_zero : nextMask = 0#8 := by
          have hexp_zero : expandHighBitMask nextMask = 0#64 :=
            Classical.byContradiction fun hne => by simp [hne] at hmore
          exact (expandHighBitMask_eq_zero_iff nextMask).mp hexp_zero
        have hall_no_match :
            ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
              ∀ v'' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v'') := by
          intro l hl hgl_l
          have hnb : nextMask.getLsbD l = false := by rw [hnext_zero]; simp
          exact hdels' l hl hgl_l hnb
        exact hcont_after hall_no_match _
          hrb_sp (insertUnsaved_trans hunsaved {})
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv0 hv1 hv2

/-- Invariant for `(x13, x11)` (`insert_slot : Option<usize>`) entering probe group `step`. -/
private def InsertCandInv (entries₁ : List BucketEntry) (key : BitVec 64)
    (k step : Nat) (x13_val x11_val : BitVec 64) : Prop :=
  x13_val = 0#64 ∨
  (x13_val = 1#64 ∧
    ∃ candIdx s₀ l₀ : Nat,
      candIdx < 2 ^ k ∧
      x11_val = BitVec.ofNat 64 candIdx ∧
      s₀ < step ∧
      l₀ < 8 ∧
      (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx ∧
      (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)

private theorem InsertCandInv_init (entries₁ : List BucketEntry) (key : BitVec 64)
    (k step : Nat) (x11_val : BitVec 64) :
    InsertCandInv entries₁ key k step 0#64 x11_val :=
  Or.inl rfl

/-- Shared empty-group check and step increment (`+0xb4..+0xc8; +0xd0..+0xd8`), reached once
    `x11` holds a valid special-slot candidate `candIdx` from some group `s₀ ≤ step`. -/
private theorem insert_at_0xb4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k step candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k)
    (hs₀_le : s₀ ≤ step)
    (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_bnd : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hgrow : 0 < h₁_gl.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match_prev : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ v' : BitVec 64,
        entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v'))
    (hgroup_no_match :
      ∀ l : Nat, l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) step) l = h2Tag key →
        ∀ v' : BitVec 64,
          entries₁[(probeGroupPos (fxHash key) (2 ^ k) step + l) % (2 ^ k)]? ≠ some (.full key v'))
    (hcont_next :
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
        ∀ v' : BitVec 64,
          entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v')) →
      ∀ rb_next : MachineRegs,
        rb_next.sp = rb0.sp - 64#64 →
        InsertUnsavedPreserved rb0 rb_next →
        rb_next.x0 = mapPtr →
        rb_next.x1 = key →
        rb_next.x2 = val →
        rb_next.x8 = (h2Tag key).zeroExtend 64 →
        rb_next.x9 = ctrl →
        rb_next.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
        rb_next.x12 = BitVec.ofNat 64 ((step + 1) * 8) →
        InsertCandInv entries₁ key k (step + 1) rb_next.x13 rb_next.x11 →
        rb_next.x20 &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) (step + 1)) →
        rb_next.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
        rb_next.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
        Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x4c)
          (ctx ∗ regsOwn rb_next ∗
            insertSavedStackOwn rb0 ∗
            StackBelow (rb0.sp - 64#64) stackExtra ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
            TableBucketsOwn ctrl entries₁ ∗
            ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
            frame)
          (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame))
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = key)
    (hx2 : rb.x2 = val)
    (hx8 : rb.x8 = (h2Tag key).zeroExtend 64)
    (hx9 : rb.x9 = ctrl)
    (hx10 : rb.x10 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx11 : rb.x11 = BitVec.ofNat 64 candIdx)
    (hx12 : rb.x12 = BitVec.ofNat 64 (step * 8))
    (hx14 : rb.x14 = BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step))
    (hv0 : rb.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128))
    (hv1 : rb.simd.v1.truncate 64 = 0xffffffffffffffff#64)
    (hv2 : rb.simd.v2 =
      (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte))
        (probeGroupPos (fxHash key) (2 ^ k) step)).zeroExtend 128) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0xb4)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame)
      (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  let pos := probeGroupPos (fxHash key) (2 ^ k) step
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
  have hb_shape : entries₁.length = 4 ∨ 8 ≤ entries₁.length := hlen ▸ pow2_ge4_cases hk2
  have hrb_norm :
      rb = { rb with
        x0 := mapPtr, x1 := key, x2 := val,
        x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
        x10 := BitVec.ofNat 64 (2 ^ k - 1), x11 := BitVec.ofNat 64 candIdx,
        x12 := BitVec.ofNat 64 (step * 8), x14 := BitVec.ofNat 64 pos,
        simd := { rb.simd with
          v0 := pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128),
          v2 := (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128 } } := by
    cases rb with
    | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pst fpsr simd =>
      cases simd
      simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx11 hx12 hx14 hv0 hv2
      subst hx0 hx1 hx2 hx8 hx9 hx10 hx11 hx12 hx14 hv0 hv2; rfl
  conv => arg 3; rw [hrb_norm]
  -- `+0xb4: cmeq v2.8b, v2.8b, v1.8b`
  sym_step
  let emptyMask := packMask8 (fun i => groupLaneByte entries₁ pos i == TAG_EMPTY)
  have hcmeq_empty :
      Arm64.zipSimdLanes false 8
        ((leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128)
        rb.simd.v1
        (fun a b => if (a == b) = true then 255#128 else 0#128) =
        (expandByteMask emptyMask).zeroExtend 128 := by
    have hfun :
        (fun a b : BitVec 128 => if (a == b) = true then 255#128 else 0#128) =
        (fun a b =>
          let cond := if true then a == b else (a &&& b) != 0#128
          if cond then (1#128 <<< 8) - 1#128 else 0#128) := rfl
    rw [zipSimdLanes_eq_pureZipSimdLanes, hfun, cmeq_allOnes8b_eq_expandByteMask _ _ hv1]
    congr 2
    apply packMask8_congr_ins
    intro i hi
    have hlane_eq :
        byteLane64 (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos) i =
          groupLaneByte entries₁ pos i := by
      rw [← hlen]
      exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
    rw [hlane_eq]
  conv => arg 3; rw [hcmeq_empty]
  -- `+0xb8: umaxv b2, v2.8b; +0xbc: fmov w13, s2; +0xc0: tbnz w13, #0, +0xec`
  refine step_insert_umaxv_0xb8 hcode ?_
  sym_step
  sym_branch hempty_hit
  · -- Empty lane found in group `step` (`+0xec`)!
    have hbit0 :
        (((pureUmaxv8b ((expandByteMask emptyMask).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = true := by
      simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hempty_hit
    have hem_ne : emptyMask ≠ 0#8 := (umaxv_expandByteMask_bit0_iff emptyMask).mp hbit0
    obtain ⟨eLane, heLane_lt, heLane_eq⟩ := (packMask8_ne_zero_iff _).mp hem_ne
    have heLane_empty : groupLaneByte entries₁ pos eLane = TAG_EMPTY := eq_of_beq heLane_eq
    have hno_match_le :
        ∀ s l : Nat, s ≤ step → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
          ∀ v' : BitVec 64,
            entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v') := by
      intro s l hs hl
      by_cases hlt : s < step
      · exact hno_match_prev s l hlt hl
      · have hs_eq : s = step := by omega
        subst hs_eq
        exact hgroup_no_match l hl
    have hmiss : cliMapLookup key mapM = none :=
      cliMapLookup_none_of_probe_empty key hlen hinv href heLane_lt heLane_empty hno_empty hno_match_le
    exact insert_vacant_entry_ok rb0 _ stackExtra
      mapPtr ctrl key val h₁_gl h₁_items k candIdx s₀ l₀ entries₁ mapM
      hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen
      hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
      (fun s l hs hl => hno_empty s l (by omega) hl)
      hctrl_lo hctrl_bnd hgrow hinv href hmiss
      hrb_sp (insertUnsaved_trans hunsaved {})
      rfl rfl rfl rfl rfl rfl rfl
  · -- No empty lane in group `step` (`+0xc4: mov w13,#1; +0xc8: b +0xd0; +0xd0..+0xd8`)
    have hbit0_false :
        (((pureUmaxv8b ((expandByteMask emptyMask).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = false := by
      simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hempty_hit
    have hem_zero : emptyMask = 0#8 :=
      Classical.byContradiction fun hne => by
        have ht := (umaxv_expandByteMask_bit0_iff emptyMask).mpr hne
        rw [ht] at hbit0_false; cases hbit0_false
    have hgroup_no_empty : ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l ≠ TAG_EMPTY := by
      intro l hl hbad
      have hfalse := (packMask8_eq_zero_iff _).mp hem_zero l hl
      rw [hbad, beq_self_eq_true] at hfalse; cases hfalse
    have hno_empty' :
        ∀ s l : Nat, s < step + 1 → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY := by
      intro s l hs hl
      by_cases hlt : s < step
      · exact hno_empty s l hlt hl
      · have hs_eq : s = step := by omega
        subst hs_eq; exact hgroup_no_empty l hl
    have hno_match' :
        ∀ s l : Nat, s < step + 1 → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
          ∀ v' : BitVec 64,
            entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v') := by
      intro s l hs hl
      by_cases hlt : s < step
      · exact hno_match_prev s l hlt hl
      · have hs_eq : s = step := by omega
        subst hs_eq; exact hgroup_no_match l hl
    -- `+0xc4: mov w13, #1; +0xc8: b +0xd0; +0xd0: add x12, x12, #8; +0xd4: add x20, x12, x14; +0xd8: b +0x4c`
    sym_steps 5
    have hx12_add :
        BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) := by
      rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]
    have hx20_add :
        (BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) (step + 1)) := by
      have heq :
          BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos) =
            BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos := by
        have h1 : BitVec.ofNat 64 (8 + pos) = 8#64 + BitVec.ofNat 64 pos := by
          rw [BitVec.ofNat_add]
        rw [h1, ← BitVec.add_assoc, hx12_add]
      rw [heq]
      exact probeGroupPos_step_succ_ins (fxHash key) hk30 hstep
    have hcand' :
        InsertCandInv entries₁ key k (step + 1)
          (((1#64 : BitVec 64).truncate 32).zeroExtend 64) (BitVec.ofNat 64 candIdx) :=
      Or.inr ⟨rfl, candIdx, s₀, l₀, hcand_lt, rfl, by omega, hl₀_lt, hcand_eq, hl₀_spec⟩
    exact hcont_next hno_empty' hno_match' _
      hrb_sp (insertUnsaved_trans hunsaved {})
      rfl rfl rfl rfl rfl rfl hx12_add hcand' hx20_add rfl hv1

/-- Special-slot tracker & empty check after inner key-match loop (`+0x90..+0xd8`). -/
private theorem insert_after_inner_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k step : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_bnd : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hgrow : 0 < h₁_gl.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match_prev : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ v' : BitVec 64,
        entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v'))
    (hgroup_no_match :
      ∀ l : Nat, l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) step) l = h2Tag key →
        ∀ v' : BitVec 64,
          entries₁[(probeGroupPos (fxHash key) (2 ^ k) step + l) % (2 ^ k)]? ≠ some (.full key v'))
    (hcont_next :
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
        ∀ v' : BitVec 64,
          entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v')) →
      ∀ rb_next : MachineRegs,
        rb_next.sp = rb0.sp - 64#64 →
        InsertUnsavedPreserved rb0 rb_next →
        rb_next.x0 = mapPtr →
        rb_next.x1 = key →
        rb_next.x2 = val →
        rb_next.x8 = (h2Tag key).zeroExtend 64 →
        rb_next.x9 = ctrl →
        rb_next.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
        rb_next.x12 = BitVec.ofNat 64 ((step + 1) * 8) →
        InsertCandInv entries₁ key k (step + 1) rb_next.x13 rb_next.x11 →
        rb_next.x20 &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) (step + 1)) →
        rb_next.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
        rb_next.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
        Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x4c)
          (ctx ∗ regsOwn rb_next ∗
            insertSavedStackOwn rb0 ∗
            StackBelow (rb0.sp - 64#64) stackExtra ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
            TableBucketsOwn ctrl entries₁ ∗
            ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
            frame)
          (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame))
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = key)
    (hx2 : rb.x2 = val)
    (hx8 : rb.x8 = (h2Tag key).zeroExtend 64)
    (hx9 : rb.x9 = ctrl)
    (hx10 : rb.x10 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx12 : rb.x12 = BitVec.ofNat 64 (step * 8))
    (hcand : InsertCandInv entries₁ key k step rb.x13 rb.x11)
    (hx14 : rb.x14 = BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step))
    (hv0 : rb.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128))
    (hv1 : rb.simd.v1.truncate 64 = 0xffffffffffffffff#64)
    (hv2 : rb.simd.v2 =
      (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte))
        (probeGroupPos (fxHash key) (2 ^ k) step)).zeroExtend 128) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x90)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame)
      (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  let pos := probeGroupPos (fxHash key) (2 ^ k) step
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
  have hrb_norm :
      rb = { rb with
        x0 := mapPtr, x1 := key, x2 := val,
        x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
        x10 := BitVec.ofNat 64 (2 ^ k - 1),
        x12 := BitVec.ofNat 64 (step * 8), x14 := BitVec.ofNat 64 pos,
        simd := { rb.simd with
          v0 := pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128),
          v2 := (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128 } } := by
    cases rb with
    | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pst fpsr simd =>
      cases simd
      simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx12 hx14 hv0 hv2
      subst hx0 hx1 hx2 hx8 hx9 hx10 hx12 hx14 hv0 hv2; rfl
  conv => arg 3; rw [hrb_norm]
  -- `+0x90: cmp x13, #0x1; +0x94: b.eq +0xb4`
  sym_step
  sym_branch hx13_one
  · -- `rb.x13 == 1#64`: jump directly to `+0xb4` using existing `rb.x11 = BitVec.ofNat 64 candIdx`
    have hx13_eq1 : rb.x13 = 1#64 := eq_of_beq hx13_one
    rcases hcand with hx13_0 | ⟨_, candIdx, s₀, l₀, hcand_lt, hx11_eq, hs₀_lt, hl₀_lt, hcand_eq, hl₀_spec⟩
    · rw [hx13_0] at hx13_eq1; cases hx13_eq1
    · exact insert_at_0xb4_ok rb0 _ stackExtra
        mapPtr ctrl key val h₁_gl h₁_items k step candIdx s₀ l₀ entries₁ mapM
        hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen hstep
        hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
        hctrl_lo hctrl_bnd hgrow hinv href hno_empty hno_match_prev hgroup_no_match hcont_next
        hrb_sp (insertUnsaved_trans hunsaved {})
        rfl rfl rfl rfl rfl rfl hx11_eq rfl rfl rfl hv1 rfl
  · -- `rb.x13 != 1#64`: inspect special mask via `+0x98: cmlt v3.8b, v2.8b, #0; +0x9c: fmov x11, d3`
    refine step_insert_cmlt_0x98 hcode ?_
    sym_step
    let m8 := groupSpecialMask entries₁ pos
    have hcmlt_pos :
        (pureCmltZero8b
          ((leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128)).truncate 64 =
          expandByteMask m8 :=
      cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen hpos_lt
    conv => arg 3; rw [hcmlt_pos]
    -- `+0xa0: cbz x11, +0xcc`
    sym_branch hspec_zero
    · -- `expandByteMask m8 == 0#64`: no special lane (hence no `TAG_EMPTY`) in group `step`!
      have hexp_zero : expandByteMask m8 = 0#64 := eq_of_beq hspec_zero
      have hm8_zero : m8 = 0#8 := by
        have hhi_zero : expandHighBitMask m8 = 0#64 := by
          rw [← expandByteMask_and_bitmask, hexp_zero]; rfl
        exact (expandHighBitMask_eq_zero_iff m8).mp hhi_zero
      have hgroup_no_empty : ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l ≠ TAG_EMPTY := by
        intro l hl hbad
        have hfalse : (groupLaneByte entries₁ pos l).getLsbD 7 = false :=
          (packMask8_eq_zero_iff _).mp hm8_zero l hl
        rw [hbad] at hfalse
        have ht : (TAG_EMPTY).getLsbD 7 = true := rfl
        rw [ht] at hfalse; cases hfalse
      have hno_empty' :
          ∀ s l : Nat, s < step + 1 → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY := by
        intro s l hs hl
        by_cases hlt : s < step
        · exact hno_empty s l hlt hl
        · have hs_eq : s = step := by omega
          subst hs_eq; exact hgroup_no_empty l hl
      have hno_match' :
          ∀ s l : Nat, s < step + 1 → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
            ∀ v' : BitVec 64,
              entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v') := by
        intro s l hs hl
        by_cases hlt : s < step
        · exact hno_match_prev s l hlt hl
        · have hs_eq : s = step := by omega
          subst hs_eq; exact hgroup_no_match l hl
      -- `+0xcc: mov x13, xzr; +0xd0: add x12, x12, #8; +0xd4: add x20, x12, x14; +0xd8: b +0x4c`
      sym_steps 4
      have hx12_add :
          BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) := by
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]
      have hx20_add :
          (BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
            BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) (step + 1)) := by
        have heq :
            BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos) =
              BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos := by
          have h1 : BitVec.ofNat 64 (8 + pos) = 8#64 + BitVec.ofNat 64 pos := by
            rw [BitVec.ofNat_add]
          rw [h1, ← BitVec.add_assoc, hx12_add]
        rw [heq]
        exact probeGroupPos_step_succ_ins (fxHash key) hk30 hstep
      exact hcont_next hno_empty' hno_match' _
        hrb_sp (insertUnsaved_trans hunsaved {})
        rfl rfl rfl rfl rfl rfl hx12_add (Or.inl rfl) hx20_add rfl hv1
    · -- `expandByteMask m8 != 0#64`: compute first special slot in `x11` (`+0xa4..+0xb0`) -> `+0xb4`
      have hm8_ne : m8 ≠ 0#8 := by
        intro hz
        have hexp0 : expandByteMask m8 = 0#64 := by rw [hz]; rfl
        rw [hexp0] at hspec_zero; simp at hspec_zero
      obtain ⟨hl₀_lt, hl₀_bit, _⟩ := lowestSetBit8_spec hm8_ne
      let l₀ := lowestSetBit8 m8
      let candIdx := (pos + l₀) % (2 ^ k)
      have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ hpow_pos
      have hl₀_spec : (groupLaneByte entries₁ pos l₀).getLsbD 7 = true :=
        (packMask8_getLsbD (fun l => (groupLaneByte entries₁ pos l).getLsbD 7) hl₀_lt).symm.trans hl₀_bit
      -- `+0xa4: rbit x11, x11; +0xa8: clz x11, x11; +0xac: add x11, x14, x11, lsr #3; +0xb0: and x11, x11, x10`
      sym_steps 4
      have hx11_cand :
          ((BitVec.ofNat 64 pos +
              ((BitVec.ofNat 64 (countLeadingZeros (reverseBits (expandByteMask m8)))) >>> 3)) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 candIdx := by
        rw [reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64,
            clz64_rbit64_expandByteMask_shr3, and_two_pow_sub_one_eq_ins _ hk30]
        congr 1
        have hsum : (BitVec.ofNat 64 pos + BitVec.ofNat 64 l₀).toNat = pos + l₀ := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        rw [hsum]
      exact insert_at_0xb4_ok rb0 _ stackExtra
        mapPtr ctrl key val h₁_gl h₁_items k step candIdx step l₀ entries₁ mapM
        hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen hstep
        hcand_lt (Nat.le_refl step) hl₀_lt rfl hl₀_spec
        hctrl_lo hctrl_bnd hgrow hinv href hno_empty hno_match_prev hgroup_no_match hcont_next
        hrb_sp (insertUnsaved_trans hunsaved {})
        rfl rfl rfl rfl rfl rfl hx11_cand rfl rfl rfl hv1 rfl

/-- Outer triangular NEON probe loop (`+0x4c..+0xd8`), terminating in at most `2 ^ k` groups
    via `SwissTableInv_first_empty_group`. -/
private theorem insert_probe_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (stackExtra : Nat)
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries₁.length = 2 ^ k)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_bnd : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hgrow : 0 < h₁_gl.toNat)
    (hgl_bv : h₁_gl = BitVec.ofNat 64 h₁_gl.toNat)
    (hitems_bv : h₁_items = BitVec.ofNat 64 h₁_items.toNat)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM) :
    ∀ (rem step : Nat) (rb : MachineRegs),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
        ∀ v' : BitVec 64,
          entries₁[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key v')) →
      rb.sp = rb0.sp - 64#64 →
      InsertUnsavedPreserved rb0 rb →
      rb.x0 = mapPtr →
      rb.x1 = key →
      rb.x2 = val →
      rb.x8 = (h2Tag key).zeroExtend 64 →
      rb.x9 = ctrl →
      rb.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb.x12 = BitVec.ofNat 64 (step * 8) →
      InsertCandInv entries₁ key k step rb.x13 rb.x11 →
      rb.x20 &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      rb.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
      rb.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
      Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x4c)
        (ctx ∗ regsOwn rb ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
          frame)
        (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
  intro rem
  induction rem with
  | zero =>
    intro step _ hrem hno_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exfalso
    have hne : entries₁ ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen
      have := Nat.two_pow_pos k; omega
    obtain ⟨s, _, hs_lt, ⟨l, hl_lt, hem⟩, _⟩ :=
      SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hem
    exact hno_empty s l (by omega) hl_lt hem
  | succ rem ih =>
    intro step rb hrem hno_empty hno_match_prev
      hrb_sp hunsaved hx0 hx1 hx2 hx8 hx9 hx10 hx12 hcand hx20 hv0 hv1
    have hstep_lt : step < 2 ^ k := by omega
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
    have hb_shape : entries₁.length = 4 ∨ 8 ≤ entries₁.length := hlen ▸ pow2_ge4_cases hk2
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)
    have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    have hfocus_ctrl :=
      ptsTo_focus_u64 ctrl .full ctrlBs (off := pos) (by omega) (by omega)
    have hrb_norm :
        rb = { rb with
          x0 := mapPtr, x1 := key, x2 := val,
          x8 := (h2Tag key).zeroExtend 64, x9 := ctrl,
          x10 := BitVec.ofNat 64 (2 ^ k - 1), x12 := BitVec.ofNat 64 (step * 8),
          simd := { rb.simd with
            v0 := pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) } } := by
      cases rb with
      | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pst fpsr simd =>
        cases simd
        simp only at hx0 hx1 hx2 hx8 hx9 hx10 hx12 hv0
        subst hx0 hx1 hx2 hx8 hx9 hx10 hx12 hv0; rfl
    conv =>
      arg 3
      rw [hrb_norm,
          show mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte) = ctrlBs from rfl,
          hfocus_ctrl]
    -- `+0x4c: and x14, x20, x10`
    sym_step
    conv => arg 3; rw [hx20]
    -- `+0x50: ldr d2, [x9, x14]`
    sym_step
    have hrefold_ctrl : ∀ r_ld : MachineRegs,
        (ctx ∗ regsOwn r_ld ∗
          ptsTo (ctrl + BitVec.ofNat 64 pos) .full (leBytes64 (leWord64 ctrlBs pos)) ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsToSliceHole ctrl .full ctrlBs pos 8 ∗
          frame) =
        (ctx ∗ regsOwn r_ld ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) stackExtra ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
          TableBucketsOwn ctrl entries₁ ∗
          ptsTo ctrl .full ctrlBs ∗
          frame) :=
      fun _ => by rw [hfocus_ctrl]; ac_rfl
    rw [hrefold_ctrl]
    -- `+0x54: cmeq v3.8b, v2.8b, v0.8b; +0x58: fmov x15, d3; +0x5c: ands x15, x15, #0x8080808080808080`
    sym_steps 3
    let matchMask := packMask8 (fun i => groupLaneByte entries₁ pos i == h2Tag key)
    have hx15_mask :
        ((Arm64.zipSimdLanes false 8 ((leWord64 ctrlBs pos).zeroExtend 128)
            (pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128))
            (fun a b => if (a == b) = true then 255#128 else 0#128)).truncate 64) &&&
          0x8080808080808080#64 = expandHighBitMask matchMask := by
      have hfun :
          (fun a b : BitVec 128 => if (a == b) = true then 255#128 else 0#128) =
          (fun a b =>
            let cond := if true then a == b else (a &&& b) != 0#128
            if cond then (1#128 <<< 8) - 1#128 else 0#128) := rfl
      have hbm : 0x8080808080808080#64 = BITMASK_MASK := rfl
      rw [zipSimdLanes_eq_pureZipSimdLanes, hfun, hbm,
          cmeq_dup8b_eq_expandByteMask (leWord64 ctrlBs pos) (h2Tag key),
          Pure.truncate64_zeroExtend128, expandByteMask_and_bitmask]
      congr 1
      apply packMask8_congr_ins
      intro i hi
      have hlane_eq : byteLane64 (leWord64 ctrlBs pos) i = groupLaneByte entries₁ pos i := by
        dsimp only [ctrlBs]
        rw [← hlen]
        exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
      rw [hlane_eq]
    conv => arg 3; rw [hx15_mask]
    have hafter :
        (∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
          ∀ v' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v')) →
        ∀ rb_mid : MachineRegs,
          rb_mid.sp = rb0.sp - 64#64 →
          InsertUnsavedPreserved rb0 rb_mid →
          rb_mid.x0 = mapPtr →
          rb_mid.x1 = key →
          rb_mid.x2 = val →
          rb_mid.x8 = (h2Tag key).zeroExtend 64 →
          rb_mid.x9 = ctrl →
          rb_mid.x10 = BitVec.ofNat 64 (2 ^ k - 1) →
          rb_mid.x11 = rb.x11 →
          rb_mid.x12 = BitVec.ofNat 64 (step * 8) →
          rb_mid.x13 = rb.x13 →
          rb_mid.x14 = BitVec.ofNat 64 pos →
          rb_mid.simd.v0 = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) →
          rb_mid.simd.v1.truncate 64 = 0xffffffffffffffff#64 →
          rb_mid.simd.v2 =
            (leWord64 (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) pos).zeroExtend 128 →
          Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x90)
            (ctx ∗ regsOwn rb_mid ∗
              insertSavedStackOwn rb0 ∗
              StackBelow (rb0.sp - 64#64) stackExtra ∗
              ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl ++ leBytes64 h₁_items) ∗
              TableBucketsOwn ctrl entries₁ ∗
              ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
              frame)
            (insertLoopPost rb0 stackExtra mapPtr ctrl key val k entries₁ mapM frame) := by
      intro hgroup_no_match rb_mid hsp_m huns_m hx0_m hx1_m hx2_m hx8_m hx9_m hx10_m
        hx11_m hx12_m hx13_m hx14_m hv0_m hv1_m hv2_m
      have hcand_m : InsertCandInv entries₁ key k step rb_mid.x13 rb_mid.x11 := by
        rw [hx13_m, hx11_m]; exact hcand
      exact insert_after_inner_ok rb0 rb_mid stackExtra
        mapPtr ctrl key val h₁_gl h₁_items k step entries₁ mapM
        hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen hstep_lt
        hctrl_lo hctrl_bnd hgrow hinv href hno_empty hno_match_prev hgroup_no_match
        (fun hne' hnm' rb_next hsp_n huns_n hx0_n hx1_n hx2_n hx8_n hx9_n hx10_n
            hx12_n hcand_n hx20_n hv0_n hv1_n =>
          ih (step + 1) rb_next (by omega) hne' hnm'
            hsp_n huns_n hx0_n hx1_n hx2_n hx8_n hx9_n hx10_n
            hx12_n hcand_n hx20_n hv0_n hv1_n)
        hsp_m huns_m hx0_m hx1_m hx2_m hx8_m hx9_m hx10_m hx12_m hcand_m hx14_m hv0_m hv1_m hv2_m
    -- `+0x60: b.eq +0x90`
    sym_branch hzero_match
    · -- `expandHighBitMask matchMask == 0#64`: skip inner loop directly to `+0x90`
      have hm_zero : matchMask = 0#8 := by
        have hexp_zero : expandHighBitMask matchMask = 0#64 :=
          Classical.byContradiction fun hne => by simp [hne] at hzero_match
        exact (expandHighBitMask_eq_zero_iff matchMask).mp hexp_zero
      have hgroup_no_match :
          ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
            ∀ v' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v') := by
        intro l hl hgl
        exfalso
        have hfalse := (packMask8_eq_zero_iff _).mp hm_zero l hl
        rw [hgl, beq_self_eq_true] at hfalse; cases hfalse
      exact hafter hgroup_no_match _
        hrb_sp (insertUnsaved_trans hunsaved {})
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv1 rfl
    · -- `expandHighBitMask matchMask != 0#64`: enter inner loop at `+0x64`
      have hm_ne : matchMask ≠ 0#8 := by
        intro hz; rw [hz] at hzero_match; simp at hzero_match
      have hsub :
          ∀ l : Nat, l < 8 → matchMask.getLsbD l = true → groupLaneByte entries₁ pos l = h2Tag key := by
        intro l hl hbit
        rw [packMask8_getLsbD _ hl] at hbit
        exact eq_of_beq hbit
      have hdels0 :
          ∀ l : Nat, l < 8 → groupLaneByte entries₁ pos l = h2Tag key →
            matchMask.getLsbD l = false →
            ∀ v' : BitVec 64, entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v') := by
        intro l hl hgl hbit
        exfalso
        rw [packMask8_getLsbD _ hl, hgl, beq_self_eq_true] at hbit; cases hbit
      exact insert_inner_loop_ok rb0 stackExtra
        mapPtr ctrl key val h₁_gl h₁_items rb.x11 rb.x13 k pos step entries₁ mapM
        hcode hsp_al hsp_bnd hk2 hk30 hlen hpos_lt hctrl_lo (by omega)
        hgl_bv hitems_bv hinv href hafter
        256 matchMask _ matchMask.isLt hm_ne hsub hdels0
        hrb_sp (insertUnsaved_trans hunsaved {})
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv1 rfl

/-! ## 4. Non-Empty Body Join (`+0x34`) & Top-Level `hashbrown_insert` Contract -/

/-- Shared non-empty body from `+0x34` (`0 < h₁.growthLeft.toNat`, `entries₁ ≠ []`), entered both
    when `growthLeft > 0` initially and after `reserve_rehash` on the slow path. -/
private theorem insert_nonempty_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs)
    (mapPtr key val : BitVec 64)
    (entries entries₁ : List BucketEntry) (h₁ : RawMapHdr) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hent₁_ne : entries₁ ≠ [])
    (hgrow₁ : 0 < h₁.growthLeft.toNat)
    (hdel₁_le : entries₁.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted)
    (hbud₁ : liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget)
    (hinv₁ : SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (href₁ : RefinesAssocMap entries₁ mapM)
    (hrb_sp : rb.sp = rb0.sp - 64#64)
    (hunsaved : InsertUnsavedPreserved rb0 rb)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = key)
    (hx2 : rb.x2 = val)
    (hx20 : rb.x20 = fxHash key)
    (hx21 : rb.x21 = fxState key) :
    Reaches onExit (pl.atomAddr hbInsertAtom.id + BitVec.ofNat 64 0x34)
      (ctx ∗ regsOwn rb ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h₁ ∗
        TableBackingOwn m.Block h₁ entries₁ ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (256 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          (hbInsertSpec ta.Pool m.Block mapPtr key val entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb') := by
  let stackExtra := 192 + Nat.max m.mallocStackNeed m.freeStackNeed
  have ⟨k, hk2, hk30, hlen⟩ : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries₁.length = 2 ^ k := by
    rcases hinv₁ with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
    · exact False.elim (hent₁_ne hnil)
    · exact ⟨k, hk2, hk30, hlen⟩
  have hempty_f : entries₁.isEmpty = false :=
    Bool.eq_false_iff.mpr fun he => hent₁_ne (List.isEmpty_iff.mp he)
  conv =>
    arg 3
    unfold TableBackingOwn
    rw [hempty_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
  apply Reaches.assert_pure
    (φ := h₁.bucketMask = BitVec.ofNat 64 (entries₁.length - 1) ∧
      h₁.growthLeft = BitVec.ofNat 64 h₁.growthLeft.toNat ∧
      h₁.items = BitVec.ofNat 64 h₁.items.toNat ∧
      h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length) ≠ 0#64 ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat % 16 = 0 ∧
      h₁.ctrl.toNat =
        (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + 16 * entries₁.length ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat +
        tableAllocBytes entries₁.length ≤ USER_VA_LIMIT ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat +
        tableAllocBytes entries₁.length ≤ 2 ^ 64)
    (by sep_frame)
  intro ⟨hbmask, hgl_bv, hitems_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
  have hctrl_lo : 16 * 2 ^ k ≤ h₁.ctrl.toNat := by omega
  have hctrl_bnd : h₁.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64 := by
    unfold tableAllocBytes at halloc_u64; omega
  have hrb_norm :
      rb = { rb with
        x0 := mapPtr, x1 := key, x2 := val,
        x20 := fxHash key, x21 := fxState key } := by
    cases rb
    simp only at hx0 hx1 hx2 hx20 hx21
    subst hx0 hx1 hx2 hx20 hx21; rfl
  conv => arg 3; rw [hrb_norm, ← ptsTo16_pair_eq_rawMapHdrOwn mapPtr h₁]
  -- `+0x34: lsr x8, x21, #57; +0x38: movi v1.2d, #-1; +0x3c: mov x13, xzr;`
  -- `+0x40: ldp x9, x10, [x0]; +0x44: mov x12, xzr; +0x48: dup v0.8b, w8`
  sym_steps 6
  let frame : SepProp :=
    ptsTo mapPtr .full (leBytes64 h₁.ctrl ++ leBytes64 h₁.bucketMask) ∗
    m.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes entries₁.length) ∗
    ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
      (liveTableCount entries₁) sc
  have hpre_ord : ∀ r1 : MachineRegs,
      (ctx ∗ regsOwn r1 ∗
        ptsTo mapPtr .full (leBytes64 h₁.ctrl ++ leBytes64 h₁.bucketMask) ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁.growthLeft ++ leBytes64 h₁.items) ∗
        ⌜h₁.bucketMask = BitVec.ofNat 64 (entries₁.length - 1) ∧
          h₁.growthLeft = BitVec.ofNat 64 h₁.growthLeft.toNat ∧
          h₁.items = BitVec.ofNat 64 h₁.items.toNat ∧
          h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length) ≠ 0#64 ∧
          (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat % 16 = 0 ∧
          h₁.ctrl.toNat =
            (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + 16 * entries₁.length ∧
          (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat +
            tableAllocBytes entries₁.length ≤ USER_VA_LIMIT ∧
          (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat +
            tableAllocBytes entries₁.length ≤ 2 ^ 64⌝ ∗
        m.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length))
          (tableAllocBytes entries₁.length) ∗
        TableBucketsOwn h₁.ctrl entries₁ ∗
        ptsTo h₁.ctrl .full (mirrorCtrlBytes entries₁.length (entries₁.map BucketEntry.ctrlByte)) ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc) ⊢
      (ctx ∗ regsOwn r1 ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) stackExtra ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h₁.growthLeft ++ leBytes64 h₁.items) ∗
        TableBucketsOwn h₁.ctrl entries₁ ∗
        ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries₁.map BucketEntry.ctrlByte)) ∗
        frame) := by
    intro r1
    dsimp only [frame]
    rw [hlen]
    sep_frame
  refine Reaches.mono_pre (hpre_ord _) ?_
  refine Reaches.mono_post
    (post' := insertLoopPost rb0 stackExtra mapPtr h₁.ctrl key val k entries₁ mapM frame)
    ?_ ?_
  · intro pc'
    unfold insertLoopPost insertExitPost
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    have hsb_eq : 64 + stackExtra = 256 + Nat.max m.mallocStackNeed m.freeStackNeed := by
      dsimp only [stackExtra]; omega
    rw [hsb_eq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    unfold insertBodyRes
    -- Pull `∃ₛ entries' gl' items'` across `⌜insertResOk ...⌝ ∗`
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun entries' => ?_
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun gl' => ?_
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun items' => ?_
    have hpure_pull :
        (⌜insertResOk (cliMapLookup key mapM) rb'⌝ ∗
          ⌜entries'.length = 2 ^ k ∧
            entries'.countP BucketEntry.isDeleted ≤ entries₁.countP BucketEntry.isDeleted ∧
            gl' = BitVec.ofNat 64 gl'.toNat ∧
            items' = BitVec.ofNat 64 items'.toNat ∧
            SwissTableInv entries' gl'.toNat items'.toNat ∧
            RefinesAssocMap entries' (cliMapInsert key val mapM)⌝ ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
          TableBucketsOwn h₁.ctrl entries' ∗
          ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)) ∗
          frame) =
        (⌜insertResOk (cliMapLookup key mapM) rb'⌝ ∗
          (⌜entries'.length = 2 ^ k ∧
            entries'.countP BucketEntry.isDeleted ≤ entries₁.countP BucketEntry.isDeleted ∧
            gl' = BitVec.ofNat 64 gl'.toNat ∧
            items' = BitVec.ofNat 64 items'.toNat ∧
            SwissTableInv entries' gl'.toNat items'.toNat ∧
            RefinesAssocMap entries' (cliMapInsert key val mapM)⌝ ∗
            (ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
              TableBucketsOwn h₁.ctrl entries' ∗
              ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)) ∗
              frame))) := by ac_rfl
    rw [hpure_pull]
    refine pure_sepConj_elim_left fun hres => ?_
    refine pure_sepConj_elim_left fun ⟨hlen', hdel', hgl'_bv, hitems'_bv, hinv', href'⟩ => ?_
    have hlen_eq : entries'.length = entries₁.length := hlen'.trans hlen.symm
    have hcost_eq : liveTableCost entries' = liveTableCost entries₁ :=
      liveTableCost_of_length_eq hlen_eq
    have hcnt_eq : liveTableCount entries' = liveTableCount entries₁ :=
      liveTableCount_of_length_eq hlen_eq
    have hnonempty' : entries'.isEmpty = false := by
      cases entries' with
      | nil => simp at hlen'; have := Nat.two_pow_pos k; omega
      | cons _ _ => rfl
    let h' : RawMapHdr :=
      { ctrl := h₁.ctrl, bucketMask := h₁.bucketMask, growthLeft := gl', items := items' }
    have hhdr_eq :
        (ptsTo mapPtr .full (leBytes64 h₁.ctrl ++ leBytes64 h₁.bucketMask) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items')) =
          rawMapHdrOwn mapPtr .full h' :=
      ptsTo16_pair_eq_rawMapHdrOwn mapPtr h'
    have hback' :
        (m.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length))
            (tableAllocBytes entries₁.length) ∗
          TableBucketsOwn h₁.ctrl entries' ∗
          ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte))) ⊢
        TableBackingOwn m.Block h' entries' := by
      unfold TableBackingOwn
      rw [hnonempty']
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [h']
      rw [hlen_eq, ← hlen]
      rw [hlen] at hbmask halloc_ne halloc_al hctrl_nat halloc_uva halloc_u64 ⊢
      exact pure_sepConj_intro_left
        ⟨hbmask, hgl'_bv, hitems'_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
        Entails.rfl
    have hu64' :
        (rawMapHdrOwn mapPtr .full h' ∗
          (m.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length))
              (tableAllocBytes entries₁.length) ∗
            TableBucketsOwn h₁.ctrl entries' ∗
            ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)))) ⊢
        U64MapOwn m.Block mapPtr entries' (cliMapInsert key val mapM) := by
      refine Entails.trans (sepConj_mono_right _ hback') ?_
      unfold U64MapOwn
      refine Entails.trans ?_ (sepExists_intro _ h')
      exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv', href'⟩ Entails.rfl
    have hspatial_rearr :
        (ptsTo (mapPtr + 16#64) .full (leBytes64 gl' ++ leBytes64 items') ∗
          TableBucketsOwn h₁.ctrl entries' ∗
          ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)) ∗
          frame) =
        ((rawMapHdrOwn mapPtr .full h' ∗
            (m.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length))
                (tableAllocBytes entries₁.length) ∗
              TableBucketsOwn h₁.ctrl entries' ∗
              ptsTo h₁.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries'.map BucketEntry.ctrlByte)))) ∗
          ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
            (liveTableCount entries') sc) := by
      dsimp only [frame]
      rw [← hhdr_eq, hcost_eq, hcnt_eq]
      ac_rfl
    rw [hspatial_rearr]
    dsimp only [hbInsertSpec]
    refine Entails.trans ?_ (sepExists_intro _ entries')
    refine pure_sepConj_intro_left ?_ (sepConj_mono_left _ hu64')
    refine ⟨Nat.le_trans hdel' hdel₁_le, ?_, hres⟩
    rw [hcost_eq]; exact hbud₁
  · have hbmask_pow : h₁.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) := by rw [hbmask, hlen]
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have hx8_init :
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then fxState key >>> 57
         else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then (fxState key).sshiftRight 57
         else fxState key >>> 57 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) =
          (h2Tag key).zeroExtend 64 := by
      simp only [hubfm, ↓reduceIte, fxState_ushiftRight_57_eq_zeroExtend]
    have hv0_init :
        Arm64.mapSimdLanes false 8 0#128
          (fun _ =>
            ((if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then fxState key >>> 57
              else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then (fxState key).sshiftRight 57
              else fxState key >>> 57 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)).zeroExtend 128) &&&
              255#128) =
          pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) := by
      rw [mapSimdLanes_eq_pureMapSimdLanes, hx8_init,
          show (255#128 : BitVec 128) = 0xff#128 from rfl, dup_h2Tag_eq_ins]
    have hv1_init :
        (340282366920938463463374607431768211455#128 : BitVec 128).truncate 64 =
          0xffffffffffffffff#64 := rfl
    have hx20_init :
        fxHash key &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) 0) := by
      rw [and_two_pow_sub_one_eq_ins _ hk30]
      unfold probeGroupPos; simp
    exact insert_probe_loop_ok rb0 stackExtra
      mapPtr h₁.ctrl key val h₁.growthLeft h₁.items k entries₁ mapM
      hcode hsp_al hsp_bnd hmap_al hmap_bnd hk2 hk30 hlen
      hctrl_lo hctrl_bnd hgrow₁ hgl_bv hitems_bv hinv₁ href₁
      (2 ^ k) 0 _ (by omega)
      (fun _ _ hs => by omega)
      (fun _ _ hs => by omega)
      hrb_sp (insertUnsaved_trans hunsaved {})
      rfl rfl rfl hx8_init rfl hbmask_pow rfl (Or.inl rfl) hx20_init hv0_init hv1_init

private theorem reaches_mono_spatial {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R1 R2 : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (htail : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R2) post)
    (hframe : R1 ⊢ R2) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hframe)) htail

/-- Atom-level proof of `hbInsertAtom` (`hashbrown_insert`), parameterized by `hreserve`. -/
theorem hb_insert_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hbInsertAtom.id) ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp_al
  dsimp only [hbInsertSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = mapPtr ∧ rb0.x1 = k ∧ rb0.x2 = v ∧
      InsertBudgetOk entries k mapM netBudget liveUsed)
    (by sep_frame)
  intro ⟨hx0, hx1, hx2, hbud⟩
  -- Unpack `U64MapOwn m.Block mapPtr entries mapM`
  unfold U64MapOwn
  have hpure_u64 :
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (256 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        (⌜rb0.x0 = mapPtr ∧ rb0.x1 = k ∧ rb0.x2 = v ∧
          InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
          (∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              RefinesAssocMap entries mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn m.Block h entries) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc)) ⊢
      (∃ₛ h : RawMapHdr,
        ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (256 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          ⌜mapPtr ≠ 0#64 ∧
            mapPtr.toNat % 8 = 0 ∧
            mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
            SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
            RefinesAssocMap entries mapM⌝ ∗
          rawMapHdrOwn mapPtr .full h ∗
          TableBackingOwn m.Block h entries ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) := by
    have h1 :
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (256 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          (⌜rb0.x0 = mapPtr ∧ rb0.x1 = k ∧ rb0.x2 = v ∧
            InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
            (∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                RefinesAssocMap entries mapM⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn m.Block h entries) ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc)) ⊢
        ((ctx ∗ regsOwn rb0 ∗
            StackBelow rb0.sp (256 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc) ∗
          ∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              RefinesAssocMap entries mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn m.Block h entries) := by sep_frame
    refine Entails.trans h1 ?_
    rw [sepExists_sepConj_right]
    refine sepExists_mono fun h => ?_
    sep_frame
  refine Reaches.mono_pre hpure_u64 ?_
  refine Reaches.exists_left fun h => ?_
  apply Reaches.assert_pure
    (φ := mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      RefinesAssocMap entries mapM)
    (by sep_frame)
  intro ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
  -- Allocate 64-byte stack frame (`+0x00..+0x2c`)
  sym_stack_alloc 64
  have hsp_bnd : 64 ≤ rb0.sp.toNat := hsp_bound
  rw [show (256 + Nat.max m.mallocStackNeed m.freeStackNeed) - 64 =
      192 + Nat.max m.mallocStackNeed m.freeStackNeed by omega]
  have h16_lt : mapPtr.toNat + 16 < 2 ^ 64 := by omega
  have h16_al : (mapPtr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  have h16_bnd : (mapPtr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  have hrb0_norm : regsOwn rb0 = regsOwn { rb0 with x0 := mapPtr, x1 := k, x2 := v } := by
    refine congrArg regsOwn ?_
    cases rb0; simp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  rw [hrb0_norm]
  conv =>
    arg 3
    unfold rawMapHdrOwn
  -- `+0x00..+0x2c` (stack spills, `FX_SEED`, `mul x21`, `ldr x8, [x0, #0x10]`, `eor x20`)
  sym_steps 12
  have hsp_off24 : (rb0.sp - 64#64) + 16#64 + 8#64 = (rb0.sp - 64#64) + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have hsp_off48 : (rb0.sp - 64#64) + 24#64 + 24#64 = (rb0.sp - 64#64) + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have hpack_pro : ∀ r_pro : MachineRegs,
      (ctx ∗ regsOwn r_pro ∗
        ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
        ptsTo (((rb0.sp - 64#64) + 16#64 + 8#64) + 24#64) .full
          (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit ((rb0.sp - 64#64) + 16#64 + 8#64) 8 ∗
        ptsTo ((rb0.sp - 64#64) + 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 64#64) + 16#64) .full (leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        ⌜mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          RefinesAssocMap entries mapM⌝ ∗
        ptsToU64 mapPtr .full h.ctrl ∗
        ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
      (ctx ∗ regsOwn r_pro ∗
        insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc) := by
    intro r_pro
    rw [hsp_off24, hsp_off48]
    unfold insertSavedStackOwn rawMapHdrOwn ptsToU64
    dsimp only
    sep_frame
  refine Reaches.mono_pre (hpack_pro _) ?_
  -- `+0x30: cbz x8, +0x13c`
  sym_branch hgl_zero
  · -- Slow path (`h.growthLeft == 0#64`, `+0x13c..+0x160`): call `reserve_rehash`!
    have hgl0 : h.growthLeft = 0#64 := eq_of_beq hgl_zero
    have hgl_nat0 : h.growthLeft.toNat = 0 := by rw [hgl0]; rfl
    have hfull_or_nil :
        entries = [] ∨
          entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
            fullCapacity entries.length := by
      rcases hinv with ⟨hnil, _⟩ | ⟨k₀, _, _, hlen₀, hitems₀, hcap₀, _⟩
      · exact Or.inl hnil
      · right
        rw [← hlen₀] at hcap₀
        omega
    -- Repack `U64MapOwn` before `+0x150: bl reserve_rehash`
    have hrepack_u64 : ∀ r_sl : MachineRegs,
        (ctx ∗ regsOwn r_sl ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          rawMapHdrOwn mapPtr .full h ∗
          TableBackingOwn m.Block h entries ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
        (ctx ∗ regsOwn r_sl ∗
          insertSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          U64MapOwn m.Block mapPtr entries mapM ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) := by
      intro r_sl
      have hu :
          rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn m.Block h entries ⊢
            U64MapOwn m.Block mapPtr entries mapM := by
        unfold U64MapOwn
        refine Entails.trans ?_ (sepExists_intro _ h)
        exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ Entails.rfl
      have hassoc :
          (rawMapHdrOwn mapPtr .full h ∗
            (TableBackingOwn m.Block h entries ∗
              ta.Pool netBudget liveUsed (liveTableCount entries) sc)) =
          ((rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn m.Block h entries) ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc) := by ac_rfl
      rw [hassoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ hu))))
    refine Reaches.mono_pre (hrepack_u64 _) ?_
    -- `+0x13c: mov x22, x1; +0x140: mov w1, #1; +0x144: mov w3, #1; +0x148: mov x19, x0; +0x14c: mov x23, x2`
    sym_steps 5
    have hven_rehash := hpl_app.ven_hb_insert_rehash
    have hsp_sub_al : (rb0.sp - 64#64).toNat % 16 = 0 := by
      have hle : (64#64 : BitVec 64) ≤ rb0.sp := by
        rw [BitVec.le_def]; change 64 ≤ rb0.sp.toNat; omega
      rw [BitVec.toNat_sub_of_le hle]
      have c64 : (64#64 : BitVec 64).toNat = 64 := rfl
      rw [c64]; omega
    -- `+0x150: bl reserve_rehash`
    sym_call hreserve
    -- `+0x154: mov x0, x19; +0x158: mov x1, x22; +0x15c: mov x2, x23; +0x160: b +0x34`
    sym_steps 4
    conv =>
      arg 3
      dsimp only [reserveRehashOneSpec]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun entries₁ => ?_
    refine Reaches.exists_left fun h₁ => ?_
    apply Reaches.assert_pure
      (φ := entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        RefinesAssocMap entries₁ mapM)
      (by sep_frame; simp_all)
    intro ⟨hent₁_ne, hgrow₁, hdel₁_0, hbud₁, _, _, _, hinv₁, href₁⟩
    have hdel₁_le : entries₁.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted := by
      rw [hdel₁_0]; exact Nat.zero_le _
    refine reaches_mono_spatial
      (R2 := insertSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 64#64) (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h₁ ∗
        TableBackingOwn m.Block h₁ entries₁ ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc)
      ?_ (by sep_frame)
    exact insert_nonempty_body_ok m ta rb0 _
      mapPtr k v entries entries₁ h₁ mapM netBudget liveUsed sc
      hcode hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd
      hent₁_ne hgrow₁ hdel₁_le hbud₁ hinv₁ href₁
      rfl
      { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
      rfl rfl rfl rfl rfl
  · -- Fast path (`h.growthLeft != 0#64`, fallthrough directly to `+0x34`)!
    have hgl_ne0 : h.growthLeft ≠ 0#64 := fun hz => by
      rw [hz] at hgl_zero; simp at hgl_zero
    have hgrow : 0 < h.growthLeft.toNat := by
      by_cases hz : h.growthLeft.toNat = 0
      · exact False.elim (hgl_ne0 (BitVec.eq_of_toNat_eq hz))
      · omega
    have hent_ne : entries ≠ [] := by
      intro hnil; subst hnil
      have ⟨hz, _⟩ := SwissTableInv_of_nil hinv
      omega
    have hcost_cancel : liveUsed - liveTableCost entries + liveTableCost entries = liveUsed :=
      Nat.sub_add_cancel hbud.1
    have hbud0 : liveUsed - liveTableCost entries + liveTableCost entries ≤ netBudget := by
      rw [hcost_cancel]; exact hbud.2.1
    have hpool_eq :
        ta.Pool netBudget liveUsed (liveTableCount entries) sc =
          ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries)
            (liveTableCount entries) sc := by
      rw [hcost_cancel]
    rw [hpool_eq]
    exact insert_nonempty_body_ok m ta rb0 _
      mapPtr k v entries entries h mapM netBudget liveUsed sc
      hcode hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd
      hent_ne hgrow (Nat.le_refl _) hbud0 hinv href
      rfl {} rfl rfl rfl rfl rfl

/-- Public symbol-level contract for `hashbrown_insert`, parameterized by `hreserve` so
    `Insert.lean` compiles independently in parallel with `ReserveRehash.lean`. -/
theorem hb_insert_with_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_insert") ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_hb_insert]
  exact hb_insert_atom_ok m ta mapPtr k v entries mapM netBudget liveUsed sc
    hpl_app hcode hreserve

end CaseStudies.Hashbrown

end
