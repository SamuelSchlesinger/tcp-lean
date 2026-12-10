/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnlinkPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedPure
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase

/-!
# Spatial Slot-Vacating, Canary-Read, and Group-Collapse Lemmas (`NontrivialFreeSlotSep`)
-/

@[expose] public section
set_option autoImplicit false
namespace VerifiedLibraries.Mallocng
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem bv64_sub4_add1 (a : BitVec 64) : (a - 4#64) + 1#64 = a - 3#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem bv64_sub4_add4 (a : BitVec 64) : (a - 4#64) + 4#64 = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-4#64 : BitVec 64) + 4#64 = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_add5_sub5 (a : BitVec 64) : (a + 5#64) - 5#64 = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (5#64 : BitVec 64) + (-5#64) = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_add_ofNat_sub4 (a : BitVec 64) {m : Nat} (hm : 4 ≤ m) :
    (a + BitVec.ofNat 64 m) - 4#64 = a + BitVec.ofNat 64 (m - 4) := by
  conv => lhs; arg 1; arg 2; rw [show m = (m - 4) + 4 by omega]
  rw [BitVec.ofNat_add]; change ((a + (BitVec.ofNat 64 (m - 4) + 4#64)) - 4#64) = _
  rw [← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc (a + _),
      show (4#64 : BitVec 64) + (-4#64) = 0#64 from rfl, BitVec.add_zero]

private theorem bupd_left_sep {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)
private theorem bupd_right_sep {P Q R : SepProp} (h : Q ⊢ |==> R) : (P ∗ Q) ⊢ |==> (P ∗ R) :=
  Entails.trans (sepConj_mono Entails.rfl h) (bupd_frame_l P R)
private theorem bupd_both_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)
def vacatedHdr3 (off : Nat) : BitVec 8 × BitVec 16 :=
  if off == 0 then (0xff#8, 0#16) else (0xe0#8, BitVec.ofNat 16 off)
def nestedVacatedHdr3 (pidx baseOffUnits poff : Nat) : BitVec 8 × BitVec 16 :=
  if poff == 0 then ((BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8, BitVec.ofNat 16 (baseOffUnits + poff))
  else (0xe0#8, BitVec.ofNat 16 poff)
def groupMetaOnlySep (g : Pure.GroupDesc) : SepProp :=
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)
def groupHdrOnlySep (g : Pure.GroupDesc) : SepProp :=
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗ ptsToUninit (g.groupAddr + 9#64) 3
def groupTailSepAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  if 0 < g.mapPages then
    ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
    anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
  else if 12 + cnt * g.stride < g.nestedBytes then
    ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
  else emp

abbrev groupTailSep (g : Pure.GroupDesc) : SepProp := groupTailSepAt .gib64 g

@[simp] theorem groupTailSepAt_gib64 : groupTailSepAt .gib64 = groupTailSep := rfl

theorem groupSepAt_eq_parts {vg : VaGranularity} (g : Pure.GroupDesc) :
    groupSepAt vg g = (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) := by
  unfold groupSepAt groupMetaOnlySep groupHdrOnlySep groupTailSepAt; dsimp only; ac_rfl

theorem groupSep_eq_parts (g : Pure.GroupDesc) :
    groupSep g = (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSep g) := by
  simpa [groupSepAt_gib64] using groupSepAt_eq_parts (vg := .gib64) g

@[simp] theorem slotSep_set_slots (g : Pure.GroupDesc) (s' : List Pure.SlotStatus)
    (pair : Pure.SlotStatus × Nat) : slotSep { g with slots := s' } pair = slotSep g pair := rfl
@[simp] theorem groupMetaOnlySep_set_slots (g : Pure.GroupDesc) (s' : List Pure.SlotStatus) :
    groupMetaOnlySep { g with slots := s' } = groupMetaOnlySep g := rfl
@[simp] theorem groupHdrOnlySep_set_slots (g : Pure.GroupDesc) (s' : List Pure.SlotStatus) :
    groupHdrOnlySep { g with slots := s' } = groupHdrOnlySep g := rfl
@[simp] theorem groupTailSepAt_set_slots {vg : VaGranularity} (g : Pure.GroupDesc) (s' : List Pure.SlotStatus) :
    groupTailSepAt vg { g with slots := s' } = groupTailSepAt vg g := rfl
@[simp] theorem groupTailSep_set_slots (g : Pure.GroupDesc) (s' : List Pure.SlotStatus) :
    groupTailSep { g with slots := s' } = groupTailSep g := rfl

theorem zipIdx_go_set {α : Type} (xs : List α) (k idx : Nat) (v : α) :
    (xs.set idx v).zipIdx k = (xs.zipIdx k).set idx (v, k + idx) := by
  induction xs generalizing k idx with
  | nil => simp
  | cons x xs ih =>
    cases idx with
    | zero => simp [Nat.add_zero]
    | succ idx =>
      simp only [List.set_cons_succ, List.zipIdx_cons, ih (k + 1) idx, show k + 1 + idx = k + (idx + 1) by omega]

theorem zipIdx_set_eq {α : Type} (xs : List α) (idx : Nat) (v : α) :
    (xs.set idx v).zipIdx = xs.zipIdx.set idx (v, idx) := by simpa using zipIdx_go_set xs 0 idx v

theorem groupSepAt_extract_slot {vg : VaGranularity} (g : Pure.GroupDesc) (idx : Nat) (hidx : idx < g.slots.length) :
    groupSepAt vg g = (slotSep g (g.slots[idx]'hidx, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  rw [groupSepAt_eq_parts, sepList_extract (slotSep g) g.slots.zipIdx idx hzlen,
      show g.slots.zipIdx[idx]'hzlen = (g.slots[idx]'hidx, idx) by simp]
  unfold Pure.eraseAt; ac_rfl

theorem groupSep_extract_slot (g : Pure.GroupDesc) (idx : Nat) (hidx : idx < g.slots.length) :
    groupSep g = (slotSep g (g.slots[idx]'hidx, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g) := by
  simpa [groupSepAt_gib64] using groupSepAt_extract_slot (vg := .gib64) g idx hidx

theorem groupSepAt_replace_slot {vg : VaGranularity} (g : Pure.GroupDesc) (idx : Nat) (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    (slotSep g (sl', idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
     sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) =
    groupSepAt vg { g with slots := g.slots.set idx sl' } := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  rw [groupSepAt_eq_parts]
  simp only [groupMetaOnlySep_set_slots, groupHdrOnlySep_set_slots, groupTailSepAt_set_slots, zipIdx_set_eq]
  change _ = _ ∗ _ ∗ sepList (slotSep g) (g.slots.zipIdx.set idx (sl', idx)) ∗ _
  rw [← sepList_set (slotSep g) g.slots.zipIdx idx hzlen (sl', idx)]; unfold Pure.eraseAt; ac_rfl

theorem groupSep_replace_slot (g : Pure.GroupDesc) (idx : Nat) (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    (slotSep g (sl', idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
     sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g) =
    groupSep { g with slots := g.slots.set idx sl' } := by
  simpa [groupSepAt_gib64] using groupSepAt_replace_slot (vg := .gib64) g idx hidx sl'

/-! ## 2. Uniform IB-Header Exposure (`off = 0` & `0 < off`) -/

def activeSlotOuterPrefixSep (slot : BitVec 64) (offUnits : Nat) : SepProp :=
  if offUnits == 0 then emp
  else
    ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 offUnits)) ∗
    ptsToUninit slot (16 * offUnits - 4)

theorem activeSlotPrefixSep_expose_ibHdr (slot : BitVec 64)
    (idx remSlack baseOffUnits offUnits : Nat) :
    let p := slot + BitVec.ofNat 64 (16 * offUnits)
    activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits =
      (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOffUnits + offUnits)) ∗
       activeSlotOuterPrefixSep slot offUnits) := by
  unfold activeSlotPrefixSep activeSlotOuterPrefixSep
  by_cases h0 : offUnits == 0
  · have hr := beq_iff_eq.mp h0; subst hr; simp [BitVec.add_zero, sepConj_emp]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; ac_rfl

theorem nestedSlotPrefixSep_expose_hdr (slot : BitVec 64) (idx baseOffUnits offUnits : Nat) :
    let p := slot + BitVec.ofNat 64 (16 * offUnits)
    let nestedHdr := [0#8, (BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++
      leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))
    nestedSlotPrefixSep slot idx baseOffUnits offUnits =
      (ptsTo (p - 4#64) .full nestedHdr ∗ activeSlotOuterPrefixSep slot offUnits) := by
  unfold nestedSlotPrefixSep activeSlotOuterPrefixSep
  by_cases h0 : offUnits == 0
  · have hr := beq_iff_eq.mp h0; subst hr; simp [BitVec.add_zero, sepConj_emp]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; ac_rfl

/-! ## 3. `[slotEnd] = 0#8` Canary Extraction Across `sepList groupSep` -/

private theorem ptsTo_zero_cons (addr : BitVec 64) (b1 : BitVec 8) (v16 : BitVec 16) :
    ptsTo addr .full ([0#8, b1] ++ leBytes16 v16) =
      (ptsTo addr .full [0#8] ∗ ptsTo (addr + 1#64) .full ([b1] ++ leBytes16 v16)) :=
  ptsTo_append (bs1 := [0#8]) (bs2 := [b1] ++ leBytes16 v16) (by simp)

theorem slotSep_first_byte_zero (g : Pure.GroupDesc) (sl : Pure.SlotStatus) (j : Nat) :
    ∃ Rest : SepProp, slotSep g (sl, j) = (ptsTo (g.slotAddr j - 4#64) .full [0#8] ∗ Rest) := by
  cases sl with
  | free h3 =>
    cases h3 with
    | none => unfold slotSep; exact ⟨_, rfl⟩
    | some p =>
      rcases p with ⟨b3, off16⟩; unfold slotSep; dsimp only; rw [ptsTo_zero_cons, sepConj_assoc]; exact ⟨_, rfl⟩
  | userAlloc aid req off =>
    unfold slotSep activeSlotPrefixSep Pure.ibHeaderBytes; dsimp only
    by_cases h0 : off == 0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, ptsTo_zero_cons, sepConj_assoc] <;>
      exact ⟨_, rfl⟩
  | nestedGroup cgid preq off =>
    unfold slotSep nestedSlotPrefixSep; dsimp only
    by_cases h0 : off == 0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, ptsTo_zero_cons, sepConj_assoc] <;>
      exact ⟨_, rfl⟩

theorem activeSlotSuffixSep_first_byte_zero (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hpos : 0 < remSlack) (hend : pEnd + BitVec.ofNat 64 remSlack = slotEnd) :
    ∃ Rest : SepProp, activeSlotSuffixSep pEnd slotEnd remSlack = (ptsTo pEnd .full [0#8] ∗ Rest) := by
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : remSlack ≤ 4
  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    by_cases h5 : remSlack == 5
    · have hr := beq_iff_eq.mp h5; subst hr
      simp only [beq_self_eq_true, ↓reduceIte, show slotEnd - 5#64 = pEnd by rw [← hend]; exact bv64_add5_sub5 pEnd]
      rw [ptsTo_append (bs1 := [0#8]) (bs2 := leBytes32 5#32) (by simp)]; exact ⟨_, rfl⟩
    · simp only [h5, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem mem_eraseAt_of_ne_idx {α : Type} {xs : List α} {k i : Nat}
    (hk : k < xs.length) (hne : k ≠ i) : xs[k]'hk ∈ Pure.eraseAt xs i := by
  unfold Pure.eraseAt
  by_cases hlt : k < i
  · have hlen : k < (xs.take i).length := by simp; omega
    have heq : (xs.take i)[k]'hlen = xs[k]'hk := List.getElem_take
    exact List.mem_append_left _ (heq ▸ List.getElem_mem hlen)
  · have hlen : k - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
    have heq : (xs.drop (i + 1))[k - (i + 1)]'hlen = xs[k]'hk := by rw [List.getElem_drop]; congr 1; omega
    exact List.mem_append_right _ (heq ▸ List.getElem_mem hlen)

private theorem nodup_map_getElem_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : f (xs[i]'hi) = f (xs[j]'hj)) : i = j := by
  induction xs generalizing i j with
  | nil => nomatch hi
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))))
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))))
    · exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem pull_mid3 (L A M R : SepProp) : L ∗ (A ∗ M) ∗ R = A ∗ (L ∗ M ∗ R) := by ac_rfl
private theorem pull_hit7 (A B C D E F G : SepProp) :
    A ∗ B ∗ (((C ∗ (D ∗ E)) ∗ F) ∗ G) = D ∗ (A ∗ B ∗ C ∗ E ∗ F ∗ G) := by ac_rfl
private theorem pull_rec_in (A B C D E F : SepProp) :
    (A ∗ B ∗ C ∗ D ∗ E) ∗ F = (A ∗ B ∗ C) ∗ (D ∗ E ∗ F) := by ac_rfl
private theorem pull_rec_out (A B C D E : SepProp) :
    A ∗ B ∗ (C ∗ (D ∗ E)) = D ∗ (A ∗ B ∗ C ∗ E) := by ac_rfl

private theorem slotEndCanary_aux {vg : VaGranularity} (fuel : Nat) {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    ∀ {g : Pure.GroupDesc} {idx : Nat} (gs : List Pure.GroupDesc),
      g ∈ st.groups → 48 - g.sc ≤ fuel → idx < g.slots.length → (∀ h ∈ st.groups, g.sc < h.sc → h ∈ gs) →
      ∃ Rest : SepProp,
        (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗ sepList (groupSepAt vg) gs) =
        (ptsTo (g.slotEndAddr idx) .full [0#8] ∗ Rest) := by
  induction fuel with
  | zero =>
    intro g idx gs hg_mem hfuel hidx _hgs
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem
    rcases hgw.2.2.2.2.2.2.2.2.1 with hsc48 | hsc63
    · omega
    · have ⟨hlast0, hmap_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
      have hsl_len := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 : idx = 0 := by omega
      subst h0; unfold groupTailSepAt Pure.GroupDesc.slotEndAddr
      simp only [hmap_pos, ↓reduceIte, hlast0, pull_mid3]; exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro g idx gs hg_mem hfuel hidx hgs
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem
    have hsl_len := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hnext : idx + 1 < g.slots.length
    · have hz_next : idx + 1 < g.slots.zipIdx.length := by simp [hnext]
      have hmem_er := mem_eraseAt_of_ne_idx hz_next (by omega : idx + 1 ≠ idx)
      rw [show g.slots.zipIdx[idx + 1]'hz_next = (g.slots[idx + 1]'hnext, idx + 1) by simp] at hmem_er
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem_er
      rw [sepList_extract (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) k hk, hkeq]
      obtain ⟨RestSlot, hsl0⟩ := slotSep_first_byte_zero g (g.slots[idx + 1]'hnext) (idx + 1)
      have haddr : g.slotAddr (idx + 1) - 4#64 = g.slotEndAddr idx := by
        unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
        rw [bv64_add_ofNat_sub4 g.groupAddr (by omega)]; congr 2; omega
      rw [hsl0, haddr, sepConj_assoc, sepConj_assoc]; exact ⟨_, rfl⟩
    · have hlast_eq : idx = g.lastIdx := by omega
      subst hlast_eq
      by_cases hmap : 0 < g.mapPages
      · unfold groupTailSepAt Pure.GroupDesc.slotEndAddr; simp only [hmap, ↓reduceIte, pull_mid3]; exact ⟨_, rfl⟩
      · have hmap0 : g.mapPages = 0 := by omega
        by_cases htail : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
        · unfold groupTailSepAt Pure.GroupDesc.slotEndAddr; simp only [hmap, ↓reduceIte, htail, pull_mid3]; exact ⟨_, rfl⟩
        · have hnb_eq : g.nestedBytes = 12 + (g.lastIdx + 1) * g.stride := by
            have := (hgw.2.2.2.2.2.2.2.2.2.2.2.2.1 hmap0).2.1; omega
          cases hps : g.parentSlot with
          | none => have := hgw.2.2.2.2.2.2.2.2.2.2.1.mp hps; omega
          | some pair =>
            rcases pair with ⟨pid, pidx⟩
            obtain ⟨pg, hpg_mem, _hpid, hpidx, preq, poff, hpslot⟩ :=
              hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem pid pidx hps
            have hpgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg hpg_mem
            have hpw_idx := hpgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
            rw [hpslot] at hpw_idx
            obtain ⟨_, _, _, hp_fit, cg, hcg_mem, hcg_id, hcg_sc, _, _, _, hcg_addr, hpreq⟩ := hpw_idx
            obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg_mem
            obtain ⟨i2, hi2, hcg_eq⟩ := List.getElem_of_mem hcg_mem
            have hi_eq := nodup_map_getElem_inj
              hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi2 hi1 (by rw [hcg_eq, hcg_id])
            subst hi_eq; subst hcg_eq
            let g := st.groups[i2]'hi2
            obtain ⟨pPos, hpPos, hpPos_eq⟩ := List.getElem_of_mem (hgs pg hpg_mem hcg_sc)
            rw [sepList_extract (groupSepAt vg) gs pPos hpPos, hpPos_eq, groupSepAt_extract_slot pg pidx hpidx, hpslot]
            have hpEnd_eq : pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff + preq) = g.slotEndAddr g.lastIdx := by
              unfold Pure.GroupDesc.slotEndAddr; rw [hcg_addr, hpreq, hnb_eq, ← bv64_add_ofNat_add]
            let premSlack := (pg.stride - 4) - (16 * poff + preq)
            have hm_pg : (pidx + 1) * pg.stride = pidx * pg.stride + pg.stride := by rw [Nat.add_mul, Nat.one_mul]
            by_cases hrem : 0 < premSlack
            · have hpEnd_slack : (pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff + preq)) +
                  BitVec.ofNat 64 premSlack = pg.slotEndAddr pidx := by
                unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
                rw [bv64_add_ofNat_add, bv64_add_ofNat_add]; congr 2; omega
              obtain ⟨RestSuf, hsuf0⟩ := activeSlotSuffixSep_first_byte_zero _ (pg.slotEndAddr pidx) hrem hpEnd_slack
              have hsl_pg : slotSep pg (.nestedGroup g.groupId preq poff, pidx) =
                  (nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff ∗
                   activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff + preq))
                     (pg.slotEndAddr pidx) premSlack) := rfl
              rw [hsl_pg, hsuf0, hpEnd_eq, pull_hit7]; exact ⟨_, rfl⟩
            · have hslEnd_eq : g.slotEndAddr g.lastIdx = pg.slotEndAddr pidx := by
                rw [← hpEnd_eq]; unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
                rw [bv64_add_ofNat_add]; congr 2; omega
              have hgs' : ∀ h ∈ st.groups, pg.sc < h.sc → h ∈ Pure.eraseAt gs pPos := fun h hh_mem hh_sc => by
                obtain ⟨kh, hkh, rfl⟩ := List.getElem_of_mem (hgs h hh_mem (by omega))
                exact mem_eraseAt_of_ne_idx hkh (by intro hkeq; subst hkeq; rw [hpPos_eq] at hh_sc; omega)
              obtain ⟨RestIH, hih⟩ := ih (Pure.eraseAt gs pPos) hpg_mem (by omega) hpidx hgs'
              have heq_er : gs.take pPos ++ gs.drop (pPos + 1) = Pure.eraseAt gs pPos := rfl
              rw [heq_er, pull_rec_in, hih, hslEnd_eq, pull_rec_out]; exact ⟨_, rfl⟩

theorem slotEndCanary_extract {vg : VaGranularity} {st : Pure.MallocngState} {gPos idx : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length) :
    let g := st.groups[gPos]'hgPos
    ∃ Rest : SepProp,
      (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
       sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
      (ptsTo (g.slotEndAddr idx) .full [0#8] ∗ Rest) := by
  refine slotEndCanary_aux (48 - (st.groups[gPos]'hgPos).sc) hinv (Pure.eraseAt st.groups gPos)
    (List.getElem_mem hgPos) (Nat.le_refl _) hidx fun h hh_mem hh_sc => ?_
  obtain ⟨kh, hkh, rfl⟩ := List.getElem_of_mem hh_mem
  exact mem_eraseAt_of_ne_idx hkh (by intro hkeq; subst hkeq; omega)

/-! ## 4. `|==>` Collapsing Lemmas (`vacateSlot_sep` & All-Free Group Collapse) -/

theorem activeSlotSuffixSep_to_uninit (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (h64 : remSlack ≤ 2 ^ 64) (hend : pEnd + BitVec.ofNat 64 remSlack = slotEnd) :
    activeSlotSuffixSep pEnd slotEnd remSlack ⊢ |==> ptsToUninit pEnd remSlack := by
  unfold activeSlotSuffixSep
  by_cases h0 : remSlack == 0
  · have hr := beq_iff_eq.mp h0; subst hr; simp [bupd_intro]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < remSlack := by have : remSlack ≠ 0 := fun h => h0 (beq_iff_eq.mpr h); omega
    by_cases h4 : remSlack ≤ 4
    · simp only [h4, ↓reduceIte]
      conv => rhs; arg 1; arg 2; rw [show remSlack = 1 + (remSlack - 1) by omega]
      rw [ptsToUninit_add (by omega)]; exact bupd_left_sep (ptsTo_uninit_of_full pEnd [0#8])
    · simp only [h4, ↓reduceIte]
      by_cases h5 : remSlack == 5
      · have hr := beq_iff_eq.mp h5; subst hr
        simp only [beq_self_eq_true, ↓reduceIte, show slotEnd - 5#64 = pEnd by rw [← hend]; exact bv64_add5_sub5 pEnd]
        exact ptsTo_uninit_of_full pEnd ([0#8] ++ leBytes32 5#32)
      · simp only [h5, Bool.false_eq_true, ↓reduceIte]
        have hr6 : 6 ≤ remSlack := by have : remSlack ≠ 5 := fun h => h5 (beq_iff_eq.mpr h); omega
        have hs5 : slotEnd - 5#64 = pEnd + BitVec.ofNat 64 (remSlack - 5) := by
          rw [← hend]; conv => lhs; arg 1; arg 2; rw [show remSlack = (remSlack - 5) + 5 by omega]
          rw [BitVec.ofNat_add]; change ((pEnd + (BitVec.ofNat 64 (remSlack - 5) + 5#64)) - 5#64) = _
          rw [← BitVec.add_assoc]; exact bv64_add5_sub5 _
        rw [hs5]
        refine Entails.trans (bupd_both_sep (ptsTo_uninit_of_full pEnd [0#8])
          (bupd_right_sep (ptsTo_uninit_of_full (pEnd + BitVec.ofNat 64 (remSlack - 5))
            ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack))))) (bupd_mono ?_)
        have hm1 := (ptsToUninit_add (addr := pEnd + 1#64) (m := remSlack - 6) (n := 5) (by omega)).symm
        rw [show (pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6) = pEnd + BitVec.ofNat 64 (remSlack - 5) by
          change pEnd + BitVec.ofNat 64 1 + BitVec.ofNat 64 (remSlack - 6) = _
          rw [bv64_add_ofNat_add]; congr 2; omega] at hm1
        change (ptsToUninit pEnd 1 ∗ (ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
          ptsToUninit (pEnd + BitVec.ofNat 64 (remSlack - 5)) 5)) ⊢ _
        rw [hm1, show remSlack - 6 + 5 = remSlack - 1 by omega]
        change (ptsToUninit pEnd 1 ∗ ptsToUninit (pEnd + BitVec.ofNat 64 1) (remSlack - 1)) ⊢ _
        rw [← ptsToUninit_add (by omega), show 1 + (remSlack - 1) = remSlack by omega]
        exact Entails.rfl

private theorem reord_vacate (A B C D E : SepProp) :
    A ∗ (B ∗ C) ∗ D ∗ E = B ∗ (C ∗ (A ∗ (D ∗ E))) := by ac_rfl

theorem vacateSlot_sep (g : Pure.GroupDesc) (idx req off : Nat)
    (hfit : 16 * off + req + 4 ≤ g.stride) (h64 : g.stride ≤ 2 ^ 64) :
    let slot := g.slotAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
    let remSlack := (g.stride - 4) - (16 * off + req)
    (ptsTo (p - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗ activeSlotOuterPrefixSep slot off ∗
     ptsToUninit p req ∗ activeSlotSuffixSep pEnd (g.slotEndAddr idx) remSlack) ⊢
    |==> slotSep g (.free (some (vacatedHdr3 off)), idx) := by
  intro slot p pEnd remSlack
  have hpEnd_slack : pEnd + BitVec.ofNat 64 remSlack = g.slotEndAddr idx := by
    unfold pEnd remSlack slot Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]; congr 2
    have hm : (idx + 1) * g.stride = idx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsuf := activeSlotSuffixSep_to_uninit pEnd (g.slotEndAddr idx) (by omega) hpEnd_slack
  unfold slotSep vacatedHdr3 activeSlotOuterPrefixSep
  by_cases h0 : off == 0
  · have hr := beq_iff_eq.mp h0; subst hr
    simp only [beq_self_eq_true, ↓reduceIte, show p = slot by simp [p, BitVec.add_zero], emp_sepConj]
    refine Entails.trans (bupd_right_sep (bupd_right_sep hsuf)) (bupd_mono ?_)
    rw [show pEnd = slot + BitVec.ofNat 64 req by simp [pEnd], ← ptsToUninit_add (by omega),
        show req + remSlack = g.stride - 4 by omega]
    exact Entails.rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hoff_pos : 0 < off := by have : off ≠ 0 := fun h => h0 (beq_iff_eq.mpr h); omega
    rw [reord_vacate]
    refine Entails.trans (bupd_right_sep (bupd_right_sep (bupd_both_sep
      (ptsTo_uninit_of_full (p - 4#64) ([0#8, 0xff#8] ++ leBytes16 0#16))
      (bupd_right_sep hsuf)))) (bupd_mono ?_)
    change _ ∗ (_ ∗ (ptsToUninit (p - 4#64) 4 ∗ _)) ⊢ _
    have hm3 : (ptsToUninit p req ∗ ptsToUninit pEnd remSlack) = ptsToUninit p (req + remSlack) := by
      rw [show pEnd = p + BitVec.ofNat 64 req from (bv64_add_ofNat_add slot (16 * off) req).symm,
          ← ptsToUninit_add (by omega)]
    have hm2 := (ptsToUninit_add (addr := p - 4#64) (m := 4) (n := req + remSlack) (by omega)).symm
    rw [bv64_sub4_add4 p] at hm2
    have hm1 := (ptsToUninit_add (addr := slot) (m := 16 * off - 4) (n := 4 + (req + remSlack)) (by omega)).symm
    rw [(bv64_add_ofNat_sub4 slot (by omega)).symm] at hm1
    rw [hm3, hm2, hm1, show 16 * off - 4 + (4 + (req + remSlack)) = g.stride - 4 by omega]
    exact Entails.rfl

theorem freeSlot_to_uninit (g : Pure.GroupDesc) (h3 : Option (BitVec 8 × BitVec 16)) (j : Nat)
    (h4 : 4 ≤ g.stride) (h64 : g.stride ≤ 2 ^ 64) :
    slotSep g (.free h3, j) ⊢
      |==> ptsToUninit (g.groupAddr + BitVec.ofNat 64 (12 + j * g.stride)) g.stride := by
  have hsub4 : g.slotAddr j - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + j * g.stride) := by
    unfold Pure.GroupDesc.slotAddr; rw [bv64_add_ofNat_sub4 g.groupAddr (by omega)]; congr 2; omega
  have h4all := (ptsToUninit_add (addr := g.slotAddr j - 4#64) (m := 4) (n := g.stride - 4) (by omega)).symm
  rw [bv64_sub4_add4 (g.slotAddr j)] at h4all
  cases h3 with
  | some pair =>
    rcases pair with ⟨b3, off16⟩; unfold slotSep; dsimp only
    refine Entails.trans (bupd_left_sep (ptsTo_uninit_of_full _ _)) (bupd_mono ?_)
    change (ptsToUninit (g.slotAddr j - 4#64) 4 ∗ _) ⊢ _
    rw [h4all, hsub4, show 4 + (g.stride - 4) = g.stride by omega]; exact Entails.rfl
  | none =>
    unfold slotSep; dsimp only
    refine Entails.trans (bupd_left_sep (ptsTo_uninit_of_full _ [0#8])) (bupd_mono ?_)
    change (ptsToUninit (g.slotAddr j - 4#64) 1 ∗ _) ⊢ _
    have h13 := (ptsToUninit_add (addr := g.slotAddr j - 4#64) (m := 1) (n := 3) (by omega)).symm
    rw [bv64_sub4_add1 (g.slotAddr j)] at h13
    rw [← sepConj_assoc, h13, h4all, hsub4, show 4 + (g.stride - 4) = g.stride by omega]; exact Entails.rfl

private theorem sepList_freeSlots_to_uninit (g : Pure.GroupDesc)
    (h4 : 4 ≤ g.stride) (h64 : g.stride ≤ 2 ^ 64) (xs : List Pure.SlotStatus) (k : Nat)
    (h64_tot : xs.length * g.stride ≤ 2 ^ 64)
    (hfree : ∀ (i : Nat) (hi : i < xs.length), ∃ h3, xs[i]'hi = .free h3) :
    sepList (slotSep g) (xs.zipIdx k) ⊢
      |==> ptsToUninit (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) (xs.length * g.stride) := by
  induction xs generalizing k with
  | nil => simp [bupd_intro]
  | cons x xs ih =>
    obtain ⟨h3, rfl⟩ := hfree 0 (by simp)
    simp only [List.length_cons, Nat.succ_mul] at h64_tot
    simp only [List.zipIdx_cons, sepList_cons, List.length_cons]
    refine Entails.trans (bupd_both_sep (freeSlot_to_uninit g h3 k h4 h64)
      (ih (k + 1) (by omega) (fun i hi => hfree (i + 1) (Nat.succ_lt_succ hi)))) (bupd_mono ?_)
    have htmp := (ptsToUninit_add (addr := g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride))
      (m := g.stride) (n := xs.length * g.stride) (by omega)).symm
    rw [show (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) + BitVec.ofNat 64 g.stride =
      g.groupAddr + BitVec.ofNat 64 (12 + (k + 1) * g.stride) by
      rw [bv64_add_ofNat_add]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega] at htmp
    rw [htmp, show g.stride + xs.length * g.stride = (xs.length + 1) * g.stride by rw [Nat.succ_mul]; omega]
    exact Entails.rfl

theorem groupHdr_to_uninit12 (gAddr : BitVec 64) (v : BitVec 64) (activeIdx : Nat) :
    (ptsToU64 gAddr .full v ∗
     (∃ₛ activeByte : BitVec 8,
       ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
       ptsTo (gAddr + 8#64) .full [activeByte]) ∗
     ptsToUninit (gAddr + 9#64) 3) ⊢ |==> ptsToUninit gAddr 12 := by
  have hex : (∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
      ptsTo (gAddr + 8#64) .full [activeByte]) ⊢ |==> ptsToUninit (gAddr + 8#64) 1 :=
    sepExists_elim fun ab => pure_sepConj_elim_left fun _ => ptsTo_uninit_of_full (gAddr + 8#64) [ab]
  refine Entails.trans (bupd_both_sep (ptsTo_uninit_of_full gAddr (leBytes64 v))
    (bupd_left_sep hex)) (bupd_mono ?_)
  have htmp := (ptsToUninit_add (addr := gAddr + 8#64) (m := 1) (n := 3) (by omega)).symm
  rw [bv64_add_ofNat_add gAddr 8 1] at htmp
  change (ptsToUninit gAddr 8 ∗ (ptsToUninit (gAddr + 8#64) 1 ∗ ptsToUninit (gAddr + 9#64) 3)) ⊢ _
  rw [htmp]; change (ptsToUninit gAddr 8 ∗ ptsToUninit (gAddr + BitVec.ofNat 64 8) 4) ⊢ _
  rw [← ptsToUninit_add (by omega)]; exact Entails.rfl

theorem collapseAllFreeMmapGroup_sep {vg : VaGranularity} (g : Pure.GroupDesc)
    (hmap : 0 < g.mapPages) (hfit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096)
    (h4 : 4 ≤ g.stride) (h64 : g.mapPages * 4096 ≤ 2 ^ 64) (hsl_len : g.slots.length = g.lastIdx + 1)
    (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) :
    groupSepAt vg g ⊢
      |==> (groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗
            anonRange g.groupAddr (g.mapPages * 4096) ∗
            vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) := by
  have hstr64 : g.stride ≤ 2 ^ 64 := by
    have hm : (g.lastIdx + 1) * g.stride = g.lastIdx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [groupSepAt_eq_parts]; unfold groupHdrOnlySep groupTailSepAt; simp only [hmap, ↓reduceIte]
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride)
  have hslots := sepList_freeSlots_to_uninit g h4 hstr64 g.slots 0 (by rw [hsl_len]; omega) hfree
  simp only [Nat.zero_mul, Nat.add_zero, hsl_len] at hslots
  have htail : (ptsTo endAll .full [0#8] ∗
      ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + (g.lastIdx + 1) * g.stride))) ⊢
      |==> ptsToUninit endAll (g.mapPages * 4096 - (12 + (g.lastIdx + 1) * g.stride)) := by
    refine Entails.trans (bupd_left_sep (ptsTo_uninit_of_full endAll [0#8])) (bupd_mono ?_)
    change (ptsToUninit endAll 1 ∗ ptsToUninit (endAll + BitVec.ofNat 64 1) _) ⊢ _
    rw [← ptsToUninit_add (by omega), show 1 + (g.mapPages * 4096 - (13 + (g.lastIdx + 1) * g.stride)) =
      g.mapPages * 4096 - (12 + (g.lastIdx + 1) * g.stride) by omega]
    exact Entails.rfl
  rw [← sepConj_assoc (ptsTo endAll .full [0#8])]
  refine Entails.trans (bupd_right_sep (bupd_both_sep (groupHdr_to_uninit12 g.groupAddr g.metaAddr g.activeIdx)
    (bupd_both_sep hslots (bupd_left_sep htail)))) (bupd_mono (sepConj_mono Entails.rfl ?_))
  have hm2 := (ptsToUninit_add (addr := g.groupAddr + BitVec.ofNat 64 12) (m := (g.lastIdx + 1) * g.stride)
    (n := g.mapPages * 4096 - (12 + (g.lastIdx + 1) * g.stride)) (by omega)).symm
  rw [bv64_add_ofNat_add g.groupAddr 12 ((g.lastIdx + 1) * g.stride)] at hm2
  rw [← sepConj_assoc (ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) _), hm2,
      ← sepConj_assoc (ptsToUninit g.groupAddr 12), ← ptsToUninit_add (by omega),
      show 12 + ((g.lastIdx + 1) * g.stride + (g.mapPages * 4096 - (12 + (g.lastIdx + 1) * g.stride))) =
        g.mapPages * 4096 by omega]
  exact Entails.rfl

private theorem group5_3 (A B C D E F : SepProp) :
    A ∗ B ∗ C ∗ D ∗ E ∗ F = ((A ∗ B ∗ C) ∗ (D ∗ E)) ∗ F := by ac_rfl
private theorem reord_nested0 (A B C : SepProp) : A ∗ (B ∗ C) = B ∗ (A ∗ C) := by ac_rfl
private theorem reord_nested_pos (A B C D E : SepProp) :
    A ∗ (B ∗ ((C ∗ D) ∗ E)) = C ∗ (D ∗ (B ∗ (A ∗ E))) := by ac_rfl

theorem collapseAllFreeNestedGroup_sep {vg : VaGranularity} (g pg : Pure.GroupDesc) (v : BitVec 64)
    (pidx poff : Nat) (hmap0 : g.mapPages = 0)
    (hnb_fit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes) (h4 : 4 ≤ g.stride)
    (hsl_len : g.slots.length = g.lastIdx + 1)
    (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hpfit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride) (hp64 : pg.stride ≤ 2 ^ 64)
    (hcaddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff)) :
    let pslot := pg.slotAddr pidx
    let baseOff := pidx * (pg.stride / 16)
    let pEnd := pslot + BitVec.ofNat 64 (16 * poff + g.nestedBytes)
    let premSlack := (pg.stride - 4) - (16 * poff + g.nestedBytes)
    let nestedHdr := [0#8, (BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ++
      leBytes16 (BitVec.ofNat 16 (baseOff + poff))
    (ptsToU64 g.groupAddr .full v ∗
     (∃ₛ activeByte : BitVec 8,
       ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
       ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
     ptsToUninit (g.groupAddr + 9#64) 3 ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g ∗
     ptsTo (g.groupAddr - 4#64) .full nestedHdr ∗ activeSlotOuterPrefixSep pslot poff ∗
     activeSlotSuffixSep pEnd (pg.slotEndAddr pidx) premSlack) ⊢
    |==> slotSep pg (.free (some (nestedVacatedHdr3 pidx baseOff poff)), pidx) := by
  intro pslot baseOff pEnd premSlack nestedHdr
  have hstr64 : g.stride ≤ 2 ^ 64 := by
    have hm : (g.lastIdx + 1) * g.stride = g.lastIdx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
    omega
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride)
  have hslots := sepList_freeSlots_to_uninit g h4 hstr64 g.slots 0 (by rw [hsl_len]; omega) hfree
  simp only [Nat.zero_mul, Nat.add_zero, hsl_len] at hslots
  have htail : groupTailSepAt vg g ⊢ |==> ptsToUninit endAll (g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride)) := by
    unfold groupTailSepAt; simp only [show ¬ 0 < g.mapPages by omega, ↓reduceIte]
    by_cases ht : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
    · simp only [ht, ↓reduceIte]
      refine Entails.trans (bupd_left_sep (ptsTo_uninit_of_full endAll [0#8])) (bupd_mono ?_)
      change (ptsToUninit endAll 1 ∗ ptsToUninit (endAll + BitVec.ofNat 64 1) _) ⊢ _
      rw [← ptsToUninit_add (by omega), show 1 + (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride)) =
        g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride) by omega]
      exact Entails.rfl
    · simp only [ht, ↓reduceIte, show g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride) = 0 by omega,
        ptsToUninit_zero]
      exact bupd_intro emp
  have hchild : ((ptsToU64 g.groupAddr .full v ∗
      (∃ₛ activeByte : BitVec 8,
        ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
      ptsToUninit (g.groupAddr + 9#64) 3) ∗ (sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) ⊢
      |==> ptsToUninit g.groupAddr g.nestedBytes := by
    refine Entails.trans (bupd_both_sep (groupHdr_to_uninit12 g.groupAddr v g.activeIdx)
      (bupd_both_sep hslots htail)) (bupd_mono ?_)
    have hm2 := (ptsToUninit_add (addr := g.groupAddr + BitVec.ofNat 64 12) (m := (g.lastIdx + 1) * g.stride)
      (n := g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride)) (by omega)).symm
    rw [bv64_add_ofNat_add g.groupAddr 12 ((g.lastIdx + 1) * g.stride)] at hm2
    rw [hm2, ← ptsToUninit_add (by omega),
        show 12 + ((g.lastIdx + 1) * g.stride + (g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride))) =
          g.nestedBytes by omega]
    exact Entails.rfl
  have hpEnd_slack : pEnd + BitVec.ofNat 64 premSlack = pg.slotEndAddr pidx := by
    unfold pEnd premSlack pslot Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]; congr 2
    have hm : (pidx + 1) * pg.stride = pidx * pg.stride + pg.stride := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsuf := activeSlotSuffixSep_to_uninit pEnd (pg.slotEndAddr pidx) (by omega) hpEnd_slack
  rw [group5_3]
  refine Entails.trans (bupd_both_sep hchild (bupd_right_sep (bupd_right_sep hsuf))) (bupd_bind ?_)
  unfold slotSep nestedVacatedHdr3 activeSlotOuterPrefixSep
  by_cases h0 : poff == 0
  · have hr := beq_iff_eq.mp h0; subst hr
    simp only [beq_self_eq_true, ↓reduceIte, show g.groupAddr = pslot by simp [hcaddr, pslot, BitVec.add_zero],
      emp_sepConj]
    rw [reord_nested0]
    refine Entails.trans ?_ (bupd_intro _)
    rw [show pEnd = pslot + BitVec.ofNat 64 g.nestedBytes by simp [pEnd],
        ← ptsToUninit_add (by omega), show g.nestedBytes + premSlack = pg.stride - 4 by omega]
    exact Entails.rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, reord_nested_pos]
    have hpoff_pos : 0 < poff := by have : poff ≠ 0 := fun h => h0 (beq_iff_eq.mpr h); omega
    refine Entails.trans (bupd_right_sep (bupd_right_sep
      (bupd_left_sep (ptsTo_uninit_of_full (g.groupAddr - 4#64) nestedHdr)))) (bupd_mono ?_)
    change _ ∗ (_ ∗ (ptsToUninit (g.groupAddr - 4#64) 4 ∗ _)) ⊢ _
    have hm3 : (ptsToUninit g.groupAddr g.nestedBytes ∗ ptsToUninit pEnd premSlack) =
        ptsToUninit g.groupAddr (g.nestedBytes + premSlack) := by
      rw [← (show g.groupAddr + BitVec.ofNat 64 g.nestedBytes = pEnd by
        rw [hcaddr]; exact bv64_add_ofNat_add pslot (16 * poff) g.nestedBytes), ← ptsToUninit_add (by omega)]
    have hm2 := (ptsToUninit_add (addr := g.groupAddr - 4#64) (m := 4) (n := g.nestedBytes + premSlack) (by omega)).symm
    rw [bv64_sub4_add4 g.groupAddr] at hm2
    have hm1 := (ptsToUninit_add (addr := pslot) (m := 16 * poff - 4) (n := 4 + (g.nestedBytes + premSlack)) (by omega)).symm
    rw [show pslot + BitVec.ofNat 64 (16 * poff - 4) = g.groupAddr - 4#64 by
      rw [hcaddr]; exact (bv64_add_ofNat_sub4 pslot (by omega)).symm] at hm1
    rw [hm3, hm2, hm1, show 16 * poff - 4 + (4 + (g.nestedBytes + premSlack)) = pg.stride - 4 by omega]
    exact Entails.rfl

end VerifiedLibraries.Mallocng
end
