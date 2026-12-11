/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask

/-!
# Pure Dequeue & Slot-Activation Transitions for `alloc_slot` (`VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure`)

Pure empty-head ring dequeue (`dequeueEmptyHead_inv`) and head-group slot activation
(`activateHeadGroup_inv`) preserving `MallocngStateInv` and `allocTable`.
Only imports `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-- Index injectivity when `(l.map f).Nodup`: equal `f`-projections come from equal indices. -/
theorem nodup_map_getElem_eq {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : f (l[i]'hi) = f (l[j]'hj)) : i = j := by
  induction l generalizing i j with
  | nil => nomatch hi
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd_as⟩ := hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hj' : j' < as.length := by simp at hj; omega
        have hmem : f (as[j']'hj') ∈ as.map f := List.mem_map.mpr ⟨as[j']'hj', List.getElem_mem hj', rfl⟩
        exact hnot (heq ▸ hmem)
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hi' : i' < as.length := by simp at hi; omega
        have hmem : f (as[i']'hi') ∈ as.map f := List.mem_map.mpr ⟨as[i']'hi', List.getElem_mem hi', rfl⟩
        exact hnot (heq.symm ▸ hmem)
      | succ j' =>
        exact congrArg (· + 1) (ih hnd_as (by simp at hi; omega) (by simp at hj; omega) heq)

/-! ## 1. Empty-Head Ring Dequeue & Head-Group Slot Activation -/

/-- Map `GroupDesc`s when dequeuing empty head `gid0` (`availMask = 0, freedMask = 0`) from
    `activeRings[sc] = gid0 :: rest` (`alloc_slot+0x50 .. +0x9c`). -/
def dequeueGroupMap (gid0 : Nat) (restAddrs : List (BitVec 64)) (rest : List Nat)
    (g : GroupDesc) : GroupDesc :=
  if g.groupId == gid0 then
    { g with prevMeta := 0#64, nextMeta := 0#64 }
  else
    match rest.idxOf? g.groupId with
    | some j => { g with prevMeta := ringPrev restAddrs j, nextMeta := ringNext restAddrs j }
    | none => g

def dequeueEmptyHeadState (st : MallocngState) (sc gid0 : Nat) (rest : List Nat) : MallocngState :=
  let restAddrs := rest.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with
    | some x => x.metaAddr
    | none => 0#64
  { st with
    groups := st.groups.map (dequeueGroupMap gid0 restAddrs rest)
    activeRings := st.activeRings.set sc rest }

private theorem find_map_dequeue (groups : List GroupDesc) (gid0 : Nat)
    (restAddrs : List (BitVec 64)) (rest : List Nat) (id : Nat) :
    (match (groups.map (dequeueGroupMap gid0 restAddrs rest)).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr
     | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr
     | none => 0#64) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have hgid : (dequeueGroupMap gid0 restAddrs rest g).groupId = g.groupId := by
      unfold dequeueGroupMap
      split
      · rfl
      · cases rest.idxOf? g.groupId <;> rfl
    have hma : (dequeueGroupMap gid0 restAddrs rest g).metaAddr = g.metaAddr := by
      unfold dequeueGroupMap
      split
      · rfl
      · cases rest.idxOf? g.groupId <;> rfl
    simp only [List.map_cons, List.find?_cons, hgid]
    cases g.groupId == id
    · exact ih
    · exact hma

theorem dequeueEmptyHead_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {sc : Nat} (hsc : sc < 48)
    {gid0 : Nat} {rest : List Nat}
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    (hg0_empty : ∀ g ∈ st.groups, g.groupId = gid0 → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    let st' := dequeueEmptyHeadState st sc gid0 rest
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable := by
  dsimp only [dequeueEmptyHeadState]
  generalize hrest_symm : rest.map (fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with
    | some x => x.metaAddr
    | none => 0#64) = restAddrs
  have hrestAddrs_def := hrest_symm.symm
  generalize hupd_symm : dequeueGroupMap gid0 restAddrs rest = upd
  have hupd_def := hupd_symm.symm
  have hgid_upd : ∀ g, (upd g).groupId = g.groupId := by
    intro g; rw [hupd_def]; unfold dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have hma_upd : ∀ g, (upd g).metaAddr = g.metaAddr := by
    intro g; rw [hupd_def]; unfold dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have hslots_upd : ∀ g, (upd g).slots = g.slots := by
    intro g; rw [hupd_def]; unfold dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have hslotAddr_upd : ∀ g idx, (upd g).slotAddr idx = g.slotAddr idx := by
    intro g idx; rw [hupd_def]; unfold dequeueGroupMap GroupDesc.slotAddr GroupDesc.stride
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have hsc_upd : ∀ g, (upd g).sc = g.sc := by
    intro g; rw [hupd_def]; unfold dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have hmp_upd : ∀ g, (upd g).mapPages = g.mapPages := by
    intro g; rw [hupd_def]; unfold dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  have halloc_eq :
      ({ st with groups := st.groups.map upd, activeRings := st.activeRings.set sc rest } : MallocngState).allocTable =
        st.allocTable := by
    funext aid
    unfold MallocngState.allocTable
    dsimp only
    have hhit : (st.groups.map upd).findSome? (groupAllocHit · aid) =
        st.groups.findSome? (groupAllocHit · aid) := by
      rw [List.findSome?_map]
      congr 1; funext g
      unfold groupAllocHit Function.comp
      dsimp only
      rw [hslots_upd g]
      congr 1; funext ⟨sl, idx⟩
      cases sl
      · rfl
      · simp only [hslotAddr_upd, hgid_upd, hsc_upd, hmp_upd]
      · rfl
    rw [hhit]
  refine ⟨?_, halloc_eq⟩
  unfold MallocngStateInv at hinv ⊢
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, hgid_nd, hgma_nd, h26, hg_wf, hpar, hrings, hunq, hphys, h32⟩ := hinv
  have hsc_len : sc < st.activeRings.length := by rw [h8]; exact hsc
  have hring_elem : st.activeRings[sc]'hsc_len = gid0 :: rest := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsc_len, hring]
  have hmap_gid : (st.groups.map upd).map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
    rw [List.map_map]; congr 1; funext g; exact hgid_upd g
  have hmap_ma : (st.groups.map upd).map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    rw [List.map_map]; congr 1; funext g; exact hma_upd g
  have hmap_phys : (st.groups.map upd).map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
    rw [List.map_map]
    apply List.map_congr_left
    intro g _
    dsimp only [Function.comp, GroupDesc.physBytes]
    rw [hmp_upd g]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, (by simp [h8]),
    (fun h0 => by
      obtain ⟨_, _, _, _, _, _, hr0⟩ := h9 h0
      have hget : st.activeRings[sc]? = some (gid0 :: rest) := hring
      rw [hr0, List.getElem?_replicate] at hget
      simp only [hsc, ↓reduceIte] at hget
      nomatch hget),
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    (by rw [hmap_gid]; exact hgid_nd),
    (by rw [hmap_ma]; exact hgma_nd),
    (by rw [hmap_ma]; exact h26),
    ?_, ?_, ?_, ?_,
    (by rw [hmap_phys]; exact hphys),
    ⟨h32.1,
      fun g' hg' hsc0 => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hupd_def] at hsc0 ⊢
        unfold dequeueGroupMap at hsc0 ⊢
        split at hsc0 <;> rename_i hcond
        · simp only [hcond, ↓reduceIte]; exact h32.2.1 g hg hsc0
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          cases hidx : rest.idxOf? g.groupId <;> simp only [hidx] at hsc0 ⊢ <;> exact h32.2.1 g hg hsc0,
      fun g' hg' h48 hl0 hmp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hupd_def] at h48 hl0 hmp ⊢
        unfold dequeueGroupMap at h48 hl0 hmp ⊢
        split at h48 <;> rename_i hcond
        · simp only [hcond, ↓reduceIte] at hl0 hmp ⊢; exact h32.2.2.1 g hg h48 hl0 hmp
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hl0 hmp ⊢
          cases hidx : rest.idxOf? g.groupId <;> simp only [hidx] at h48 hl0 hmp ⊢ <;>
            exact h32.2.2.1 g hg h48 hl0 hmp,
      fun g' hg' h48 => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hupd_def] at h48 ⊢
        unfold dequeueGroupMap at h48 ⊢
        unfold GroupDesc.stride
        split at h48 <;> rename_i hcond
        · simp only [hcond, ↓reduceIte]; exact h32.2.2.2 g hg h48
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          cases hidx : rest.idxOf? g.groupId <;> simp only [hidx] at h48 ⊢ <;> exact h32.2.2.2 g hg h48⟩⟩
  · -- `GroupWf`:
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    have hwf := hg_wf g hg
    unfold GroupWf at hwf ⊢
    dsimp only
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
      w18, w19, w20, w21, w22, w23, wslots⟩ := hwf
    have heq_all :
        (upd g).groupId = g.groupId ∧ (upd g).metaAddr = g.metaAddr ∧
        (upd g).groupAddr = g.groupAddr ∧ (upd g).availMask = g.availMask ∧
        (upd g).freedMask = g.freedMask ∧ (upd g).lastIdx = g.lastIdx ∧
        (upd g).freeable = g.freeable ∧ (upd g).sc = g.sc ∧
        (upd g).mapPages = g.mapPages ∧ (upd g).activeIdx = g.activeIdx ∧
        (upd g).parentSlot = g.parentSlot ∧ (upd g).nestedBytes = g.nestedBytes ∧
        (upd g).nestingDepth = g.nestingDepth ∧ (upd g).slots = g.slots ∧
        (upd g).stride = g.stride := by
      rw [hupd_def]; unfold dequeueGroupMap GroupDesc.stride
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases rest.idxOf? g.groupId <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases heq_all with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
    refine ⟨e1 ▸ w1, e2 ▸ w2, e2 ▸ w3, e3 ▸ w4, e3 ▸ w5, e6 ▸ w6,
      (by rw [e10, e6]; exact w7),
      e7 ▸ w8, e8 ▸ w9,
      (by rw [e8, e6, e9, e11]; exact w10),
      (by rw [e11, e9]; exact w11),
      (by rw [e9, e12, e3, e6, e15]; exact w12),
      (by rw [e9, e6, e15, e12, e3]; exact w13),
      (by rw [e8, e4, e5, e15]; exact w14),
      (by rw [e6, e15]; exact w15),
      (by rw [e8, e13]; exact w16),
      (by rw [e14, e6]; exact w17),
      (by rw [e4, e5]; exact w18),
      (by rw [e4, e10]; exact w19),
      (by rw [e4, e6]; exact w20),
      (by rw [e5, e6]; exact w21),
      (by intro idx hgt hle; rw [e5]; exact w22 idx (e10 ▸ hgt) (e6 ▸ hle)),
      ?_, ?_⟩
    · intro hsc48 hact_lt g2' hg2' hsc_eq hact2
      obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp hg2'
      have e_g2 : (upd g2).sc = g2.sc ∧ (upd g2).activeIdx = g2.activeIdx ∧
          (upd g2).lastIdx = g2.lastIdx ∧ (upd g2).groupId = g2.groupId := by
        rw [hupd_def]; unfold dequeueGroupMap
        split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · cases rest.idxOf? g2.groupId <;> exact ⟨rfl, rfl, rfl, rfl⟩
      rw [e_g2.2.2.2, e1]
      exact w23 (e8 ▸ hsc48) (e10 ▸ e6 ▸ hact_lt) g2 hg2
        (e_g2.1.symm.trans (hsc_eq.trans e8))
        (e_g2.2.1 ▸ e_g2.2.2.1 ▸ hact2)
    · intro idx hidx
      have hidx_g : idx < g.slots.length := e14 ▸ hidx
      have hsl_eq : (upd g).slots[idx]'hidx = g.slots[idx]'hidx_g := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, e14]
      rw [hsl_eq, e4, e5, e10, e15, e8, e9]
      have ws := wslots idx hidx_g
      cases hsl : g.slots[idx]'hidx_g with
      | free hdr => rw [hsl] at ws; exact ws
      | userAlloc aid req off => rw [hsl] at ws; exact ws
      | nestedGroup cgid preq off =>
        rw [hsl] at ws
        obtain ⟨b1, b2, b3, b4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := ws
        refine ⟨b1, b2, b3, b4, upd cg, List.mem_map.mpr ⟨cg, hcg, rfl⟩, ?_⟩
        have ecg : (upd cg).groupId = cg.groupId ∧ (upd cg).sc = cg.sc ∧
            (upd cg).mapPages = cg.mapPages ∧ (upd cg).parentSlot = cg.parentSlot ∧
            (upd cg).nestingDepth = cg.nestingDepth ∧ (upd cg).groupAddr = cg.groupAddr ∧
            (upd cg).nestedBytes = cg.nestedBytes := by
          rw [hupd_def]; unfold dequeueGroupMap
          split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases rest.idxOf? cg.groupId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [ecg.1, ecg.2.1, ecg.2.2.1, ecg.2.2.2.1, ecg.2.2.2.2.1, ecg.2.2.2.2.2.1,
          ecg.2.2.2.2.2.2, hslotAddr_upd g idx, e1, e13]
        exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  · -- `parentSlot`:
    intro g' hg' pid pidx hps
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    have hps_g : g.parentSlot = some (pid, pidx) := by
      rw [hupd_def] at hps; unfold dequeueGroupMap at hps
      split at hps
      · exact hps
      · cases hidx : rest.idxOf? g.groupId <;> simp only [hidx] at hps <;> exact hps
    obtain ⟨pg, hpg, hpg_id, hpidx, preq, off, hsl⟩ := hpar g hg pid pidx hps_g
    refine ⟨upd pg, List.mem_map.mpr ⟨pg, hpg, rfl⟩, ?_, ?_⟩
    · rw [hgid_upd]; exact hpg_id
    · refine ⟨(hslots_upd pg).symm ▸ hpidx, preq, off, ?_⟩
      rw [hgid_upd g]
      have hsl_eq : (upd pg).slots[pidx]'((hslots_upd pg).symm ▸ hpidx) = pg.slots[pidx]'hpidx := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hslots_upd pg]
      rw [hsl_eq]; exact hsl
  · -- `activeRings`:
    intro sc' hsc'
    have hsc'_old : sc' < st.activeRings.length := by simpa using hsc'
    by_cases heq : sc' = sc
    · subst heq
      simp only [List.getElem_set_self]
      obtain ⟨hnd, hmem, hdrop, _⟩ := hrings sc' hsc'_old
      rw [hring_elem] at hnd hmem hdrop
      obtain ⟨hgid0_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      refine ⟨hrest_nd, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨g, hg, hgid_eq, hsc_eq⟩ := hmem gid (List.mem_cons_of_mem _ hgid)
        exact ⟨upd g, List.mem_map.mpr ⟨g, hg, rfl⟩,
          (hgid_upd g).trans hgid_eq, (hsc_upd g).trans hsc_eq⟩
      · intro gid hgid g' hg' hgid'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hgid_upd] at hgid'
        have hex : (upd g).availMask = g.availMask ∧ (upd g).freedMask = g.freedMask := by
          rw [hupd_def]; unfold dequeueGroupMap
          split
          · exact ⟨rfl, rfl⟩
          · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl⟩
        rw [hex.1, hex.2]
        have hmem_drop : gid ∈ (gid0 :: rest).drop 1 := by
          cases rest with
          | nil => simp at hgid
          | cons r0 rt =>
            simp only [List.drop_succ_cons, List.drop_zero] at hgid ⊢
            exact List.mem_cons_of_mem r0 hgid
        exact hdrop gid hmem_drop g hg hgid'
      · intro i hi g' hg' hgi'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hgid_upd] at hgi'
        have hmap_eq : List.map (fun gid =>
            match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
            | some x => x.metaAddr
            | none => 0#64) rest = restAddrs := by
          rw [hrestAddrs_def]
          apply List.map_congr_left
          intro gid _
          rw [hupd_def]
          exact find_map_dequeue st.groups gid0 restAddrs rest gid
        change (upd g).prevMeta =
            ringPrev (List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
              | some x => x.metaAddr | none => 0#64) rest) i ∧
          (upd g).nextMeta =
            ringNext (List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
              | some x => x.metaAddr | none => 0#64) rest) i
        rw [hmap_eq]
        have hne0 : (g.groupId == gid0) = false := by
          apply beq_false_of_ne
          intro heq0
          rw [heq0] at hgi'
          exact hgid0_not_rest (hgi' ▸ List.getElem_mem hi)
        have hidxOf : rest.idxOf? g.groupId = some i := by
          rw [hgi', List.idxOf?_eq_some_iff]
          refine ⟨hi, rfl, fun j hj heqj => ?_⟩
          have hnd_id : (rest.map id).Nodup := by simpa using hrest_nd
          have hji : j = i := nodup_map_getElem_eq hnd_id (Nat.lt_trans hj hi) hi (by simpa using heqj)
          omega
        rw [hupd_def]; unfold dequeueGroupMap
        rw [hne0]
        simp [hidxOf]
    · simp only [List.getElem_set_ne (Ne.symm heq)]
      obtain ⟨hnd, hmem, hdrop, hlinks⟩ := hrings sc' hsc'_old
      have hdisj_sc : ∀ x ∈ st.activeRings[sc']'hsc'_old, x ≠ gid0 ∧ x ∉ rest := by
        intro x hx
        obtain ⟨gx, hgx, hgx_id, hgx_sc⟩ := hmem x hx
        obtain ⟨_, hmem_sc, _, _⟩ := hrings sc hsc_len
        rw [hring_elem] at hmem_sc
        have hall_sc : ∀ y ∈ gid0 :: rest, x ≠ y := by
          intro y hy hxy
          rw [← hxy] at hy
          obtain ⟨gy, hgy, hgy_id, hgy_sc⟩ := hmem_sc x hy
          obtain ⟨ix, hix, hgx_eq⟩ := List.mem_iff_getElem.mp hgx
          obtain ⟨iy, hiy, hgy_eq⟩ := List.mem_iff_getElem.mp hgy
          have hij : ix = iy := nodup_map_getElem_eq hgid_nd hix hiy
            (by rw [hgx_eq, hgy_eq, hgx_id, hgy_id])
          subst hij
          have hgxy : gx = gy := hgx_eq.symm.trans hgy_eq
          subst hgxy
          exact heq (hgx_sc.symm.trans hgy_sc)
        exact ⟨hall_sc gid0 List.mem_cons_self, fun hmr => hall_sc x (List.mem_cons_of_mem _ hmr) rfl⟩
      refine ⟨hnd, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨g, hg, hgid_eq, hsc_eq⟩ := hmem gid hgid
        exact ⟨upd g, List.mem_map.mpr ⟨g, hg, rfl⟩,
          (hgid_upd g).trans hgid_eq, (hsc_upd g).trans hsc_eq⟩
      · intro gid hgid g' hg' hgid'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hgid_upd] at hgid'
        have hex : (upd g).availMask = g.availMask ∧ (upd g).freedMask = g.freedMask := by
          rw [hupd_def]; unfold dequeueGroupMap
          split
          · exact ⟨rfl, rfl⟩
          · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl⟩
        rw [hex.1, hex.2]
        exact hdrop gid hgid g hg hgid'
      · intro i hi g' hg' hgi'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [hgid_upd] at hgi'
        obtain ⟨hne0, hnot_rest⟩ := hdisj_sc g.groupId (hgi' ▸ List.getElem_mem hi)
        have hupd_id : upd g = g := by
          rw [hupd_def]; unfold dequeueGroupMap
          rw [beq_false_of_ne hne0]
          simp [List.idxOf?_eq_none_iff.mpr hnot_rest]
        rw [hupd_id]
        have hmap_eq : List.map (fun gid =>
            match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
            | some x => x.metaAddr
            | none => 0#64) (st.activeRings[sc']'hsc'_old) =
          List.map (fun gid =>
            match List.find? (fun x => x.groupId == gid) st.groups with
            | some x => x.metaAddr
            | none => 0#64) (st.activeRings[sc']'hsc'_old) := by
          apply List.map_congr_left
          intro gid _
          rw [hupd_def]
          exact find_map_dequeue st.groups gid0 restAddrs rest gid
        change g.prevMeta =
            ringPrev (List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc'_old)) i ∧
          g.nextMeta =
            ringNext (List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) (st.groups.map upd) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc'_old)) i
        rw [hmap_eq]
        exact hlinks i hi g hg hgi'
  · -- Unqueued groups & `userAllocIds` Nodup:
    have hfm : List.flatMap userAllocIds (st.groups.map upd) = List.flatMap userAllocIds st.groups := by
      rw [List.flatMap_map]
      congr 1; funext g
      unfold userAllocIds
      rw [hslots_upd g]
    refine ⟨hfm ▸ hunq.1, fun g' hg' hcond => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    by_cases hgid0 : g.groupId = gid0
    · obtain ⟨hav, hfr⟩ := hg0_empty g hg hgid0
      rw [hupd_def]; unfold dequeueGroupMap
      rw [beq_iff_eq.mpr hgid0]
      simp [hav, hfr]
    · have hnot_rest : g.groupId ∉ rest := by
        rcases hcond with hge | hall
        · rw [hsc_upd] at hge
          obtain ⟨_, hmem_sc, _, _⟩ := hrings sc hsc_len
          rw [hring_elem] at hmem_sc
          intro hmr
          obtain ⟨gy, hgy, hgy_id, hgy_sc⟩ := hmem_sc g.groupId (List.mem_cons_of_mem _ hmr)
          obtain ⟨ix, hix, hgx_eq⟩ := List.mem_iff_getElem.mp hg
          obtain ⟨iy, hiy, hgy_eq⟩ := List.mem_iff_getElem.mp hgy
          have hij : ix = iy := nodup_map_getElem_eq hgid_nd hix hiy
            (by rw [hgx_eq, hgy_eq, hgy_id])
          subst hij
          have hgxy : g = gy := hgx_eq.symm.trans hgy_eq
          subst hgxy
          omega
        · intro hmr
          obtain ⟨_, hmem_sc, _, _⟩ := hrings sc hsc_len
          rw [hring_elem] at hmem_sc
          obtain ⟨gy, hgy, hgy_id, hgy_sc⟩ := hmem_sc g.groupId (List.mem_cons_of_mem _ hmr)
          obtain ⟨ix, hix, hgx_eq⟩ := List.mem_iff_getElem.mp hg
          obtain ⟨iy, hiy, hgy_eq⟩ := List.mem_iff_getElem.mp hgy
          have hij : ix = iy := nodup_map_getElem_eq hgid_nd hix hiy
            (by rw [hgx_eq, hgy_eq, hgy_id])
          subst hij
          have hgxy : g = gy := hgx_eq.symm.trans hgy_eq
          subst hgxy
          have hsc_g' : (upd g).sc < (st.activeRings.set sc rest).length := by
            rw [hsc_upd, hgy_sc]; simpa using hsc_len
          have hn := hall hsc_g'
          rw [hgid_upd] at hn
          have hsc_eq_sc : (upd g).sc = sc := (hsc_upd g).trans hgy_sc
          have hmem_set : g.groupId ∈ (st.activeRings.set sc rest)[(upd g).sc]'hsc_g' := by
            have hget_eq : (st.activeRings.set sc rest)[(upd g).sc]'hsc_g' = rest := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem, hsc_eq_sc, List.getElem?_set_self hsc_len]
            rw [hget_eq]; exact hmr
          exact hn hmem_set
      have hupd_id : upd g = g := by
        rw [hupd_def]; unfold dequeueGroupMap
        rw [beq_false_of_ne hgid0]
        simp [List.idxOf?_eq_none_iff.mpr hnot_rest]
      rw [hupd_id]
      apply hunq.2 g hg
      rcases hcond with hge | hall
      · rw [hsc_upd] at hge; exact Or.inl hge
      · refine Or.inr fun hsc_g => ?_
        have hsc_g' : (upd g).sc < (st.activeRings.set sc rest).length := by
          rw [hsc_upd]; simpa using hsc_g
        have hn := hall hsc_g'
        rw [hgid_upd] at hn
        by_cases heq : g.sc = sc
        · have hget_eq : (st.activeRings.set sc rest)[(upd g).sc]'hsc_g' = rest := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, hsc_upd, heq, List.getElem?_set_self hsc_len]
          rw [hget_eq] at hn
          have hget_old : st.activeRings[g.sc]'hsc_g = gid0 :: rest := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, heq, hring]
          rw [hget_old, List.mem_cons]
          rintro (h0 | hmr)
          · exact hgid0 h0
          · exact hn hmr
        · have hget_eq : (st.activeRings.set sc rest)[(upd g).sc]'hsc_g' = st.activeRings[g.sc]'hsc_g := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hsc_upd,
              List.getElem?_set_ne (Ne.symm heq)]
          rw [hget_eq] at hn
          exact hn

/-- Activate freed/virgin slots `0 .. newActive` of head group `g = st.groups[gPos]`
    (`g.groupId = ring[0]`, `g.availMask = 0#32`) into `g.availMask` (`alloc_slot+0x150..+0x204`
    and `nontrivial_free+0x264..+0x2c8`). -/
def activateHeadGroupState (st : MallocngState) (gPos newActive : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      let g' : GroupDesc := { g with
        activeIdx := newActive
        availMask := fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
      { st with groups := st.groups.set gPos g' }

theorem activateHeadGroup_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {sc gPos newActive : Nat}
    (hsc : sc < 48)
    (hgPos : gPos < st.groups.length)
    {gid : Nat} {rest : List Nat}
    (hring : st.activeRings[sc]? = some (gid :: rest))
    (hgid : (st.groups[gPos]'hgPos).groupId = gid)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32)
    (hact_ge : (st.groups[gPos]'hgPos).activeIdx ≤ newActive)
    (hact_le : newActive ≤ (st.groups[gPos]'hgPos).lastIdx)
    (hne : (fullSlotMask32 newActive &&& (st.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    let st' := activateHeadGroupState st gPos newActive
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable := by
  dsimp only
  let g := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    activeIdx := newActive
    availMask := fullSlotMask32 newActive &&& g.freedMask
    freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
  have hg_act_ge : g.activeIdx ≤ newActive := hact_ge
  have hg_act_le : newActive ≤ g.lastIdx := hact_le
  have hg_av0 : g.availMask = 0#32 := hav0
  have hg_hne : (fullSlotMask32 newActive &&& g.freedMask) ≠ 0#32 := hne
  have hst'_eq : activateHeadGroupState st gPos newActive = { st with groups := st.groups.set gPos g' } := by
    unfold activateHeadGroupState
    rw [List.getElem?_eq_getElem hgPos]
  rw [hst'_eq]
  have halloc_eq : ({ st with groups := st.groups.set gPos g' } : MallocngState).allocTable =
      st.allocTable := by
    funext aid
    unfold MallocngState.allocTable
    dsimp only
    have hlen : (st.groups.set gPos g').length = st.groups.length := List.length_set
    have hmap_eq :
        List.map (groupAllocHit · aid) (st.groups.set gPos g') =
        List.map (groupAllocHit · aid) st.groups := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map]
      by_cases hij : i = gPos
      · subst hij; simp [groupAllocHit, g', g, GroupDesc.slotAddr, GroupDesc.stride]
      · simp [List.getElem_set_ne (Ne.symm hij)]
    have hfs : ∀ {α β : Type} (fn : α → Option β) (l1 l2 : List α),
        l1.map fn = l2.map fn → l1.findSome? fn = l2.findSome? fn := by
      intro α β fn l1
      induction l1 with
      | nil => intro l2 hm; cases l2 <;> simp_all
      | cons a as ih =>
        intro l2 hm
        cases l2 with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.findSome?_cons, hm.1]
          cases fn b
          · exact ih bs hm.2
          · rfl
    rw [hfs _ _ _ hmap_eq]
  refine ⟨?_, halloc_eq⟩
  unfold MallocngStateInv at hinv ⊢
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, hgid_nd, hgma_nd, h26, hg_wf, hpar, hrings, hunq, hphys, h32⟩ := hinv
  have hsc_len : sc < st.activeRings.length := by rw [h8]; exact hsc
  have hring_elem : st.activeRings[sc]'hsc_len = gid :: rest := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsc_len, hring]
  have hmap_gid : (st.groups.set gPos g').map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hij : i = gPos
    · subst hij; simp [g', g]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hmap_ma : (st.groups.set gPos g').map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hij : i = gPos
    · subst hij; simp [g', g]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hmap_phys : (st.groups.set gPos g').map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hij : i = gPos
    · subst hij; simp [g', g, GroupDesc.physBytes]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hfind_eq : ∀ id,
      (match (st.groups.set gPos g').find? (fun x => x.groupId == id) with
       | some x => x.metaAddr | none => 0#64) =
      (match st.groups.find? (fun x => x.groupId == id) with
       | some x => x.metaAddr | none => 0#64) := by
    intro id
    have h1f : ∀ (l1 l2 : List GroupDesc),
        l1.map (fun x => (x.groupId, x.metaAddr)) = l2.map (fun x => (x.groupId, x.metaAddr)) →
        (match l1.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64) =
        (match l2.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64) := by
      intro l1
      induction l1 with
      | nil => intro l2 hm; cases l2 <;> simp_all
      | cons a as ih =>
        intro l2 hm
        cases l2 with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
          simp only [List.find?_cons, hm.1.1]
          cases b.groupId == id
          · exact ih bs hm.2
          · exact hm.1.2
    apply h1f
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hij : i = gPos
    · subst hij; simp [g', g]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hwf_g := hg_wf g (List.getElem_mem hgPos)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    (fun h0 => by
      obtain ⟨_, _, _, _, _, hg0, _⟩ := h9 h0
      rw [hg0] at hgPos; simp at hgPos),
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    (by rw [hmap_gid]; exact hgid_nd),
    (by rw [hmap_ma]; exact hgma_nd),
    (by rw [hmap_ma]; exact h26),
    ?_, ?_, ?_, ?_,
    (by rw [hmap_phys]; exact hphys),
    ⟨h32.1,
      fun gx hgx hsc0 => by
        rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact h32.2.1 gx hin hsc0
        · have heq0 : g.activeIdx = g.lastIdx := h32.2.1 g (List.getElem_mem hgPos) hsc0
          dsimp only [g']; omega,
      fun gx hgx h48 hl0 hmp => by
        rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact h32.2.2.1 gx hin h48 hl0 hmp
        · exact h32.2.2.1 g (List.getElem_mem hgPos) h48 hl0 hmp,
      fun gx hgx h48 => by
        rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact h32.2.2.2 gx hin h48
        · exact h32.2.2.2 g (List.getElem_mem hgPos) h48⟩⟩
  · -- `GroupWf` for `st.groups.set gPos g'`:
    intro gx hgx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      simp only [List.getElem_set_self]
      unfold GroupWf at hwf_g ⊢
      obtain ⟨w1, w2, w3, w4, w5, hlast32, _, w8, w9, w10, w11, w12, w13, w_str, w15, w16, w17,
        _, _, _, hfbound, w_virg, w_uniq, wslots⟩ := hwf_g
      obtain ⟨hne', hdisj', hor', hav_act', hav_last', hfr_last', hvirg_step⟩ :=
        activateMask_props hg_act_le hlast32 hfbound hg_hne
      have hor_old : (g.availMask ||| g.freedMask) = g.freedMask := by
        rw [hg_av0, BitVec.zero_or]
      refine ⟨w1, w2, w3, w4, w5, hlast32, hg_act_le, w8, w9, w10, w11, w12, w13,
        (fun hsc48 _ => w_str hsc48 (Or.inr fun hf0 => by
          rw [hf0, BitVec.and_zero] at hg_hne; exact hg_hne rfl)),
        w15, w16, w17, hdisj', hav_act', hav_last', hfr_last',
        (fun idx hgt hle => hvirg_step idx hgt hle (w_virg idx (by dsimp [g'] at hgt; omega) hle)),
        ?_, ?_⟩
      · intro hsc48 hnew_lt g2 hg2 hsc_eq hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hji : j = i
        · subst hji; simp [g', g]
        · simp only [List.getElem_set_ne (Ne.symm hji)] at hsc_eq hact2 ⊢
          exact w_uniq hsc48 (by dsimp [g'] at hnew_lt; omega)
            (st.groups[j]'hj_old) (List.getElem_mem hj_old) hsc_eq hact2
      · intro idx hidx
        have ws := wslots idx hidx
        have hbit_eq :
            (((g'.availMask ||| g'.freedMask).getLsbD idx) || decide (g'.activeIdx < idx)) =
            (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)) := by
          dsimp only [g']
          rw [hor', hor_old]
          by_cases hgt : g.activeIdx < idx
          · have hle : idx ≤ g.lastIdx := by dsimp only [g'] at hidx; omega
            have hfi : g.freedMask.getLsbD idx = true := w_virg idx hgt hle
            simp [hfi]
          · have hgt' : ¬ (newActive < idx) := by omega
            simp [hgt, hgt']
        change (let bitSet := ((g'.availMask ||| g'.freedMask).getLsbD idx) || decide (g'.activeIdx < idx)
          match g.slots[idx]'hidx with | _ => _)
        dsimp only at ws ⊢
        rw [hbit_eq]
        cases hsl : g.slots[idx]'hidx with
        | free hdr => rw [hsl] at ws; exact ws
        | userAlloc aid req off => rw [hsl] at ws; exact ws
        | nestedGroup cgid preq off =>
          rw [hsl] at ws
          obtain ⟨b1, b2, b3, b4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := ws
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcg
          have hki : k ≠ i := by
            intro hki; subst hki; dsimp only [g] at c2; omega
          refine ⟨b1, b2, b3, b4, (st.groups.set i g')[k]'(by simpa using hk),
            List.getElem_mem _, ?_⟩
          simp only [List.getElem_set_ne (Ne.symm hki)]
          exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
    · simp only [List.getElem_set_ne (Ne.symm hij)]
      have hwf_i := hg_wf (st.groups[i]'hi_old) (List.getElem_mem hi_old)
      unfold GroupWf at hwf_i ⊢
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
        w18, w19, w20, w21, w22, w23, wslots⟩ := hwf_i
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
        w18, w19, w20, w21, w22, ?_, ?_⟩
      · intro hsc48 hact_lt g2 hg2 hsc_eq hact2
        dsimp only at hg2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjp : j = gPos
        · subst hjp
          simp only [List.getElem_set_self] at hsc_eq hact2 ⊢
          exact w23 hsc48 hact_lt g (List.getElem_mem hgPos) hsc_eq
            (by dsimp [g'] at hact2; omega)
        · simp only [List.getElem_set_ne (Ne.symm hjp)] at hsc_eq hact2 ⊢
          exact w23 hsc48 hact_lt (st.groups[j]'hj_old) (List.getElem_mem hj_old) hsc_eq hact2
      · intro idx hidx
        have ws := wslots idx hidx
        cases hsl : (st.groups[i]'hi_old).slots[idx]'hidx with
        | free hdr => rw [hsl] at ws; exact ws
        | userAlloc aid req off => rw [hsl] at ws; exact ws
        | nestedGroup cgid preq off =>
          rw [hsl] at ws
          obtain ⟨b1, b2, b3, b4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := ws
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcg
          refine ⟨b1, b2, b3, b4, (st.groups.set gPos g')[k]'(by simpa using hk),
            List.getElem_mem _, ?_⟩
          by_cases hkp : k = gPos
          · subst hkp
            simp only [List.getElem_set_self]
            exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
          · simp only [List.getElem_set_ne (Ne.symm hkp)]
            exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  · -- `parentSlot`:
    intro gx hgx pid pidx hps
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    have hps_old : (st.groups[i]'hi_old).parentSlot = some (pid, pidx) := by
      by_cases hij : i = gPos
      · subst hij; simpa [g', g] using hps
      · simpa [List.getElem_set_ne (Ne.symm hij)] using hps
    have hgid_eq_i : ((st.groups.set gPos g')[i]'hi).groupId = (st.groups[i]'hi_old).groupId := by
      by_cases hij : i = gPos
      · subst hij; simp [g', g]
      · simp [List.getElem_set_ne (Ne.symm hij)]
    obtain ⟨pg, hpg, hpg_id, hpidx, preq, off, hsl⟩ :=
      hpar (st.groups[i]'hi_old) (List.getElem_mem hi_old) pid pidx hps_old
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpg
    refine ⟨(st.groups.set gPos g')[k]'(by simpa using hk), List.getElem_mem _, ?_, ?_⟩
    · by_cases hkp : k = gPos
      · subst hkp; simpa [g', g] using hpg_id
      · simpa [List.getElem_set_ne (Ne.symm hkp)] using hpg_id
    · rw [hgid_eq_i]
      by_cases hkp : k = gPos
      · subst hkp
        simp only [List.getElem_set_self]
        exact ⟨hpidx, preq, off, hsl⟩
      · simp only [List.getElem_set_ne (Ne.symm hkp)]
        exact ⟨hpidx, preq, off, hsl⟩
  · -- `activeRings`: `g` is `ring[0]` in `sc` (NOT in `ring.drop 1` since `ring.Nodup`!)
    intro sc' hsc'
    obtain ⟨hnd, hmem, hdrop, hlinks⟩ := hrings sc' hsc'
    refine ⟨hnd, ?_, ?_, ?_⟩
    · intro gid' hgid'
      obtain ⟨gx, hgx, hx_id, hx_sc⟩ := hmem gid' hgid'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
      refine ⟨(st.groups.set gPos g')[k]'(by simpa using hk), List.getElem_mem _, ?_, ?_⟩
      · by_cases hkp : k = gPos
        · subst hkp; simpa [g', g] using hx_id
        · simpa [List.getElem_set_ne (Ne.symm hkp)] using hx_id
      · by_cases hkp : k = gPos
        · subst hkp; simpa [g', g] using hx_sc
        · simpa [List.getElem_set_ne (Ne.symm hkp)] using hx_sc
    · intro gid' hgid' gx hgx hx_id
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hk_old : k < st.groups.length := by simpa using hk
      have hkp : k ≠ gPos := by
        intro hkp; subst hkp
        simp only [List.getElem_set_self] at hx_id
        have hgid'_eq : gid' = gid := hx_id.symm.trans hgid
        rw [hgid'_eq] at hgid'
        by_cases heq : sc' = sc
        · subst heq
          rw [hring_elem, List.drop_succ_cons, List.drop_zero] at hgid'
          obtain ⟨hnot, _⟩ := List.nodup_cons.mp (hring_elem ▸ hnd)
          exact hnot hgid'
        · obtain ⟨_, hmem_sc, _, _⟩ := hrings sc hsc_len
          rw [hring_elem] at hmem_sc
          obtain ⟨g1, hg1, hg1_id, hg1_sc⟩ := hmem_sc gid List.mem_cons_self
          obtain ⟨g2, hg2, hg2_id, hg2_sc⟩ := hmem gid (List.mem_of_mem_drop hgid')
          obtain ⟨i1, hi1, hg1_eq⟩ := List.mem_iff_getElem.mp hg1
          obtain ⟨i2, hi2, hg2_eq⟩ := List.mem_iff_getElem.mp hg2
          have hi12 : i1 = i2 := nodup_map_getElem_eq hgid_nd hi1 hi2
            (by rw [hg1_eq, hg2_eq, hg1_id, hg2_id])
          subst hi12
          have hg12 : g1 = g2 := hg1_eq.symm.trans hg2_eq
          subst hg12
          exact heq (hg2_sc.symm.trans hg1_sc)
      simp only [List.getElem_set_ne (Ne.symm hkp)] at hx_id ⊢
      exact hdrop gid' hgid' (st.groups[k]'hk_old) (List.getElem_mem hk_old) hx_id
    · intro i hi gx hgx hgi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hk_old : k < st.groups.length := by simpa using hk
      have hmap_eq : List.map (fun gid =>
          match List.find? (fun x => x.groupId == gid) (st.groups.set gPos g') with
          | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc') =
        List.map (fun gid =>
          match List.find? (fun x => x.groupId == gid) st.groups with
          | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc') := by
        apply List.map_congr_left
        intro id _; exact hfind_eq id
      change ((st.groups.set gPos g')[k]'hk).prevMeta =
          ringPrev (List.map (fun gid =>
            match List.find? (fun x => x.groupId == gid) (st.groups.set gPos g') with
            | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc')) i ∧
        ((st.groups.set gPos g')[k]'hk).nextMeta =
          ringNext (List.map (fun gid =>
            match List.find? (fun x => x.groupId == gid) (st.groups.set gPos g') with
            | some x => x.metaAddr | none => 0#64) (st.activeRings[sc']'hsc')) i
      rw [hmap_eq]
      by_cases hkp : k = gPos
      · subst hkp
        simp only [List.getElem_set_self] at hgi ⊢
        exact hlinks i hi g (List.getElem_mem hgPos) hgi
      · simp only [List.getElem_set_ne (Ne.symm hkp)] at hgi ⊢
        exact hlinks i hi (st.groups[k]'hk_old) (List.getElem_mem hk_old) hgi
  · -- Unqueued `prevMeta = 0 ∧ nextMeta = 0` & `userAllocIds` Nodup:
    have hfm : List.flatMap userAllocIds (st.groups.set gPos g') = List.flatMap userAllocIds st.groups := by
      simp only [List.flatMap_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map]
      by_cases hij : i = gPos
      · subst hij; simp [userAllocIds, g', g]
      · simp [List.getElem_set_ne (Ne.symm hij)]
    refine ⟨hfm ▸ hunq.1, fun gx hgx hcond => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkp : k = gPos
    · subst hkp
      simp only [List.getElem_set_self] at hcond ⊢
      obtain ⟨_, hmem_sc, _, _⟩ := hrings sc hsc_len
      rw [hring_elem] at hmem_sc
      obtain ⟨g1, hg1, hg1_id, hg1_sc⟩ := hmem_sc gid List.mem_cons_self
      obtain ⟨i1, hi1, hg1_eq⟩ := List.mem_iff_getElem.mp hg1
      have hi1k : i1 = k := nodup_map_getElem_eq hgid_nd hi1 hk_old
        (by rw [hg1_eq, hg1_id, hgid])
      subst hi1k
      have hg1_g : g1 = g := hg1_eq.symm
      have hg_sc : g.sc = sc := hg1_g ▸ hg1_sc
      exfalso
      rcases hcond with hge | hall
      · dsimp only [g'] at hge; omega
      · have hsc_g' : g'.sc < st.activeRings.length := by dsimp only [g']; rw [hg_sc]; exact hsc_len
        have hn := hall hsc_g'
        dsimp only [g'] at hn
        have hget : st.activeRings[g.sc]'hsc_g' = gid :: rest := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem, hg_sc, hring]
        rw [hget, hgid] at hn
        exact hn List.mem_cons_self
    · simp only [List.getElem_set_ne (Ne.symm hkp)] at hcond ⊢
      exact hunq.2 (st.groups[k]'hk_old) (List.getElem_mem hk_old) hcond

end VerifiedLibraries.Mallocng.Pure
end
