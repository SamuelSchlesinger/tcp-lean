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
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure

/-!
# Pure `realloc` `get_meta` Bounds & In-Place Slack Resize (`VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure`)

Pure `get_meta` arithmetic, stride divisibility, slack bounds (`ReallocSlotFacts` /
`reallocSlotFacts_of_userAlloc`), and `MallocngStateInv` + consolidation-invariant preservation for
in-place `realloc` growth (`inPlaceResizeState` / `inPlaceResize_inv`).

Re-exported publicly by `VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure`. Imports **only**
`ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*` (`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `get_meta`, Stride Divisibility, & Slack Bounds for Live User Slots -/

private theorem sizeClassUnits_ge28_fin (i : Fin 48) (h28 : 28 ≤ i.val) :
    292 ≤ sizeClassUnits i.val := by
  revert i h28; decide

theorem sizeClassUnits_ge_of_ge28 {sc : Nat} (hsc : sc < 48) (h28 : 28 ≤ sc) :
    292 ≤ sizeClassUnits sc :=
  sizeClassUnits_ge28_fin ⟨sc, hsc⟩ h28

theorem groupStride_mod16 {sc lastIdx mapPages : Nat}
    (hsc_or_mp : sc < 48 ∨ 0 < mapPages) :
    groupStride sc lastIdx mapPages % 16 = 0 := by
  unfold groupStride
  by_cases hsc : sc < 48
  · by_cases hc : (lastIdx == 0 && 0 < mapPages) = true
    · simp only [hsc, hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hmp : 0 < mapPages := hc.2
      omega
    · simp only [hsc, hc, Bool.false_eq_true, ↓reduceIte]
      unfold sizeClassStride UNIT
      omega
  · rcases hsc_or_mp with h1 | hmp
    · exact absurd h1 hsc
    · simp only [hsc, ↓reduceIte]
      omega

/-- Bundles all pure `get_meta` and slack arithmetic facts for a live `.userAlloc` slot `(gPos, idx)`
    in `st.groups`. -/
structure ReallocSlotFacts (st : MallocngState) (g : GroupDesc)
    (idx allocId oldReq off : Nat) : Prop where
  aid_lt : allocId < st.nextAllocId
  idx_le_act : idx ≤ g.activeIdx
  act_le_last : g.activeIdx ≤ g.lastIdx
  last_lt32 : g.lastIdx < 32
  slots_len : g.slots.length = g.lastIdx + 1
  avail_false : g.availMask.getLsbD idx = false
  freed_false : g.freedMask.getLsbD idx = false
  off_le255 : off ≤ 255
  fit_stride : 16 * off + oldReq + 4 ≤ g.stride
  stride_mod16 : g.stride % 16 = 0
  offset16_mul16 : 16 * (idx * (g.stride / 16) + off) = idx * g.stride + 16 * off
  offset16_le : idx * (g.stride / 16) + off ≤ 65535
  sc_cases : g.sc < 48 ∨ g.sc = MMAP_SC
  va_end_le : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ PURE_USER_VA_LIMIT
  mp_offset_bound : 0 < g.mapPages → idx * (g.stride / 16) + off ≤ g.mapPages * 256 - 1
  sc48_offset_bounds :
    (g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) →
    g.sc < 48 →
      idx * sizeClassUnits g.sc ≤ idx * (g.stride / 16) + off ∧
      idx * (g.stride / 16) + off < (idx + 1) * sizeClassUnits g.sc
  remSlack_lt_2p31 :
    (g.sc < 48 → g.stride < 2 ^ 31) →
      (g.stride - 4) - (16 * off + oldReq) < 2 ^ 31

theorem reallocSlotFacts_of_userAlloc {st : MallocngState} {g : GroupDesc}
    {idx allocId oldReq off : Nat}
    (hgw : GroupWf st g)
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId oldReq off) :
    ReallocSlotFacts st g idx allocId oldReq off := by
  have hlast_lt32 : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hact_le_last : g.activeIdx ≤ g.lastIdx := hgw.2.2.2.2.2.2.1
  have hsc_cases : g.sc < 48 ∨ g.sc = MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
  have hsc63 := hgw.2.2.2.2.2.2.2.2.2.1
  have hmp_prop := hgw.2.2.2.2.2.2.2.2.2.2.2.1
  have hmp0_prop := hgw.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcnt_str := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslots_len : g.slots.length = g.lastIdx + 1 :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw_slot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hw_slot
  obtain ⟨hbs, haid_lt, hoff_le, hfit, _, hsc63_slack⟩ := hw_slot
  rw [Bool.or_eq_false_iff, BitVec.getLsbD_or, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbs
  have hidx_le_act : idx ≤ g.activeIdx := by omega
  have hstr_mod16 : g.stride % 16 = 0 := by
    unfold GroupDesc.stride
    apply groupStride_mod16
    rcases hsc_cases with h48 | h63
    · exact Or.inl h48
    · exact Or.inr (hsc63 h63).2.1
  have hoff_mul16 : 16 * (idx * (g.stride / 16) + off) = idx * g.stride + 16 * off := by
    have hdiv : 16 * (g.stride / 16) = g.stride := by omega
    calc 16 * (idx * (g.stride / 16) + off)
        = 16 * (idx * (g.stride / 16)) + 16 * off := Nat.mul_add _ _ _
      _ = idx * (16 * (g.stride / 16)) + 16 * off := by
          rw [← Nat.mul_assoc, Nat.mul_comm 16 idx, Nat.mul_assoc]
      _ = idx * g.stride + 16 * off := by rw [hdiv]
  have hbound_idx : idx * g.stride + 16 * off + 4 ≤ (g.lastIdx + 1) * g.stride := by
    have h1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : idx * g.stride + g.stride = (idx + 1) * g.stride := by
      rw [Nat.succ_mul]
    omega
  have hoff_le65535 : idx * (g.stride / 16) + off ≤ 65535 := by
    rcases hcnt_str with hle_fff | hlast0
    · omega
    · have hidx0 : idx = 0 := by omega
      subst hidx0
      simp only [Nat.zero_mul, Nat.zero_add]
      omega
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ PURE_USER_VA_LIMIT := by
    by_cases hmp : 0 < g.mapPages
    · obtain ⟨_, _, _, h16, hva⟩ := hmp_prop hmp
      omega
    · have hmp0 : g.mapPages = 0 := by omega
      obtain ⟨_, h12, hva⟩ := hmp0_prop hmp0
      omega
  refine {
    aid_lt := haid_lt
    idx_le_act := hidx_le_act
    act_le_last := hact_le_last
    last_lt32 := hlast_lt32
    slots_len := hslots_len
    avail_false := hbs.1.1
    freed_false := hbs.1.2
    off_le255 := hoff_le
    fit_stride := hfit
    stride_mod16 := hstr_mod16
    offset16_mul16 := hoff_mul16
    offset16_le := hoff_le65535
    sc_cases := hsc_cases
    va_end_le := hva_end
    mp_offset_bound := fun hmp => by
      obtain ⟨_, _, _, h16, _⟩ := hmp_prop hmp
      omega
    sc48_offset_bounds := fun hlast0_sc hsc48 => by
      by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · obtain ⟨hlast0, hmp⟩ := hc
        have hidx0 : idx = 0 := by omega
        subst hidx0
        rcases hlast0_sc hsc48 hlast0 hmp with h28 | ⟨hsc27, hmp1⟩
        · have hu : 292 ≤ sizeClassUnits g.sc := sizeClassUnits_ge_of_ge28 hsc48 h28
          simp only [Nat.zero_mul, Nat.zero_add]
          omega
        · have hu27 : sizeClassUnits 27 = 255 := by decide
          have hstr27 : g.stride = 4080 := by
            unfold GroupDesc.stride groupStride
            simp [hsc27, hlast0, hmp1]
          rw [hsc27, hu27]
          simp only [Nat.zero_mul, Nat.zero_add]
          omega
      · have hor : g.lastIdx ≠ 0 ∨ g.mapPages = 0 := by omega
        have hstr_eq : g.stride = sizeClassStride g.sc := by
          unfold GroupDesc.stride
          exact groupStride_multi_slot hsc48 hor
        have hdiv : g.stride / 16 = sizeClassUnits g.sc := by
          rw [hstr_eq]
          unfold sizeClassStride UNIT
          omega
        rw [hdiv]
        have hfit' : 16 * off + oldReq + 4 ≤ sizeClassUnits g.sc * 16 := by
          simpa [hstr_eq, sizeClassStride, UNIT] using hfit
        refine ⟨by omega, ?_⟩
        rw [Nat.succ_mul]
        omega
    remSlack_lt_2p31 := fun hsc48_str => by
      rcases hsc_cases with h48 | h63
      · have hlt := hsc48_str h48
        omega
      · have hlt := hsc63_slack h63
        have hstr_eq : g.stride = g.mapPages * 4096 - 16 := by
          unfold GroupDesc.stride; rw [h63]; exact groupStride_mmap
        omega
  }

/-! ## 2. In-Place Slack Resize (`inPlaceResizeState` & `inPlaceResize_inv`) -/

private theorem findSome_mem_of_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {v : β}, l.findSome? f = some v → ∃ x ∈ l, f x = some v
  | [], _, h => nomatch h
  | x :: xs, v, h => by
      simp only [List.findSome?_cons] at h
      cases hfx : f x with
      | some w =>
          rw [hfx, Option.some.injEq] at h
          exact ⟨x, List.Mem.head _, hfx.trans (congrArg some h)⟩
      | none =>
          rw [hfx] at h
          obtain ⟨y, hy, hfy⟩ := findSome_mem_of_some h
          exact ⟨y, List.Mem.tail _ hy, hfy⟩

theorem groupAllocHit_mem_userAllocIds {g : GroupDesc} {allocId : Nat} {bs : List (BitVec 8)}
    (hhit : groupAllocHit g allocId = some bs) : allocId ∈ userAllocIds g := by
  unfold groupAllocHit at hhit
  obtain ⟨⟨sl, k⟩, hmem, hfk⟩ := findSome_mem_of_some hhit
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  obtain ⟨hk', hsl_eq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hmem)
  dsimp only at hfk
  cases hsl : g.slots[k]'hk' with
  | free _ => rw [hsl] at hsl_eq; subst hsl_eq; nomatch hfk
  | nestedGroup _ _ _ => rw [hsl] at hsl_eq; subst hsl_eq; nomatch hfk
  | userAlloc aid req off =>
    rw [hsl] at hsl_eq; subst hsl_eq
    by_cases heq : aid == allocId
    · cases eq_of_beq heq
      exact List.mem_filterMap.mpr ⟨.userAlloc allocId req off, hsl ▸ List.getElem_mem hk', rfl⟩
    · simp [heq] at hfk

/-- Pure state transition for in-place `realloc` growth within the existing slot's slack
    (`__libc_realloc+0x2cc..+0x320`). -/
def inPlaceResizeState (st : MallocngState) (gPos idx allocId newReq off : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with
        groups := st.groups.set gPos
          { g with slots := g.slots.set idx (.userAlloc allocId newReq off) } }

theorem inPlaceResize_inv {st : MallocngState}
    {gPos idx allocId oldReq newReq off : Nat}
    (hinv : MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hnew_lt_thr : newReq < MMAP_THRESHOLD)
    (hfit_new : 16 * off + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride) :
    let g := st.groups[gPos]'hgPos
    let st' := inPlaceResizeState st gPos idx allocId newReq off
    let newInfo : BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages
    }
    MallocngStateInv st' ∧
    st'.allocTable = (fun k' => if k' = allocId then some (encodeBlockInfo newInfo) else st.allocTable k') ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  intro g st' newInfo
  let g' : GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', inPlaceResizeState, hgPos, g, g']
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    ⟨h30a, h30b⟩, h31, h32⟩ := hinv
  have hgw : GroupWf st g := h27 g (List.getElem_mem hgPos)
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hgid_map : (st'.groups.map GroupDesc.groupId) = (st.groups.map GroupDesc.groupId) := by
    rw [hst']; exact map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos g' rfl
  have hmeta_map : (st'.groups.map GroupDesc.metaAddr) = (st.groups.map GroupDesc.metaAddr) := by
    rw [hst']; exact map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos g' rfl
  have hphys_map : (st'.groups.map GroupDesc.physBytes) = (st.groups.map GroupDesc.physBytes) := by
    rw [hst']; exact map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos g' rfl
  have hua_eq : userAllocIds g' = userAllocIds g := by
    unfold userAllocIds
    exact filterMap_set_eq_of_eq _ g.slots idx hidx (.userAlloc allocId newReq off) (by simp [g, hsl])
  have hflat_eq : (st'.groups.flatMap userAllocIds) = (st.groups.flatMap userAllocIds) := by
    rw [hst']; exact flatMap_set_eq_of_eq userAllocIds st.groups gPos hgPos g' hua_eq
  have hgw_all : ∀ gx ∈ st'.groups, GroupWf st' gx := by
    rw [hst']
    intro gx hgx_mem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k
      simp only [List.getElem_set_self]
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, w23, w24⟩ := hgw
      unfold GroupWf
      dsimp only [g']
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, by simpa using w17, w18, w19, w20, w21, w22, ?_, ?_⟩
      · intro hsc_g' hact_lt g2 hg2_mem hsc2 hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2_mem
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjg : j = gPos
        · subst j; simp
        · simp only [List.getElem_set_ne (Ne.symm hjg)] at hsc2 hact2 ⊢
          exact w23 hsc_g' hact_lt _ (List.getElem_mem hj_old) hsc2 hact2
      · intro j hj
        have hj_old : j < g.slots.length := by simpa using hj
        by_cases hj_idx : j = idx
        · subst j
          have hw_idx := w24 idx hidx
          change g.slots[idx]'hidx = _ at hsl
          rw [hsl] at hw_idx
          simp only [List.getElem_set_self]
          exact ⟨hw_idx.1, hsf.aid_lt, hsf.off_le255, hfit_new,
            fun hge => absurd hnew_lt_thr (by omega),
            fun h63 => absurd h63 (by change g.sc < 48 at hsc48; unfold MMAP_SC; omega)⟩
        · have hget_ne : (g.slots.set idx (.userAlloc allocId newReq off))[j]'hj = g.slots[j]'hj_old := by
            simp [List.getElem_set_ne (Ne.symm hj_idx)]
          have hw_j := w24 j hj_old
          rw [hget_ne]
          cases hsl_j : g.slots[j]'hj_old with
          | free h3 => rw [hsl_j] at hw_j; exact hw_j
          | userAlloc aid req off2 => rw [hsl_j] at hw_j; exact hw_j
          | nestedGroup cgid preq off2 =>
            rw [hsl_j] at hw_j
            obtain ⟨nb1, nb2, nb3, nb4, cg, hcg_mem, hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩ := hw_j
            obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hcg_mem
            have hci_ne : ci ≠ gPos := by
              intro heq; subst ci; change g.sc < g.sc at hcg_sc; omega
            refine ⟨nb1, nb2, nb3, nb4, (st.groups.set gPos g')[ci]'(by simpa using hci),
              List.getElem_mem _, ?_⟩
            simp only [List.getElem_set_ne (Ne.symm hci_ne)]
            exact ⟨hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩
    · simp only [List.getElem_set_ne (Ne.symm hkg)]
      let gk := st.groups[k]'hk_old
      have hgwk : GroupWf st gk := h27 gk (List.getElem_mem hk_old)
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, w23, w24⟩ := hgwk
      unfold GroupWf
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, ?_, ?_⟩
      · intro hsc_k hact_lt g2 hg2_mem hsc2 hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2_mem
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjg : j = gPos
        · subst j
          simp only [List.getElem_set_self, g'] at hsc2 hact2 ⊢
          exact w23 hsc_k hact_lt g (List.getElem_mem hgPos) hsc2 hact2
        · simp only [List.getElem_set_ne (Ne.symm hjg)] at hsc2 hact2 ⊢
          exact w23 hsc_k hact_lt _ (List.getElem_mem hj_old) hsc2 hact2
      · intro j hj
        have hw_j := w24 j hj
        cases hsl_j : gk.slots[j]'hj with
        | free h3 => rw [hsl_j] at hw_j; exact hw_j
        | userAlloc aid req off2 => rw [hsl_j] at hw_j; exact hw_j
        | nestedGroup cgid preq off2 =>
          rw [hsl_j] at hw_j
          obtain ⟨nb1, nb2, nb3, nb4, cg, hcg_mem, hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩ := hw_j
          obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hcg_mem
          by_cases hci_g : ci = gPos
          · subst ci
            refine ⟨nb1, nb2, nb3, nb4, (st.groups.set gPos g')[gPos]'(by simpa using hci),
              List.getElem_mem _, ?_⟩
            simp only [List.getElem_set_self, g']
            exact ⟨hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩
          · refine ⟨nb1, nb2, nb3, nb4, (st.groups.set gPos g')[ci]'(by simpa using hci),
              List.getElem_mem _, ?_⟩
            simp only [List.getElem_set_ne (Ne.symm hci_g)]
            exact ⟨hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩
  have hparent_all : ∀ gx ∈ st'.groups, ∀ pid pidx, gx.parentSlot = some (pid, pidx) →
      ∃ pg ∈ st'.groups, pg.groupId = pid ∧
        ∃ (h : pidx < pg.slots.length) (preq off2 : Nat),
          pg.slots[pidx]'h = .nestedGroup gx.groupId preq off2 := by
    rw [hst']
    intro gx hgx_mem pid pidx hps
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    have hk_old : k < st.groups.length := by simpa using hk
    have hps_old : (st.groups[k]'hk_old).parentSlot = some (pid, pidx) ∧
        (st.groups[k]'hk_old).groupId = ((st.groups.set gPos g')[k]'hk).groupId := by
      by_cases hkg : k = gPos
      · subst k; rw [List.getElem_set_self] at hps ⊢; exact ⟨hps, rfl⟩
      · rw [List.getElem_set_ne (Ne.symm hkg)] at hps ⊢; exact ⟨hps, rfl⟩
    obtain ⟨pg, hpg_mem, hpg_id, hpidx, preq, off2, hpg_sl⟩ :=
      h28 _ (List.getElem_mem hk_old) pid pidx hps_old.1
    obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp hpg_mem
    by_cases hpi_g : pi = gPos
    · subst pi
      have hpidx_ne : pidx ≠ idx := by
        intro heq; subst pidx; change g.slots[idx]'hpidx = _ at hpg_sl; rw [hsl] at hpg_sl; nomatch hpg_sl
      refine ⟨(st.groups.set gPos g')[gPos]'(by simpa using hpi), List.getElem_mem _, ?_⟩
      simp only [List.getElem_set_self]
      refine ⟨hpg_id, by simpa [g'] using hpidx, preq, off2, ?_⟩
      simp only [g', List.getElem_set_ne (Ne.symm hpidx_ne), ← hps_old.2]; exact hpg_sl
    · refine ⟨(st.groups.set gPos g')[pi]'(by simpa using hpi), List.getElem_mem _, ?_⟩
      simp only [List.getElem_set_ne (Ne.symm hpi_g), ← hps_old.2]
      exact ⟨hpg_id, hpidx, preq, off2, hpg_sl⟩
  have hrings_all : ∀ (sc : Nat) (hsc : sc < st'.activeRings.length),
      let ring := st'.activeRings[sc]'hsc
      ring.Nodup ∧
      (∀ gid ∈ ring, ∃ gx ∈ st'.groups, gx.groupId = gid ∧ gx.sc = sc) ∧
      (∀ gid ∈ ring.drop 1, ∀ gx ∈ st'.groups, gx.groupId = gid →
        gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32) ∧
      (∀ (i : Nat) (hi : i < ring.length), ∀ gx ∈ st'.groups, gx.groupId = ring[i]'hi →
        let ringAddrs := ring.map fun gid =>
          match st'.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr
          | none => 0#64
        gx.prevMeta = ringPrev ringAddrs i ∧ gx.nextMeta = ringNext ringAddrs i) := by
    rw [hst']
    intro sc hsc
    obtain ⟨r1, r2, r3, r4⟩ := h29 sc hsc
    refine ⟨r1, ?_, ?_, ?_⟩
    · intro gid hgid
      obtain ⟨gx, hgx_m, hgx_id, hgx_sc⟩ := r2 gid hgid
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      refine ⟨(st.groups.set gPos g')[k]'(by simpa using hk), List.getElem_mem _, ?_⟩
      by_cases hkg : k = gPos
      · subst k; simp [g', g, hgx_id, hgx_sc]
      · simp [List.getElem_set_ne (Ne.symm hkg), hgx_id, hgx_sc]
    · intro gid hgid gx hgx_m hgx_id
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      have hk_old : k < st.groups.length := by simpa using hk
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self, g'] at hgx_id ⊢
        exact r3 gid hgid g (List.getElem_mem hgPos) hgx_id
      · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id ⊢
        exact r3 gid hgid _ (List.getElem_mem hk_old) hgx_id
    · intro i hi gx hgx_m hgx_id
      have hmap_eq : (st.activeRings[sc]'hsc).map (fun gid =>
          match (st.groups.set gPos g').find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) =
        (st.activeRings[sc]'hsc).map (fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) := by
        apply List.map_congr_left; intro gid _
        exact find_set_metaAddr st.groups gPos hgPos g' rfl rfl gid
      dsimp only; rw [hmap_eq]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      have hk_old : k < st.groups.length := by simpa using hk
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self, g'] at hgx_id ⊢
        exact r4 i hi g (List.getElem_mem hgPos) hgx_id
      · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id ⊢
        exact r4 i hi _ (List.getElem_mem hk_old) hgx_id
  have hunlinked : ∀ gx ∈ st'.groups,
      (gx.sc ≥ 48 ∨ ∀ (hsc : gx.sc < st'.activeRings.length), gx.groupId ∉ st'.activeRings[gx.sc]'hsc) →
        gx.prevMeta = 0#64 ∧ gx.nextMeta = 0#64 ∧
        (gx.sc < 48 → gx.availMask = 0#32 ∧ gx.freedMask = 0#32) := by
    rw [hst']
    intro gx hgx_m hcond
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k; simp only [List.getElem_set_self, g'] at hcond ⊢
      exact h30b g (List.getElem_mem hgPos) hcond
    · simp only [List.getElem_set_ne (Ne.symm hkg)] at hcond ⊢
      exact h30b _ (List.getElem_mem hk_old) hcond
  have hgeom_g' : ∀ gx ∈ st'.groups, ∃ g0 ∈ st.groups,
      gx.sc = g0.sc ∧ gx.activeIdx = g0.activeIdx ∧ gx.lastIdx = g0.lastIdx ∧
      gx.mapPages = g0.mapPages ∧ gx.stride = g0.stride := by
    intro gx hgx; rw [hst'] at hgx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
    have hk_st : k < st.groups.length := by simpa using hk
    by_cases hk_eq : k = gPos
    · subst hk_eq; simp only [List.getElem_set_self]
      exact ⟨g, List.getElem_mem hk_st, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
      exact ⟨st.groups[k]'hk_st, List.getElem_mem hk_st, rfl, rfl, rfl, rfl, rfl⟩
  have hinv' : MallocngStateInv st' := by
    unfold MallocngStateInv
    refine ⟨by simpa [hst'] using h1, by simpa [hst'] using h2, by simpa [hst'] using h3,
      by simpa [hst'] using h4, by simpa [hst'] using h5, by simpa [hst'] using h6,
      by simpa [hst'] using h7, by simpa [hst'] using h8,
      (fun h0 => by
        have h0_old : st.initDone = 0 := by simpa [hst'] using h0
        have hemp := (h9 h0_old).2.2.2.2.2.1
        have hpos' : gPos < [].length := hemp ▸ hgPos
        nomatch hpos'),
      by simpa [hst'] using h10, by simpa [hst'] using h11, by simpa [hst'] using h12,
      by simpa [hst'] using h13, by simpa [hst'] using h14, by simpa [hst'] using h15,
      by simpa [hst'] using h16, by simpa [hst'] using h17, by simpa [hst'] using h18,
      by simpa [hst'] using h19, by simpa [hst'] using h20, by simpa [hst'] using h21,
      by simpa [hst'] using h22, by simpa [hst'] using h23,
      hgid_map ▸ h24, hmeta_map ▸ h25,
      by rw [hmeta_map]; simpa [hst'] using h26,
      hgw_all, hparent_all, hrings_all, ⟨hflat_eq ▸ h30a, hunlinked⟩,
      by rw [hphys_map]; simpa [hst'] using h31,
      ⟨by simpa [hst'] using h32.1,
        fun gx hgx hsc0 => by
          obtain ⟨g0, hg0, es, ea, el, _, _⟩ := hgeom_g' gx hgx
          rw [ea, el]; exact h32.2.1 g0 hg0 (es ▸ hsc0),
        fun gx hgx h48 hl0 hmp0 => by
          obtain ⟨g0, hg0, es, _, el, em, _⟩ := hgeom_g' gx hgx
          rw [es, em]; exact h32.2.2.1 g0 hg0 (es ▸ h48) (el ▸ hl0) (em ▸ hmp0),
        fun gx hgx h48 => by
          obtain ⟨g0, hg0, es, _, _, _, estr⟩ := hgeom_g' gx hgx
          rw [estr]; exact h32.2.2.2 g0 hg0 (es ▸ h48)⟩⟩
  refine ⟨hinv', ?_, by simp [hst'], by rw [hphys_map]⟩
  -- `allocTable` equality:
  funext qid
  by_cases hq : qid = allocId
  · subst qid
    simp only [↓reduceIte, MallocngState.allocTable, hst']
    have hin_g : allocId ∈ userAllocIds g :=
      List.mem_filterMap.mpr ⟨.userAlloc allocId oldReq off, hsl ▸ List.getElem_mem hidx, rfl⟩
    have hnone_grp : ∀ k (hk : k < gPos), groupAllocHit (st.groups[k]'(by omega)) allocId = none := by
      intro k hk
      cases hgh : groupAllocHit (st.groups[k]'(by omega)) allocId with
      | none => rfl
      | some bs =>
        have hin_k : allocId ∈ userAllocIds (st.groups[k]'(by omega)) :=
          groupAllocHit_mem_userAllocIds hgh
        have heq := nodup_flatMap_unique h30a (by omega) hgPos hin_k hin_g
        omega
    have hnd_g : (userAllocIds g).Nodup := by
      have hmem_g : g ∈ st.groups := List.getElem_mem hgPos
      obtain ⟨l1, l2, hgrp_eq⟩ := List.append_of_mem hmem_g
      rw [hgrp_eq] at h30a
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at h30a
      exact h30a.2.1.1
    have hidx_g : idx < g.slots.length := hidx
    have hhit_g' : groupAllocHit g' allocId = some (encodeBlockInfo newInfo) := by
      unfold groupAllocHit
      apply zipIdx_findSome_set_hit _ g.slots idx 0 hidx_g (.userAlloc allocId newReq off)
      · intro j hj
        simp only [Nat.zero_add]
        cases hsl_j : g.slots[j]'(by omega) with
        | free _ => rfl
        | nestedGroup _ _ _ => rfl
        | userAlloc aid2 r2 o2 =>
          by_cases ha : aid2 == allocId
          · have ha_eq : aid2 = allocId := beq_iff_eq.mp ha; subst aid2
            unfold userAllocIds at hnd_g
            have heq := nodup_filterMap_unique (a := allocId) hnd_g (by omega : j < g.slots.length) hidx_g
              (by simp [hsl_j]) (by simp [g, hsl])
            omega
          · simp [ha]
      · simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte, Option.some.injEq]; rfl
    rw [findSome_set_hit (groupAllocHit · allocId) st.groups gPos hgPos g' _ hnone_grp hhit_g']
  · simp only [hq, ↓reduceIte, MallocngState.allocTable, hst']
    have hgh_eq : groupAllocHit g' qid = groupAllocHit g qid := by
      unfold groupAllocHit
      apply zipIdx_findSome_set_eq _ g.slots idx 0 hidx (.userAlloc allocId newReq off)
      have hne : (allocId == qid) = false := beq_false_of_ne (Ne.symm hq)
      simp [g, hsl, hne]
    rw [findSome_set_eq (groupAllocHit · qid) st.groups gPos hgPos g' hgh_eq]

theorem inPlaceResizeState_sc0_act {st : MallocngState} {gPos idx allocId newReq off : Nat}
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (inPlaceResizeState st gPos idx allocId newReq off).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold inPlaceResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hsc0
  | some g0 =>
    dsimp only
    intro gx hgx h0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      cases (List.getElem?_eq_getElem hi_old).symm.trans hget
      simp only [List.getElem_set_self] at h0 ⊢
      exact hsc0 _ (List.getElem_mem hi_old) h0
    · simp only [List.getElem_set_ne (Ne.symm hij)] at h0 ⊢
      exact hsc0 _ (List.getElem_mem hi_old) h0

theorem inPlaceResizeState_last0_sc {st : MallocngState} {gPos idx allocId newReq off : Nat}
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (inPlaceResizeState st gPos idx allocId newReq off).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
        (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold inPlaceResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hlast0
  | some g0 =>
    dsimp only
    intro gx hgx hsc h0 hmp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      cases (List.getElem?_eq_getElem hi_old).symm.trans hget
      simp only [List.getElem_set_self] at hsc h0 hmp ⊢
      exact hlast0 _ (List.getElem_mem hi_old) hsc h0 hmp
    · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc h0 hmp ⊢
      exact hlast0 _ (List.getElem_mem hi_old) hsc h0 hmp

theorem inPlaceResizeState_sc48_stride {st : MallocngState} {gPos idx allocId newReq off : Nat}
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (inPlaceResizeState st gPos idx allocId newReq off).groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold inPlaceResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hstr
  | some g0 =>
    dsimp only
    intro gx hgx hsc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      cases (List.getElem?_eq_getElem hi_old).symm.trans hget
      simp only [List.getElem_set_self, GroupDesc.stride] at hsc ⊢
      exact hstr _ (List.getElem_mem hi_old) hsc
    · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc ⊢
      exact hstr _ (List.getElem_mem hi_old) hsc

end VerifiedLibraries.Mallocng.Pure

end
