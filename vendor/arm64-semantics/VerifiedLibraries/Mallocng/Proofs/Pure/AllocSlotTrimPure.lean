/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure

/-!
# Unified `alloc_slot` Post-State & Trimmed Single-Slot `mmap` Commit (`AllocSlotTrimPure`)

When `alloc_slot(sc, req)` (`24 < sc < 48`) takes the trimmed single-slot `mmap` path
(`cnt = 1`, `lastIdx = 0`, `activeIdx = 0`, `mapPages * 4096 = pageAlignUp (req + 20)` with
`mapPages * 4096 < sizeClassStride sc + 16`), the group's actual stride
`mapPages * 4096 - 16` satisfies `req + 4 ≤ stride < sizeClassStride sc`.
Once `__libc_malloc_impl` commits slot `0` (`availMask := 0#32`, `freedMask = 0#32`),
`GroupWf`'s non-empty-mask stride guard (`availMask ≠ 0#32 ∨ freedMask ≠ 0#32 → sizeClassStride sc ≤ stride`)
holds vacuously, restoring full `MallocngStateInv`!

`AllocSlotPostOk` packages both the standard `MallocngStateInv` case (which ALWAYS holds when
`sc ≤ 24`, including every recursive `alloc_slot` call) and the `24 < sc` trimmed single-slot
`mmap` case behind a single unified `st'` and `gPos` so neither `allocSlotSpec` nor `enframe`
needs any spatial branching.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-- Pre-commit witness for a trimmed single-slot (`lastIdx = 0`, `activeIdx = 0`) `mmap` group
    created at `28 ≤ sc < 48` when `mapPages * 4096 < sizeClassStride sc + 16`. -/
def TrimmedRootMmapWitness (sc req : Nat) (st₁ : MallocngState)
    (metaAddr groupAddr : BitVec 64) (mapPages : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) : Prop :=
  28 ≤ sc ∧
  sc < 48 ∧
  MallocngStateInv st₁ ∧
  st₁.initDone = 1 ∧
  st₁.activeRings[sc]? = some [] ∧
  metaAddr ≠ 0#64 ∧
  (∃ ma ∈ st₁.metaAreas, ∃ k < ma.carvedSlots,
    metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  metaAddr ∉ st₁.freeMetaRing ∧
  metaAddr ∉ st₁.groups.map GroupDesc.metaAddr ∧
  groupAddr ≠ 0#64 ∧
  PURE_MMAP_MIN_ADDR ≤ groupAddr.toNat ∧
  groupAddr.toNat % 4096 = 0 ∧
  groupAddr.toNat + mapPages * 4096 ≤ PURE_USER_VA_LIMIT ∧
  0 < mapPages ∧
  req + 4 ≤ groupStride sc 0 mapPages ∧
  4096 * st₁.metaAreas.length +
    (st₁.groups.map GroupDesc.physBytes).sum + mapPages * 4096 ≤ MAX_HEAP_PHYS_INIT ∧
  let _ := hdr3
  mapPages * 4096 < 2 ^ 31

/-- Unified pure post-state predicate at `alloc_slot(sc, req)` exit for `(st', gPos)`. -/
def AllocSlotPostOk (sc req : Nat) (st' : MallocngState) (gPos : Nat) : Prop :=
  (MallocngStateInv st' ∧
    ∃ hgPos : gPos < st'.groups.length,
      (st'.groups[gPos]'hgPos).sc = sc ∧
      (st'.groups[gPos]'hgPos).availMask ≠ 0#32 ∧
      req + 4 ≤ (st'.groups[gPos]'hgPos).stride) ∨
  (∃ (st₁ : MallocngState) (metaAddr groupAddr : BitVec 64) (mapPages : Nat)
     (hdr3 : Option (BitVec 8 × BitVec 16)),
    TrimmedRootMmapWitness sc req st₁ metaAddr groupAddr mapPages hdr3 ∧
    st' = insertRootMmapGroupState st₁ sc
      (mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3) ∧
    gPos = st₁.groups.length)

theorem AllocSlotPostOk.of_inv {sc req : Nat} {st' : MallocngState} {gPos : Nat}
    (hinv : MallocngStateInv st')
    (hgPos : gPos < st'.groups.length)
    (hsc : (st'.groups[gPos]'hgPos).sc = sc)
    (hmask : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hfit : req + 4 ≤ (st'.groups[gPos]'hgPos).stride) :
    AllocSlotPostOk sc req st' gPos :=
  Or.inl ⟨hinv, hgPos, hsc, hmask, hfit⟩

/-- For `sc ≤ 24` (including all recursive `alloc_slot(pSc, preq)` calls where `pSc ≤ 23`),
    `AllocSlotPostOk` always yields `MallocngStateInv st'`. -/
theorem AllocSlotPostOk.inv_of_le24 {sc req : Nat} {st' : MallocngState} {gPos : Nat}
    (hle : sc ≤ 24) (hok : AllocSlotPostOk sc req st' gPos) :
    MallocngStateInv st' ∧
    ∃ hgPos : gPos < st'.groups.length,
      (st'.groups[gPos]'hgPos).sc = sc ∧
      (st'.groups[gPos]'hgPos).availMask ≠ 0#32 ∧
      req + 4 ≤ (st'.groups[gPos]'hgPos).stride := by
  rcases hok with h1 | ⟨_, _, _, _, _, hw, _, _⟩
  · exact h1
  · exfalso; have := hw.1; omega

/-- Every `alloc_slot(sc, req)` exit group at `sc < 48` has `stride < 2 ^ 31`. -/
theorem AllocSlotPostOk.stride_lt_2pow31
    (sc req : Nat) (st' : MallocngState) (gPos : Nat) (hg : gPos < st'.groups.length)
    (hsc : sc < 48) (hok : AllocSlotPostOk sc req st' gPos) :
    (st'.groups[gPos]'hg).stride < 2 ^ 31 := by
  rcases hok with ⟨hinv, _, hsc_g, _, _⟩ | ⟨st₁, m, ga, mp, hdr3, hw, rfl, rfl⟩
  · exact hinv.stride_lt_2pow31 _ (List.getElem_mem hg) (hsc_g ▸ hsc)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmp_lt⟩ := hw
    have hget : (insertRootMmapGroupState st₁ sc
        (mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3)).groups[st₁.groups.length]'hg =
        mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3 := by
      simp [insertRootMmapGroupState]
    rw [hget]
    dsimp only [mkRootMmapGroup, GroupDesc.stride]
    unfold groupStride
    split
    · split
      · omega
      · have := (sizeClassStride_bounds hsc).2; omega
    · omega

/-- Extract the free-slot witness and VA bound at `idx = ctz32Pure g.availMask` for `enframe`. -/
theorem AllocSlotPostOk.slot_free_props {sc req : Nat} {st' : MallocngState} {gPos : Nat}
    (_hsc48 : sc < 48)
    (hok : AllocSlotPostOk sc req st' gPos) :
    ∃ (hgPos : gPos < st'.groups.length),
      let g := st'.groups[gPos]'hgPos
      let idx := ctz32Pure g.availMask
      ∃ (hidx : idx < g.slots.length) (hdr3 : Option (BitVec 8 × BitVec 16)),
        g.slots[idx]'hidx = .free hdr3 ∧
        g.sc = sc ∧
        g.availMask ≠ 0#32 ∧
        req + 4 ≤ g.stride ∧
        g.groupAddr ≠ 0#64 ∧
        g.groupAddr.toNat % 16 = 0 ∧
        g.lastIdx < 32 ∧
        g.slots.length = g.lastIdx + 1 ∧
        idx ≤ g.lastIdx ∧
        ((g.lastIdx + 1) * g.stride ≤ 0xfffff ∨ g.lastIdx = 0) ∧
        g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ PURE_USER_VA_LIMIT := by
  rcases hok with ⟨hinv, hgPos, hsc_g, hmask_g, hfit_g⟩ |
    ⟨st₁, m, ga, mp, hdr3, hw, rfl, rfl⟩
  · refine ⟨hgPos, ?_⟩
    let g := st'.groups[gPos]'hgPos
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      g (List.getElem_mem hgPos)
    obtain ⟨_, _, _, w4, w5, w6, w7, _, _, _, _, w12, w13, _, w15, _, w17,
      w18, w19, _, _, _, _, w24⟩ := hgw
    have hp := popLowestBit32_props hmask_g w7 w6 w19 w18
    have hidx_last : ctz32Pure g.availMask ≤ g.lastIdx := hp.2.1
    have hidx_len : ctz32Pure g.availMask < g.slots.length := by rw [w17]; omega
    have hw_idx := w24 (ctz32Pure g.availMask) hidx_len
    have hbit_true : (((g.availMask ||| g.freedMask).getLsbD (ctz32Pure g.availMask)) ||
        decide (g.activeIdx < ctz32Pure g.availMask)) = true := by
      rw [BitVec.getLsbD_or, hp.2.2.2.1]; rfl
    have hfree : ∃ hdr, g.slots[ctz32Pure g.availMask]'hidx_len = .free hdr := by
      dsimp only at hw_idx
      cases hs : g.slots[ctz32Pure g.availMask]'hidx_len with
      | free hdr => exact ⟨hdr, rfl⟩
      | userAlloc _ _ _ => rw [hs, hbit_true] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
      | nestedGroup _ _ _ => rw [hs, hbit_true] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
    obtain ⟨hdr, hhdr⟩ := hfree
    have hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ PURE_USER_VA_LIMIT := by
      by_cases hmp : 0 < g.mapPages
      · have hm := w12 hmp; omega
      · have hm := w13 (by omega); omega
    exact ⟨hidx_len, hdr, hhdr, hsc_g, hmask_g, hfit_g, w4, w5, w6, w17, hp.2.1, w15, hva⟩
  · obtain ⟨_, hsc_lt, _, _, _, _, _, _, _, hga_nz, _, hga_pg, hga_va, hmp_pos, hfit_g, _, _⟩ := hw
    have hgPos : st₁.groups.length < (insertRootMmapGroupState st₁ sc
        (mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3)).groups.length := by
      simp [insertRootMmapGroupState]
    refine ⟨hgPos, ?_⟩
    have hget : (insertRootMmapGroupState st₁ sc
        (mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3)).groups[st₁.groups.length]'hgPos =
        mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3 := by
      simp [insertRootMmapGroupState]
    dsimp only
    rw [hget]
    have hctz0 : ctz32Pure (fullSlotMask32 0) = 0 :=
      (newGroupMask_props (Nat.le_refl 0) (by decide)).2.2.1
    have hmask_nz : fullSlotMask32 0 ≠ 0#32 := fullSlotMask32_ne_zero (by decide)
    have hidx0 : ctz32Pure (mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3).availMask <
        (mkRootMmapGroup st₁ m ga sc 0 0 mp hdr3).slots.length := by
      change ctz32Pure (fullSlotMask32 0) < 1
      rw [hctz0]; decide
    refine ⟨hidx0, hdr3, ?_, rfl, hmask_nz, ?_, hga_nz, ?_,
      by dsimp only [mkRootMmapGroup]; decide, rfl, ?_, Or.inr rfl, ?_⟩
    · change ([SlotStatus.free hdr3] : List SlotStatus)[ctz32Pure (fullSlotMask32 0)]'hidx0 = .free hdr3
      simp [hctz0]
    · simpa [mkRootMmapGroup, GroupDesc.stride] using hfit_g
    · dsimp only [mkRootMmapGroup]; omega
    · change ctz32Pure (fullSlotMask32 0) ≤ 0; rw [hctz0]; omega
    · dsimp only [mkRootMmapGroup, GroupDesc.stride]
      unfold groupStride
      have hb : ((0 == 0 && decide (0 < mp)) = true) := by simp [hmp_pos]
      simp only [hsc_lt, ↓reduceIte, hb]
      omega

/-- Unified user-allocation commit theorem covering both branches of `AllocSlotPostOk`. -/
theorem commitAllocSlotUserAlloc_inv {sc req off : Nat} {st' : MallocngState} {gPos : Nat}
    (hsc48 : sc < 48)
    (hok : AllocSlotPostOk sc req st' gPos)
    (hgPos : gPos < st'.groups.length)
    (hreq_lt : req < MMAP_THRESHOLD)
    (hoff_le : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride) :
    let g := st'.groups[gPos]'hgPos
    let idx := ctz32Pure g.availMask
    let g' : GroupDesc := { g with
      availMask := popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
    let st'' := commitUserAllocState st' gPos g'
    let info : BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := req
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages }
    MallocngStateInv st'' ∧
    st'.allocTable st'.nextAllocId = none ∧
    st''.allocTable = (fun k =>
      if k = st'.nextAllocId then some (encodeBlockInfo info) else st'.allocTable k) := by
  rcases hok with ⟨hinv, _, hsc_g, hmask_g, _⟩ |
    ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, hst'_eq, hgPos_eq⟩
  · have hsc_lt : (st'.groups[gPos]'hgPos).sc < 48 := by rw [hsc_g]; exact hsc48
    obtain ⟨_, _, _, hinv'', hnone, htbl⟩ :=
      commitUserAlloc_inv hinv hgPos hsc_lt hmask_g hreq_lt hoff_le hfit
    exact ⟨hinv'', hnone, htbl⟩
  · subst hst'_eq
    subst hgPos_eq
    obtain ⟨hsc28, _, hinv₁, hinit₁, hring₁, hmeta_nz, hmeta_carved, hmeta_not_free, hmeta_fresh,
      hgrp_nz, hgrp_min, hgrp_pg, hgrp_va, hmp_pos, _, hphys₁, hmp_lt⟩ := hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, _, h32⟩ := hinv₁
    let rawG := mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    have hget_raw : (insertRootMmapGroupState st₁ sc rawG).groups[st₁.groups.length]'hgPos = rawG := by
      simp [insertRootMmapGroupState]
    have hctz0 : ctz32Pure rawG.availMask = 0 :=
      (newGroupMask_props (Nat.le_refl 0) (by decide)).2.2.1
    have hpop0 : popLowestBit32 rawG.availMask = 0#32 :=
      show popLowestBit32 (fullSlotMask32 0) = 0#32 by decide
    have hfr0 : rawG.freedMask = 0#32 :=
      show (fullSlotMask32 0 &&& ~~~fullSlotMask32 0) = 0#32 by decide
    intro g idx g' st'' info
    have hg_eq : g = rawG := hget_raw
    have hidx_eq : idx = 0 := by dsimp only [idx]; rw [hg_eq]; exact hctz0
    have hnext_eq : (insertRootMmapGroupState st₁ sc rawG).nextAllocId = st₁.nextAllocId := rfl
    let newG : GroupDesc := { rawG with
      availMask := 0#32
      slots := [.userAlloc st₁.nextAllocId req off] }
    have hg'_eq : g' = newG := by
      dsimp only [g', newG]
      rw [hg_eq, hidx_eq, hpop0, hnext_eq]
      rfl
    have hgroups_eq : st''.groups = st₁.groups ++ [newG] := by
      dsimp only [st'', commitUserAllocState, insertRootMmapGroupState]
      rw [hg'_eq, List.set_append_right _ _ (Nat.le_refl _)]
      simp
    have hsc_len : sc < st₁.activeRings.length := by omega
    have hring_eq : st₁.activeRings[sc]'hsc_len = [] := by
      have hget? : st₁.activeRings[sc]? = some (st₁.activeRings[sc]'hsc_len) :=
        List.getElem?_eq_getElem hsc_len
      rw [hget?] at hring₁
      exact Option.some.inj hring₁
    have hstride_raw : newG.stride = mapPages * 4096 - 16 := by
      dsimp only [newG, rawG, mkRootMmapGroup, GroupDesc.stride]
      unfold groupStride
      simp [hsc48, hmp_pos]
    have hfit_new : 16 * off + req + 4 ≤ newG.stride := by
      have hfit' : 16 * off + req + 4 ≤ rawG.stride := by rw [← hget_raw]; exact hfit
      exact hfit'
    have hnew_wf : GroupWf st'' newG := by
      refine ⟨by simp [st'', commitUserAllocState, insertRootMmapGroupState, newG, rawG, mkRootMmapGroup],
        hmeta_nz, hmeta_carved, hgrp_nz, by dsimp only [newG, rawG, mkRootMmapGroup]; omega,
        by dsimp only [newG, rawG, mkRootMmapGroup]; decide,
        by dsimp only [newG, rawG, mkRootMmapGroup]; decide,
        rfl, Or.inl hsc48,
        fun hmm => False.elim (by dsimp only [newG, rawG, mkRootMmapGroup, MMAP_SC] at hmm; omega),
        ⟨fun _ => hmp_pos, fun _ => rfl⟩,
        fun _ => ⟨rfl, hgrp_min, hgrp_pg,
          by change 16 + (0 + 1) * newG.stride ≤ mapPages * 4096; rw [hstride_raw]; omega,
          hgrp_va⟩,
        fun hz => False.elim (by dsimp only [newG, rawG, mkRootMmapGroup] at hz; omega),
        fun _ hmasks => False.elim (by
          rcases hmasks with hav | hfr
          · exact hav rfl
          · exact hfr hfr0),
        Or.inr rfl,
        ⟨fun _ => by dsimp only [newG, rawG, mkRootMmapGroup]; omega,
         by dsimp only [newG, rawG, mkRootMmapGroup]; omega⟩,
        rfl,
        by change (0#32 &&& rawG.freedMask) = 0#32; rw [hfr0]; decide,
        by change (0#32 : BitVec 32).toNat < 2 ^ (0 + 1); decide,
        by change (0#32 : BitVec 32).toNat < 2 ^ (0 + 1); decide,
        by change rawG.freedMask.toNat < 2 ^ (0 + 1); rw [hfr0]; decide,
        fun idx0 hgt hle0 => False.elim (by dsimp only [newG, rawG, mkRootMmapGroup] at hgt hle0; omega),
        fun _ hact_lt => False.elim (by dsimp only [newG, rawG, mkRootMmapGroup] at hact_lt; omega),
        ?_⟩
      intro idx0 hidx0
      have hidx0_eq : idx0 = 0 := by simp [newG] at hidx0; omega
      subst hidx0_eq
      dsimp only [newG]
      rw [hfr0]
      refine ⟨rfl, ?_, hoff_le, hfit_new,
        fun hge => False.elim (by omega),
        fun h63 => False.elim (by dsimp only [rawG, mkRootMmapGroup, MMAP_SC] at h63; omega)⟩
      simp [st'', commitUserAllocState, insertRootMmapGroupState]
    have h27'' : ∀ g2 ∈ st''.groups, GroupWf st'' g2 := by
      intro g2 hg2
      rw [hgroups_eq, List.mem_append, List.mem_singleton] at hg2
      rcases hg2 with hg2_old | rfl
      · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22, u23, u24⟩ := h27 g2 hg2_old
        refine ⟨by simp [st'', commitUserAllocState, insertRootMmapGroupState]; omega,
          u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22, ?_, ?_⟩
        · intro hsc_old hact_old gx hgx_mem hgx_sc hgx_act
          rw [hgroups_eq, List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_old | rfl
          · exact u23 hsc_old hact_old gx hgx_old hgx_sc hgx_act
          · dsimp only [newG, rawG, mkRootMmapGroup] at hgx_act; omega
        · intro j hj
          have uj := u24 j hj
          dsimp only at uj ⊢
          cases hsl : g2.slots[j]'hj with
          | free _ => rw [hsl] at uj; exact uj
          | userAlloc aid0 req0 off0 =>
            rw [hsl] at uj
            exact ⟨uj.1, by simp [st'', commitUserAllocState, insertRootMmapGroupState]; omega,
              uj.2.2.1, uj.2.2.2.1, uj.2.2.2.2.1, uj.2.2.2.2.2⟩
          | nestedGroup cgid0 preq0 off0 =>
            rw [hsl] at uj
            obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg_rest⟩ := uj
            exact ⟨hb0, hsc0, hoff0, hfit0, cg,
              by rw [hgroups_eq]; exact List.mem_append_left [newG] hcg_mem, hcg_rest⟩
      · exact hnew_wf
    have hall_gid_lt : ∀ g0 ∈ st₁.groups, g0.groupId < newG.groupId :=
      fun g0 hg0 => (h27 g0 hg0).1
    have hinv'' : MallocngStateInv st'' := by
      refine ⟨h1, h2, h3, h4, h5, h6, h7,
        by simp [st'', commitUserAllocState, insertRootMmapGroupState, h8],
        fun hz => False.elim (by simp [st'', commitUserAllocState, insertRootMmapGroupState, hinit₁] at hz),
        h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, ?_, ?_, ?_, h27'', ?_, ?_, ?_, ?_,
        ⟨h32.1,
          fun g2 hg2 hsc0 => by
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hg2
            rcases hg2 with hg2_old | rfl
            · exact h32.2.1 g2 hg2_old hsc0
            · rfl,
          fun g2 hg2 h48 hl0 hmp0 => by
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hg2
            rcases hg2 with hg2_old | rfl
            · exact h32.2.2.1 g2 hg2_old h48 hl0 hmp0
            · exact Or.inl hsc28,
          fun g2 hg2 h48 => by
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hg2
            rcases hg2 with hg2_old | rfl
            · exact h32.2.2.2 g2 hg2_old h48
            · rw [hstride_raw]; omega⟩⟩
      · rw [hgroups_eq, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨h24, by simp, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rw [List.mem_singleton] at hy
        rw [List.mem_map] at hx
        obtain ⟨g0, hg0, rfl⟩ := hx
        have hlt := hall_gid_lt g0 hg0
        omega
      · rw [hgroups_eq, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨h25, by simp, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rw [List.mem_singleton] at hy; subst hy
        exact hmeta_fresh hx
      · intro m hm hmem
        rw [hgroups_eq, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h_old | rfl
        · exact h26 m hm h_old
        · exact hmeta_not_free hm
      · intro cg hcg pid pidx hp
        rw [hgroups_eq, List.mem_append, List.mem_singleton] at hcg
        rcases hcg with hcg_old | rfl
        · obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩ := h28 cg hcg_old pid pidx hp
          exact ⟨pg, by rw [hgroups_eq]; exact List.mem_append_left [newG] hpg_mem,
            hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩
        · simp [newG, rawG, mkRootMmapGroup] at hp
      · intro sc0 hsc0
        have hsc0_st : sc0 < st₁.activeRings.length := by
          simpa [st'', commitUserAllocState, insertRootMmapGroupState] using hsc0
        by_cases hsc_eq : sc0 = sc
        · subst hsc_eq
          have hr_set : st''.activeRings[sc0]'hsc0 = [newG.groupId] := by
            simp [st'', commitUserAllocState, insertRootMmapGroupState, newG, rawG]
          dsimp only
          rw [hr_set]
          refine ⟨by simp, ?_, by simp, ?_⟩
          · intro gid hgid
            rw [List.mem_singleton] at hgid; subst hgid
            exact ⟨newG, by rw [hgroups_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩
          · intro i hi gx hgx_mem hgx_id
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hgx_mem
            rcases hgx_mem with hgx_old | rfl
            · exfalso
              have hlt := hall_gid_lt gx hgx_old
              simp only [List.getElem_cons_zero] at hgx_id
              omega
            · let rAddrs' := List.map (fun gid => match st''.groups.find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64) [newG.groupId]
              change newG.prevMeta = ringPrev rAddrs' 0 ∧ newG.nextMeta = ringNext rAddrs' 0
              have hf_new : st''.groups.find? (fun x => x.groupId == newG.groupId) = some newG := by
                rw [hgroups_eq]; exact find_append_new hall_gid_lt
              have hr_eq : rAddrs' = [metaAddr] := by
                dsimp only [rAddrs', List.map]
                rw [hf_new]
                rfl
              rw [hr_eq]
              simp [ringPrev, ringNext, newG, rawG, mkRootMmapGroup]
        · have hr_ne : st''.activeRings[sc0]'hsc0 = st₁.activeRings[sc0]'hsc0_st := by
            simp [st'', commitUserAllocState, insertRootMmapGroupState, List.getElem_set_ne (Ne.symm hsc_eq)]
          have hr0 := h29 sc0 hsc0_st
          dsimp only at hr0 ⊢
          rw [hr_ne]
          refine ⟨hr0.1, ?_, ?_, ?_⟩
          · intro gid hgid
            obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
            exact ⟨gx, by rw [hgroups_eq]; exact List.mem_append_left [newG] hgx_mem, hgx_id, hgx_sc⟩
          · intro gid hgid gx hgx_mem hgx_id
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hgx_mem
            rcases hgx_mem with hgx_old | rfl
            · exact hr0.2.2.1 gid hgid gx hgx_old hgx_id
            · obtain ⟨g0, hg0_mem, hg0_id, _⟩ := hr0.2.1 gid (List.mem_of_mem_drop hgid)
              have hlt := hall_gid_lt g0 hg0_mem
              omega
          · intro i hi gx hgx_mem hgx_id
            rw [hgroups_eq, List.mem_append, List.mem_singleton] at hgx_mem
            rcases hgx_mem with hgx_old | rfl
            · have hlinks := hr0.2.2.2 i hi gx hgx_old hgx_id
              have hmap_eq :
                  List.map (fun gid => match (st₁.groups ++ [newG]).find? (fun x => x.groupId == gid) with
                    | some x => x.metaAddr | none => 0#64) (st₁.activeRings[sc0]'hsc0_st) =
                  List.map (fun gid => match st₁.groups.find? (fun x => x.groupId == gid) with
                    | some x => x.metaAddr | none => 0#64) (st₁.activeRings[sc0]'hsc0_st) := by
                apply List.map_congr_left
                intro gid hgid
                obtain ⟨g0, hg0_mem, rfl, _⟩ := hr0.2.1 gid hgid
                rw [find_append_of_lt hall_gid_lt (hall_gid_lt g0 hg0_mem)]
              let rAddrs' := List.map (fun gid => match st''.groups.find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64) (st₁.activeRings[sc0]'hsc0_st)
              change gx.prevMeta = ringPrev rAddrs' i ∧ gx.nextMeta = ringNext rAddrs' i
              dsimp only [rAddrs']
              rw [hgroups_eq, hmap_eq]
              exact hlinks
            · obtain ⟨g0, hg0_mem, hg0_id, _⟩ :=
                hr0.2.1 ((st₁.activeRings[sc0]'hsc0_st)[i]'hi) (List.getElem_mem hi)
              have hlt := hall_gid_lt g0 hg0_mem
              have heq_id : g0.groupId = newG.groupId := hg0_id.trans hgx_id.symm
              omega
      · refine ⟨?_, ?_⟩
        · rw [hgroups_eq, List.flatMap_append, List.flatMap_singleton]
          have hnew_ids : userAllocIds newG = [st₁.nextAllocId] := rfl
          rw [hnew_ids, List.nodup_append]
          refine ⟨h30.1, by simp, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rw [List.mem_singleton] at hy; subst hy
          rw [List.mem_flatMap] at hx
          obtain ⟨g0, hg0_mem, hx_in⟩ := hx
          have hlt := userAllocIds_lt_nextAllocId (h27 g0 hg0_mem) hx_in
          omega
        · intro gx hgx_mem hunq_gx
          rw [hgroups_eq, List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_old | rfl
          · apply h30.2 gx hgx_old
            rcases hunq_gx with hge | hnot_in
            · exact Or.inl hge
            · right
              intro hlt_st
              have hlt_st'' : gx.sc < st''.activeRings.length := by
                simpa [st'', commitUserAllocState, insertRootMmapGroupState] using hlt_st
              by_cases hsc_gx : gx.sc = sc
              · subst hsc_gx; rw [hring_eq]; simp
              · have hr_ne : st''.activeRings[gx.sc]'hlt_st'' = st₁.activeRings[gx.sc]'hlt_st := by
                  simp [st'', commitUserAllocState, insertRootMmapGroupState, List.getElem_set_ne (Ne.symm hsc_gx)]
                rw [← hr_ne]
                exact hnot_in hlt_st''
          · exfalso
            rcases hunq_gx with hge | hnot_in
            · dsimp only [newG, rawG, mkRootMmapGroup] at hge; omega
            · have hlt_new : newG.sc < st''.activeRings.length := by
                simp [st'', commitUserAllocState, insertRootMmapGroupState, newG, rawG, mkRootMmapGroup, h8, hsc48]
              have hin_new : newG.groupId ∈ st''.activeRings[newG.sc]'hlt_new := by
                simp [st'', commitUserAllocState, insertRootMmapGroupState, newG, rawG, mkRootMmapGroup]
              exact hnot_in hlt_new hin_new
      · rw [hgroups_eq, List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
        dsimp only [st'', commitUserAllocState, insertRootMmapGroupState, newG, rawG, mkRootMmapGroup, GroupDesc.physBytes]
        omega
    -- Now prove `st'.allocTable st'.nextAllocId = none` and `st''.allocTable` update:
    have hraw_miss : ∀ aid, groupAllocHit rawG aid = none := by
      intro aid
      unfold groupAllocHit
      exact zipIdx_findSome_replicate_none _ 1 0 (SlotStatus.free hdr3) (fun _ => rfl)
    have hnone_old : (insertRootMmapGroupState st₁ sc rawG).allocTable st₁.nextAllocId = none := by
      unfold MallocngState.allocTable
      dsimp only [insertRootMmapGroupState]
      rw [List.findSome?_append]
      have hnone₁ : st₁.groups.findSome? (groupAllocHit · st₁.nextAllocId) = none := by
        rw [List.findSome?_eq_none_iff]
        intro g0 hg0
        exact groupAllocHit_none_of_ge (h27 g0 hg0) (Nat.le_refl _)
      simp [hnone₁, hraw_miss]
    refine ⟨hinv'', hnone_old, ?_⟩
    funext k
    change st''.allocTable k =
      if k = st₁.nextAllocId then some (encodeBlockInfo info)
      else (insertRootMmapGroupState st₁ sc rawG).allocTable k
    by_cases hk : k = st₁.nextAllocId
    · subst hk
      simp only [↓reduceIte]
      unfold MallocngState.allocTable
      rw [hgroups_eq, List.findSome?_append]
      have hnone₁ : st₁.groups.findSome? (groupAllocHit · st₁.nextAllocId) = none := by
        rw [List.findSome?_eq_none_iff]
        intro g0 hg0
        exact groupAllocHit_none_of_ge (h27 g0 hg0) (Nat.le_refl _)
      have hhit_new : groupAllocHit newG st₁.nextAllocId = some (encodeBlockInfo info) := by
        unfold groupAllocHit
        simp [newG, info, hg_eq, hidx_eq, GroupDesc.slotAddr, GroupDesc.stride, rawG]
      simp [hnone₁, hhit_new]
    · simp only [hk, ↓reduceIte]
      unfold MallocngState.allocTable
      rw [hgroups_eq, List.findSome?_append]
      dsimp only [st'', commitUserAllocState, insertRootMmapGroupState]
      rw [List.findSome?_append]
      have hmiss_new : groupAllocHit newG k = none := by
        unfold groupAllocHit
        simp [newG, Ne.symm hk]
      have hlt_iff : (k < st₁.nextAllocId + 1) ↔ (k < st₁.nextAllocId) := by omega
      cases st₁.groups.findSome? (groupAllocHit · k) with
      | some v => simp
      | none =>
        by_cases hklt : k < st₁.nextAllocId <;>
          simp [hmiss_new, hraw_miss, hlt_iff, hklt]

end VerifiedLibraries.Mallocng.Pure
end
