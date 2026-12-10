/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.TablePoolStep
public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Free
public import VerifiedLibraries.Mallocng.Proofs.Realloc

/-!
# Multi-Resize `SwissTable` Allocator Pool & Staged Startup (`VerifiedLibraries.Mallocng.Proofs.TablePool`)

Assembles the allocator-side staged-startup (`PoolInitHeap`, `PoolInitHeapCore`), multi-resize
`SwissTable` pool (`TablePool`, `TablePoolCore`), one-shot `Stdout` borrow (`TableStdoutBorrow`),
and mode-indexed `MallocngIface` (`mkPoolMallocngIface`) over `TablePoolBase` and `TablePoolStep`.

Zero `RustStd` imports.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Ghost Mode Tag & Fractional Token Helpers -/

/-- Ghost mode tag coordinating `PoolModeHeapCore` with `PoolInitHeapCore`, `TablePoolCore`,
    and `TableStdoutBorrow`. -/
inductive ModeTag where
  | plain
  | borrow (e0 gidLo bStart nb lu lt : Nat)
  deriving DecidableEq, Repr

/-- Prefix-free unary byte encoding of `n : Nat` (`n` copies of `1#8` terminated by `0#8`). -/
def encNat (n : Nat) : List (BitVec 8) :=
  List.replicate n 1#8 ++ [0#8]

theorem encNat_append_inj :
    ∀ {m n : Nat} {xs ys : List (BitVec 8)},
      encNat m ++ xs = encNat n ++ ys → m = n ∧ xs = ys
  | 0, 0, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.nil_append, List.singleton_append,
      List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | 0, n + 1, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.replicate_succ, List.nil_append,
      List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | m + 1, 0, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.replicate_succ, List.nil_append,
      List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | m + 1, n + 1, xs, ys, h => by
    simp only [encNat, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨hm, hxs⟩ := encNat_append_inj h.2
    exact ⟨congrArg Nat.succ hm, hxs⟩

/-- Injective `List (BitVec 8)` encoding of `ModeTag` for `ghostDfracBytes`. -/
def ModeTag.encode : ModeTag → List (BitVec 8)
  | .plain => [0#8]
  | .borrow e0 gidLo bStart nb lu lt =>
    1#8 :: (encNat e0 ++ (encNat gidLo ++ (encNat bStart ++ (encNat nb ++ (encNat lu ++ (encNat lt ++ []))))))

theorem ModeTag.encode_injective {t1 t2 : ModeTag} (h : t1.encode = t2.encode) : t1 = t2 := by
  cases t1 with
  | plain =>
    cases t2 with
    | plain => rfl
    | borrow _ _ _ _ _ _ =>
      simp only [ModeTag.encode, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | borrow e0 g0 b0 n0 u0 l0 =>
    cases t2 with
    | plain =>
      simp only [ModeTag.encode, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | borrow e1 g1 b1 n1 u1 l1 =>
      injection h with _ h
      obtain ⟨he, h⟩ := encNat_append_inj h
      obtain ⟨hg, h⟩ := encNat_append_inj h
      obtain ⟨hb, h⟩ := encNat_append_inj h
      obtain ⟨hn, h⟩ := encNat_append_inj h
      obtain ⟨hu, h⟩ := encNat_append_inj h
      obtain ⟨hl, _⟩ := encNat_append_inj h
      subst he hg hb hn hu hl
      rfl

theorem ghostDfracBytes_full_eq_halves (γ : GName) (bs : List (BitVec 8)) :
    ghostDfracBytes γ .full bs =
      (ghostDfracBytes γ (.own Qp.half) bs ∗ ghostDfracBytes γ (.own Qp.half) bs) := by
  have hf : (Dfrac.full : Dfrac) = Dfrac.own (Qp.half + Qp.half) :=
    congrArg Dfrac.own Qp.full_eq_half_add_half
  rw [hf, ghostDfracBytes_split_own]

/-! ## 2. Pure State Predicates (`InitHeapPred`, `PoolStatePred`, `BorrowPred`) & Transitions -/

/-- Startup physical-extra surplus accumulated per live allocation (`344,064 + initSurplus e = poolReserve e`). -/
def initSurplus (n : Nat) : Nat :=
  if n == 0 then 0 else 12288 + 16384 * (n - 1)

theorem poolReserve_eq_add_initSurplus (e : Nat) :
    344064 + initSurplus e = poolReserve e := by
  unfold initSurplus poolReserve
  cases e <;> simp <;> omega

private theorem mallocPhysCost_ge_131120 {req : Nat} (h1 : 1 ≤ req) :
    131120 ≤ Pure.mallocPhysCost req := by
  unfold Pure.mallocPhysCost
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_min.mpr ⟨by decide, by omega⟩
  · simp only [hlt, ↓reduceIte]
    unfold Pure.MMAP_THRESHOLD at hlt
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

private theorem mallocSlotsCost_ge_12 (req : Nat) :
    12 ≤ Pure.mallocSlotsCost req := by
  unfold Pure.mallocSlotsCost
  split <;> omega

private theorem isPoolSmall_at_bEnd_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart bEnd : Nat}
    (hb : st.nextGroupId ≤ bEnd) {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    isPoolSmall gidLo bStart bEnd g =
      (decide (0 < g.mapPages ∧ g.sc ≤ 36) && decide (gidLo ≤ g.groupId ∧ g.groupId < bStart)) := by
  have hlt : g.groupId < st.nextGroupId := (inv_groups_wf hinv g hg).1
  unfold isPoolSmall isPoolGid
  have hfalse : ¬ bEnd ≤ g.groupId := by omega
  simp [hfalse]

private theorem smallSpent_self_nextGroupId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    smallSpent st.nextGroupId st.nextGroupId st.nextGroupId st = 0 := by
  unfold smallSpent
  have hnil : st.groups.filter (isPoolSmall st.nextGroupId st.nextGroupId st.nextGroupId) = [] := by
    refine List.filter_eq_nil_iff.mpr fun g hg => ?_
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg]
    simp
  rw [hnil]; rfl

private theorem poolCountsOk_self_nextGroupId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    PoolCountsOk st.nextGroupId st.nextGroupId st.nextGroupId st := by
  intro r _hr
  have hnil : st.groups.filter
      (fun g => isPoolSmall st.nextGroupId st.nextGroupId st.nextGroupId g && (g.sc == r)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun g hg => ?_
    rw [Bool.and_eq_true]
    rintro ⟨hps, _⟩
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg] at hps
    simp at hps; omega
  rw [hnil]; simp

private theorem metaSupply_nonempty_of_counts {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hma1 : 1 ≤ st.metaAreas.length)
    (hsl5 : Pure.slottedUserAllocCount st ≤ 5)
    (hmm26 : Pure.mmap63UserAllocCount st ≤ 26) :
    st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount := by
  have h7 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hcw.1 hsl5 hmm26).2.2.2 hma1
  cases hf : st.freeMetaRing with
  | nil =>
    rw [hf] at h7; simp at h7; exact Or.inr (by omega)
  | cons _ _ => exact Or.inl (by simp)

private theorem slot_req_lt_mmap_of_sc48 {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gPos idx allocId req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48) :
    req < Pure.MMAP_THRESHOLD := by
  apply Classical.byContradiction
  intro hge
  have hgw := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hw := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hw
  have h63 := hw.2.2.2.2.1 (Nat.le_of_not_lt hge)
  unfold Pure.MMAP_SC at h63; omega

private theorem inPlaceResizeState_zero_eq {st : Pure.MallocngState}
    {gPos idx allocId off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId 0 off) :
    Pure.inPlaceResizeState st gPos idx allocId 0 off = st := by
  unfold Pure.inPlaceResizeState
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only
  have hset_sl : (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId 0 off) =
      (st.groups[gPos]'hgPos).slots := by
    rw [← hsl, List.set_getElem_self]
  have hset_g : { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId 0 off) } =
      st.groups[gPos]'hgPos := by
    rw [hset_sl]
  rw [hset_g, List.set_getElem_self]

/-! ### `InitHeapPred` & Transitions -/

/-- Pure state predicate for startup stage `k` (`PoolInitHeap k pa sa`). -/
def InitHeapPred (k : Nat) : HeapStatePred :=
  fun st _pa pe _sa _se =>
    CommonStructWf st ∧
    Pure.totalUserAllocCount st ≤ k ∧
    (1 ≤ k → 1 ≤ st.metaAreas.length) ∧
    initSurplus (Pure.totalUserAllocCount st) + swissSurplus st ≤ pe

theorem initHeapPred_shiftMono (k : Nat) : (InitHeapPred k).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun _ _ ⟨hcw, htot, hma, hsurp⟩ =>
    ⟨hcw, htot, hma, by omega⟩

theorem initHeapPred_zero_empty (brk0 : BitVec 64) (pa sa : Nat) :
    InitHeapPred 0 (Pure.MallocngState.empty brk0) pa 0 sa 0 := by
  refine ⟨commonStructWf_empty brk0, ?_, fun h => by omega, ?_⟩
  · simp [Pure.totalUserAllocCount, Pure.slottedUserAllocCount, Pure.mmap63UserAllocCount,
      Pure.MallocngState.empty]
  · simp [Pure.totalUserAllocCount, Pure.slottedUserAllocCount, Pure.mmap63UserAllocCount,
      swissSurplus, initSurplus, Pure.MallocngState.empty]

theorem initHeapPred_step_slotted {k pa pe sa se req physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hk5 : k ≤ 5) (hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred k st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    InitHeapPred (k + 1) st'' (pa - Pure.mallocPhysCost req)
      (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req)
      (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨hcw, htot, _, hsurp⟩ := hP
  obtain ⟨hcw'', hma1, hsl'', hmm'', _, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, _, _, _, _, _, _⟩ := SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have husage : ∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8 :=
    fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1
      (by unfold Pure.totalUserAllocCount at htot; omega) hc hall0
  have hstd : (pa + pe) - smallUsagePhysCap sc req ≤ physRem :=
    hextra.2.2.2.2.2.2.2.2.1 husage
  have hcap_le := smallUsagePhysCap_add_surplus_le_mallocPhysCost hreq1 hlt hsc48 hch
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ maxReqSwissSurplus sc req := by
    simpa [hg_sc] using reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req
  have his_step : initSurplus (Pure.totalUserAllocCount st + 1) ≤
      initSurplus (Pure.totalUserAllocCount st) + 16384 := by
    have hn : ∀ n : Nat, initSurplus (n + 1) ≤ initSurplus n + 16384 := by
      intro n
      cases n with
      | zero => decide
      | succ m =>
        have hne1 : (m + 2 == 0) = false := rfl
        have hne2 : (m + 1 == 0) = false := rfl
        simp only [initSurplus, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        omega
    exact hn _
  refine ⟨hcw'', by omega, fun _ => hma1, ?_⟩
  rw [htot'']; omega

theorem initHeapPred_step_mmap {k pa pe sa se req physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hk5 : k ≤ 5) (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred k st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    InitHeapPred (k + 1) st' (pa - Pure.mallocPhysCost req)
      (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req)
      (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨hcw, htot, hma_k, hsurp⟩ := hP
  obtain ⟨hcw', hma1, hsl', hmm', _, hsurp', _, _, _, _⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hcost_eq : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  refine ⟨hcw', by omega, fun _ => hma1, ?_⟩
  rw [htot', hsurp']
  by_cases ht0 : Pure.totalUserAllocCount st = 0
  · rw [ht0] at hsurp ⊢
    change initSurplus 1 + swissSurplus st ≤ _
    have hi1 : initSurplus 1 = 12288 := rfl
    have hi0 : initSurplus 0 = 0 := rfl
    rw [hi0] at hsurp; rw [hi1]
    rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hlo, _⟩ <;> omega
  · have hk1 : 1 ≤ k := by omega
    have hsupply := metaSupply_nonempty_of_counts hinv hcw (hma_k hk1)
      (by unfold Pure.totalUserAllocCount at htot; omega)
      (by unfold Pure.totalUserAllocCount at htot; omega)
    rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, _⟩ | ⟨_, hfr0, hav0, _⟩
    · have his_step : initSurplus (Pure.totalUserAllocCount st + 1) =
          initSurplus (Pure.totalUserAllocCount st) + 16384 := by
        unfold initSurplus; cases h : Pure.totalUserAllocCount st <;> simp_all <;> omega
      omega
    · exfalso; rcases hsupply with hne | hpos
      · exact hne hfr0
      · omega

theorem initHeapPred_free_3_to_2 {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 3 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    InitHeapPred 2 st' (pa + Pure.freePhysRefund req)
      (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hcw, htot, hma, hsurp⟩ := hP
  have hcs := FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  obtain ⟨hcw', hma_eq, hng_eq, _, _, _, htot_dec, _, _, _, hsp_ref⟩ := hcs
  have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
  have hb := (hsp_ref st.nextGroupId st.nextGroupId st.nextGroupId).2.1
  rw [smallSpent_self_nextGroupId hinv, ← hng_eq, smallSpent_self_nextGroupId hpost.inv] at hb
  have his_mono : initSurplus (Pure.totalUserAllocCount st') ≤
      initSurplus (Pure.totalUserAllocCount st) := by
    have hn : ∀ n : Nat, initSurplus n ≤ initSurplus (n + 1) := by
      intro n; unfold initSurplus; cases n <;> simp <;> omega
    simpa [← htot_dec] using hn (Pure.totalUserAllocCount st')
  exact ⟨hcw', by omega, fun _ => by have := hma (by decide); omega, by omega⟩

theorem initHeapPred_inplace {pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    InitHeapPred 2 (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  by_cases hnew1 : 1 ≤ newReq
  · obtain ⟨hcw, htot, hma, hsurp⟩ := hP
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    obtain ⟨hcw', hma_eq, _, hsl_eq, hmm_eq, _, _, _, _, hsurp_le⟩ :=
      inPlaceResizeState_common_and_surplus hinv hcw hgPos hidx hsl hsc48 hle hnew1 hnew_lt
    have hold_lt := slot_req_lt_mmap_of_sc48 hinv hgPos hidx hsl hsc48
    have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
    have hrc : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have htot_eq : Pure.totalUserAllocCount (Pure.inPlaceResizeState st gPos idx allocId newReq off) =
        Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
    refine ⟨hcw', by omega, fun h => by have := hma h; omega, ?_⟩
    rw [htot_eq, href0, Nat.add_zero, Nat.sub_sub_self hphys, hrc] at *; omega
  · have hz_new : newReq = 0 := by omega
    have hz_old : oldReq = 0 := by omega
    subst hz_new; subst hz_old
    rw [inPlaceResizeState_zero_eq hgPos hidx hsl]
    obtain ⟨hcw, htot, hma, hsurp⟩ := hP
    exact ⟨hcw, htot, hma, by omega⟩

theorem initHeapPred_mremap {pa pe sa se allocId oldReq newReq gPos off newPages : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    InitHeapPred 2 (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe sa se := by
  obtain ⟨hcw, htot, hma, hsurp⟩ := hP
  have hmp_pos : 0 < newPages := by
    unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.MMAP_THRESHOLD at *
    omega
  obtain ⟨hcw', hma_eq, _, hsl_eq, hmm_eq, _, hsurp_eq, _, _, _⟩ :=
    mremapResizeState_common_and_surplus (newBase := newBase) (off := off)
      hinv hcw hgPos hidx0 hsl0 hsc63 hmp_pos hthr
  have htot_eq : Pure.totalUserAllocCount
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off) =
      Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
  exact ⟨hcw', by omega, fun h => by have := hma h; omega, by rw [htot_eq, hsurp_eq]; exact hsurp⟩

/-! ### `PoolStatePred` & Transitions -/

/-- Pure state predicate for `TablePoolCore nb lu lt sc`. -/
def PoolStatePred (nb lu lt : Nat) (sc : Bool) : HeapStatePred :=
  fun st pa pe sa se =>
    pa = 0 ∧ sa = 0 ∧
    CommonStructWf st ∧
    1 ≤ st.metaAreas.length ∧
    lt ≤ 2 ∧
    ∃ (e gidLo bStart bEnd : Nat),
      e ≤ 3 ∧
      (sc = true → e ≤ 2 ∧ bStart = gidLo ∧ bEnd = gidLo) ∧
      gidLo ≤ bStart ∧ bStart ≤ bEnd ∧ bEnd ≤ st.nextGroupId ∧
      Pure.totalUserAllocCount st ≤ e + lt ∧
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) ∧
      PoolCountsOk gidLo bStart bEnd st ∧
      (if sc then 1000 else 500) ≤ 2 * mappedGroupCount st + se ∧
      180224 * sc.toNat + (nb - lu) + poolReserve e + swissSurplus st ≤
        pe + smallSpent gidLo bStart bEnd st

theorem poolStatePred_mono {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb)
    {st : Pure.MallocngState} {pa pe sa se : Nat}
    (h : PoolStatePred nb lu lt sc st pa pe sa se) :
    PoolStatePred nb' lu lt sc st pa pe sa se := by
  obtain ⟨rfl, rfl, hcw, hma, hlt2, e, gidLo, bStart, bEnd, he3, hsc, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := h
  exact ⟨rfl, rfl, hcw, hma, hlt2, e, gidLo, bStart, bEnd, he3, hsc, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, by omega⟩

theorem poolStatePred_of_initHeap2 {nb pe se : Nat} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st (Pure.HASHBROWN_POOL_OVERHEAD + nb) pe 2048 se) :
    PoolStatePred nb 0 0 true st 0 (Pure.HASHBROWN_POOL_OVERHEAD + nb + pe) 0 (2048 + se) := by
  obtain ⟨hcw, htot2, hma, hsurp⟩ := hP
  have hma1 : 1 ≤ st.metaAreas.length := hma (by decide)
  let e := Pure.totalUserAllocCount st
  let gid := st.nextGroupId
  have hres := poolReserve_eq_add_initSurplus e
  have hovh : Pure.HASHBROWN_POOL_OVERHEAD = 524288 := rfl
  refine ⟨rfl, rfl, hcw, hma1, by decide, e, gid, gid, gid, by omega,
    fun _ => ⟨htot2, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    by omega, ?_, poolCountsOk_self_nextGroupId hinv, by simp; omega, ?_⟩
  · intro g hg hps
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg] at hps
    simp at hps; omega
  · rw [smallSpent_self_nextGroupId hinv]
    simp only [Bool.toNat_true, Nat.mul_one, Nat.sub_zero, Nat.add_zero]
    dsimp only [e] at hres ⊢; omega

theorem poolStatePred_to_plain_budgets {nb pe se : Nat} {sc : Bool} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb 0 0 sc st 0 pe 0 se) :
    nb ≤ pe ∧ 64 ≤ se := by
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsp := (smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl hwf hcnt).1
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by unfold Pure.totalUserAllocCount at htot; omega)
    (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases sc <;> simp at hse <;> omega
  exact ⟨by omega, by omega⟩

private theorem swissSlotted_stride_vs_page {req sc : Nat}
    (hswiss : Pure.IsSwissTableReq req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hch : SlottedSizeClassChoice req sc) :
    (39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
      Arm64.pageAlignUp (req + 20) ≤ Pure.tableAllocCost req) ∨
    (((Pure.isSwissSmallChainSc sc = true ∧ (24 ≤ sc → Pure.isSwissRetainedRootSc sc = true ∧ sc ≤ 36)) ∨
        (sc = 32 ∨ sc = 36)) ∧
      Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20)) := by
  rcases Pure.isSwissTableReq_lt_mmap_cases hswiss hlt with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, hev, _, _⟩
    · right; decide
    · exfalso; revert hev; decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · right; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · right; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · left; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · left; decide
    · exfalso; revert h32; decide

theorem poolStatePred_malloc_slotted_pre {nb lu lt : Nat} {scFlag : Bool}
    {st : Pure.MallocngState} {pe se req sc : Nat}
    (hpre_req : Pure.IsSwissTableReq req ∧ lt < 2 ∧ lu + Pure.tableAllocCost req ≤ nb)
    (hlt : req < Pure.MMAP_THRESHOLD)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hch : SlottedSizeClassChoice req sc) :
    AllocSlotFastSmallPre sc req st pe se := by
  obtain ⟨hswiss, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl_e1 : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases scFlag <;> simp at hse <;> omega
  have hse2 : 2 ≤ se := by omega
  have h7 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)).2.2.2 hma1
  have hdepth7 : Pure.allocSlotMaxDepth sc + 1 ≤ 7 := by
    have hsc48 : sc < 48 := by
      have hs := Pure.sizeToClass_lt_48 hlt
      rcases hch with rfl | ⟨h32, _, _, rfl⟩ <;> omega
    exact (by decide : ∀ s : Fin 48, Pure.allocSlotMaxDepth s.val + 1 ≤ 7) ⟨sc, hsc48⟩
  have ⟨hsp_base, hsp_tight⟩ := smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl_e1 hwf hcnt
  refine ⟨fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1 (by omega) hc hall0,
    by omega, ?_⟩
  rcases swissSlotted_stride_vs_page hswiss hlt hch with
    ⟨h39, h1, hpg_lt, hpg_cost⟩ | ⟨hcls, hstr_le⟩
  · exact Or.inl ⟨h39, h1, hpg_lt, by omega, hse2⟩
  · refine Or.inr (Or.inl ⟨?_, hstr_le, hse2⟩)
    rcases hcls with ⟨hchain, hge24⟩ | h32_36
    · refine Or.inl ⟨hchain, fun hall0 => ?_⟩
      by_cases h23 : sc ≤ 23
      · simp only [h23, ↓reduceIte]; omega
      · simp only [h23, ↓reduceIte]
        obtain ⟨hret, hle36⟩ := hge24 (by omega)
        have ht := hsp_tight sc hle36 hret hall0
        omega
    · refine Or.inr ⟨h32_36, fun hall0 => ?_⟩
      rcases h32_36 with rfl | rfl
      · have ht := hsp_tight 32 (by decide) (by decide) hall0; omega
      · have ht := hsp_tight 36 (by decide) (by decide) hall0; omega

private theorem filter_length_set_congr {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (hp : p v = p (xs[i]'hi)) :
    ((xs.set i v).filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp only [List.set_cons_zero, List.filter_cons, hp]
      cases p x <;> simp
    | succ k =>
      simp only [List.set_cons_succ, List.filter_cons]
      cases p x <;> simp [ih (Nat.lt_of_succ_lt_succ hi) hp]

private theorem mapped_and_small_eq_of_zero_new_mmap
    {st st' : Pure.MallocngState} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st')
    (hzero : ∀ g' ∈ st'.groups, 0 < g'.mapPages → ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) :
    mappedGroupCount st' = mappedGroupCount st ∧
    smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st ∧
    ((∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      ∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g') ∧
    (PoolCountsOk gidLo bStart bEnd st → PoolCountsOk gidLo bStart bEnd st') := by
  have hmatch_bwd : ∀ g' ∈ st'.groups, 0 < g'.mapPages →
      ∃ g0 ∈ st.groups, g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧
        g'.lastIdx = g0.lastIdx ∧ g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hmp
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr, _⟩ | ⟨hge_ng, _⟩
    · exact ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩
    · obtain ⟨g0, hg0, hid⟩ := hzero g' hg' hmp
      have hlt_ng := (inv_groups_wf hinv g0 hg0).1
      omega
  have hmc_le1 : mappedGroupCount st' ≤ mappedGroupCount st :=
    nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hp => by
      obtain ⟨g0, hg0, hid, _, _, hmp, _⟩ := hmatch_bwd g' hg' (by simpa using hp)
      exact ⟨g0, hg0, hid, by simpa [← hmp] using hp⟩
  have hmc_le2 : mappedGroupCount st ≤ mappedGroupCount st' :=
    nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ (inv_groupId_nodup hinv)
      fun g0 hg0 hp => by
        obtain ⟨g', hg', hid, _, _, hmp, _⟩ := hrel.2 g0 hg0
        exact ⟨g', hg', hid.symm, by simpa [hmp] using hp⟩
  have hsp_le1 : smallSpent gidLo bStart bEnd st' ≤ smallSpent gidLo bStart bEnd st :=
    nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hps _ => by
      have hmp : 0 < g'.mapPages := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps; exact hps.1.1
      obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
      have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
        unfold isPoolSmall isPoolGid at hps ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps
      exact ⟨g0, hg0, hid, hps0, by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
  have hsp_le2 : smallSpent gidLo bStart bEnd st ≤ smallSpent gidLo bStart bEnd st' :=
    nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => by
      obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
      have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
        unfold isPoolSmall isPoolGid at hps0 ⊢; rw [hid, hsc, hmp_eq]; exact hps0
      exact ⟨g', hg', hid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
  refine ⟨Nat.le_antisymm hmc_le1 hmc_le2, Nat.le_antisymm hsp_le1 hsp_le2, ?_, ?_⟩
  · intro hwf g' hg' hps'
    have hmp : 0 < g'.mapPages := by
      simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
    obtain ⟨g0, hg0, hid, hsc, hli, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
    have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
      unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
    obtain ⟨h1, h2, h3, h4⟩ := hwf g0 hg0 hps0
    unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *
    rw [hsc, hli, hmp_eq]
    exact ⟨h1, h2, h3, h4⟩
  · intro hcnt r hr32
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hp => ?_)
      (hcnt r hr32)
    rw [Bool.and_eq_true, beq_iff_eq] at hp
    have hmp : 0 < g'.mapPages := by
      simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
    obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
    have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
      unfold isPoolSmall isPoolGid at hp ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hp.1
    exact ⟨g0, hg0, hid, by simp [hps0, ← hsc, hp.2]⟩

private theorem swissSlotted_maxSurplus_le_cost {req sc : Nat}
    (hswiss : Pure.IsSwissTableReq req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hch : SlottedSizeClassChoice req sc) :
    maxReqSwissSurplus sc req ≤ Pure.tableAllocCost req := by
  rcases Pure.swissSlotted_sizeClass_props hswiss hlt hch with
    ⟨hlt8, hchain⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · have hlt32 : sc < 32 := by
      revert hchain; unfold Pure.isSwissSmallChainSc
      by_cases h : sc < 32
      · intro _; exact h
      · simp only [Bool.or_eq_true, beq_iff_eq]; omega
    unfold maxReqSwissSurplus Pure.tableAllocCost
    simp [show sc < 48 by omega, show ¬ sc = 36 by omega, show ¬ sc = 32 by omega,
      beq_false_of_ne (by omega : req ≠ 69640), beq_false_of_ne (by omega : req ≠ 34824),
      beq_false_of_ne (by omega : req ≠ 17416), beq_false_of_ne (by omega : req ≠ 8712), hlt8]
  all_goals decide

private theorem nodup_key_eq_of_mem {α : Type} {key : α → Nat} {xs : List α} {a b : α}
    (hnd : (xs.map key).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hk : key a = key b) : a = b := by
  induction xs with
  | nil => nomatch ha
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hta
    · rcases List.mem_cons.mp hb with rfl | htb
      · rfl
      · exact absurd (hk ▸ List.mem_map_of_mem htb) hnd.1
    · rcases List.mem_cons.mp hb with rfl | htb
      · exact absurd (hk.symm ▸ List.mem_map_of_mem hta) hnd.1
      · exact ih hnd.2 hta htb

private theorem nodup_filter_beq_eq_singleton {α : Type} (key : α → Nat) {xs : List α} {a : α}
    (hnd : (xs.map key).Nodup) (ha : a ∈ xs) :
    xs.filter (fun x => key x == key a) = [a] := by
  induction xs with
  | nil => nomatch ha
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with hxa | htl
    · subst hxa
      have hnone : tl.filter (fun y => key y == key a) = [] := by
        refine List.filter_eq_nil_iff.mpr fun y hy => ?_
        simp only [beq_iff_eq]
        intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hy)
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, hnone]
    · have hne : (key x == key a) = false :=
        beq_false_of_ne fun heq => hnd.1 (heq.symm ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd.2 htl]

private theorem mapped_and_small_of_one_new_mmap
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st')
    (hnewG : newG ∈ st'.groups) (hmp_new : 0 < newG.mapPages) (hng_new : st.nextGroupId ≤ newG.groupId)
    (honly1 : ∀ g' ∈ st'.groups, 0 < g'.mapPages →
      g'.groupId = newG.groupId ∨ ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) :
    mappedGroupCount st' = mappedGroupCount st + 1 ∧
    smallSpent gidLo bStart bEnd st' =
      smallSpent gidLo bStart bEnd st +
        (if isPoolSmall gidLo bStart bEnd newG then newG.physBytes else 0) ∧
    (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true →
      g' = newG ∨ ∃ g0 ∈ st.groups, isPoolSmall gidLo bStart bEnd g0 = true ∧
        g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
        g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride) ∧
    (∀ r < 32,
      (st'.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length ≤
        (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length +
          (if isPoolSmall gidLo bStart bEnd newG && (newG.sc == r) then 1 else 0)) := by
  have hmatch_old : ∀ g' ∈ st'.groups, 0 < g'.mapPages → g'.groupId ≠ newG.groupId →
      ∃ g0 ∈ st.groups, g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧
        g'.lastIdx = g0.lastIdx ∧ g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hmp hne
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr, _⟩ | ⟨hge_ng, _⟩
    · exact ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩
    · rcases honly1 g' hg' hmp with hid_eq | ⟨g0, hg0, hid⟩
      · exact absurd hid_eq hne
      · have := (inv_groups_wf hinv g0 hg0).1; omega
  have hlen_part : ∀ (p : Pure.GroupDesc → Bool),
      (∀ g, p g = true → 0 < g.mapPages) →
      (∀ g1 g2 : Pure.GroupDesc, g1.groupId = g2.groupId → g1.sc = g2.sc →
        g1.mapPages = g2.mapPages → p g1 = p g2) →
      (st'.groups.filter p).length =
        (st.groups.filter p).length + (if p newG then 1 else 0) := by
    intro p hp_mp hp_congr
    let q : Pure.GroupDesc → Bool := fun g => g.groupId == newG.groupId
    have hsplit : (st'.groups.filter p).length =
        ((st'.groups.filter p).filter q).length +
          ((st'.groups.filter p).filter (fun g => !q g)).length := by
      have hp0 := sum_filter_partition (st'.groups.filter p) q (fun _ => 1)
      have hones : ∀ xs : List Pure.GroupDesc, (xs.map fun _ => 1).sum = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [ih]; omega
      rw [hones, hones, hones] at hp0; exact hp0
    have hq_eq : (st'.groups.filter p).filter q = [newG].filter p := by
      have hc : (st'.groups.filter p).filter q = (st'.groups.filter q).filter p := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hc, nodup_filter_beq_eq_singleton Pure.GroupDesc.groupId hnd' hnewG]
    have hnq_eq : ((st'.groups.filter p).filter (fun g => !q g)).length =
        (st.groups.filter p).length := by
      rw [List.filter_filter]
      apply Nat.le_antisymm
      · refine nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd'
          fun g' hg' hpg => ?_
        rw [Bool.and_eq_true] at hpg
        have hne : g'.groupId ≠ newG.groupId := by simpa [q] using hpg.1
        obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_old g' hg' (hp_mp g' hpg.2) hne
        exact ⟨g0, hg0, hid, hp_congr g' g0 hid hsc hmp_eq ▸ hpg.2⟩
      · refine nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _
          (inv_groupId_nodup hinv) fun g0 hg0 hp0 => ?_
        obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
        have hlt_ng := (inv_groups_wf hinv g0 hg0).1
        have hne : (!q g') = true := by simp [q, show g'.groupId ≠ newG.groupId by omega]
        have hp' : p g' = true := hp_congr g0 g' hid.symm hsc.symm hmp_eq.symm ▸ hp0
        exact ⟨g', hg', hid.symm, by simp [hne, hp']⟩
    rw [hsplit, hq_eq, hnq_eq]
    by_cases hp_new : p newG = true <;> simp [hp_new] <;> omega
  have hmc : mappedGroupCount st' = mappedGroupCount st + 1 := by
    unfold mappedGroupCount
    have h := hlen_part (fun g => decide (0 < g.mapPages)) (fun _ hg => by simpa using hg)
      (fun _ _ _ _ hmp => by simp [hmp])
    simpa [hmp_new] using h
  have hsp : smallSpent gidLo bStart bEnd st' =
      smallSpent gidLo bStart bEnd st +
        (if isPoolSmall gidLo bStart bEnd newG then newG.physBytes else 0) := by
    unfold smallSpent
    let q : Pure.GroupDesc → Bool := fun g => g.groupId == newG.groupId
    have hp0 := sum_filter_partition (st'.groups.filter (isPoolSmall gidLo bStart bEnd))
      q Pure.GroupDesc.physBytes
    have hq_eq : (st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter q =
        [newG].filter (isPoolSmall gidLo bStart bEnd) := by
      have hc : (st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter q =
          (st'.groups.filter q).filter (isPoolSmall gidLo bStart bEnd) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hc, nodup_filter_beq_eq_singleton Pure.GroupDesc.groupId hnd' hnewG]
    have hnq_eq : (((st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter (fun g => !q g)).map
        Pure.GroupDesc.physBytes).sum =
        ((st.groups.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum := by
      rw [List.filter_filter]
      apply Nat.le_antisymm
      · refine nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hpg _ => ?_
        rw [Bool.and_eq_true] at hpg
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := hpg.2
        have hmp : 0 < g'.mapPages := by
          simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
        have hne : g'.groupId ≠ newG.groupId := by simpa [q] using hpg.1
        obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_old g' hg' hmp hne
        have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
          unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
        exact ⟨g0, hg0, hid, hps0, by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
      · refine nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => ?_
        obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
        have hlt_ng := (inv_groups_wf hinv g0 hg0).1
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
          unfold isPoolSmall isPoolGid at hps0 ⊢; rw [hid, hsc, hmp_eq]; exact hps0
        have hne : (!q g') = true := by simp [q, show g'.groupId ≠ newG.groupId by omega]
        exact ⟨g', hg', hid.symm, by simp [hne, hps'],
          by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
    rw [hp0, hq_eq, hnq_eq]
    by_cases hps_new : isPoolSmall gidLo bStart bEnd newG = true <;>
      simp [hps_new] <;> omega
  refine ⟨hmc, hsp, ?_, ?_⟩
  · intro g' hg' hps'
    by_cases hid_eq : g'.groupId = newG.groupId
    · exact Or.inl (nodup_key_eq_of_mem hnd' hg' hnewG hid_eq)
    · have hmp : 0 < g'.mapPages := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
      obtain ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩ := hmatch_old g' hg' hmp hid_eq
      have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
        unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
      exact Or.inr ⟨g0, hg0, hps0, hid, hsc, hli, hmp_eq, hstr⟩
  · intro r _
    refine Nat.le_of_eq (hlen_part (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      (fun g hg => by
        rw [Bool.and_eq_true] at hg
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.1.1)
      (fun g1 g2 hid hsc hmp => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp]))


theorem poolStatePred_malloc_slotted_post {nb lu lt : Nat} {scFlag : Bool}
    {st st'' : Pure.MallocngState} {pe se req physRem slotsRem : Nat}
    (hpre_req : Pure.IsSwissTableReq req ∧ lt < 2 ∧ lu + Pure.tableAllocCost req ≤ nb)
    (hlt : req < Pure.MMAP_THRESHOLD)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hstep : SlottedOpenStep true req pe se st st'' physRem slotsRem) :
    PoolStatePred nb (lu + Pure.tableAllocCost req) (lt + 1) scFlag st'' 0 physRem 0 slotsRem := by
  obtain ⟨hswiss, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw'', hma1'', hsl'', hmm'', hng_le, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, hmc'', hsp'', _, hnd', hflen'', hprop''⟩ :=
    SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hsl4 : Pure.slottedUserAllocCount st ≤ poolTierPreTableSlottedMax 2 := by
    change Pure.slottedUserAllocCount st ≤ 4
    unfold Pure.totalUserAllocCount at htot; omega
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ Pure.tableAllocCost req :=
    Nat.le_trans (hg_sc ▸ reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req)
      (swissSlotted_maxSurplus_le_cost hswiss hlt hch)
  have hlift_wf : (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g') →
      (∀ g'' ∈ st''.groups, isPoolSmall gidLo bStart bEnd g'' = true → PoolSmallGroupWf g'') := by
    intro hwf'
    refine hprop'' (fun g => isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) ?_ hwf'
    intro g1 g2 hid hsc hli hmp _ h1 hps2
    have hps1 : isPoolSmall gidLo bStart bEnd g1 = true := by
      unfold isPoolSmall isPoolGid at hps2 ⊢; rwa [hid, hsc, hmp]
    obtain ⟨a, b, c, d⟩ := h1 hps1
    unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [← hsc, ← hli, ← hmp]
    exact ⟨a, b, c, d⟩
  have hlift_cnt : PoolCountsOk gidLo bStart bEnd st' → PoolCountsOk gidLo bStart bEnd st'' := by
    intro hcnt' r hr32
    rw [hflen'' (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      (fun _ _ hid hsc _ hmp _ => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp])]
    exact hcnt' r hr32
  obtain ⟨_, _, hcases⟩ := hextra.2.2.2.2.2.2
  rcases hcases with ⟨hzero, _, rfl, rfl⟩ |
    ⟨newG, hnewG_mem, hnewG_mp, hnewG_gid, hall0, honly1, _, hphys_eq, hslots_eq,
      h39_fn, hch32_fn, h36_fn⟩
  · obtain ⟨hmc', hsp', hwf_imp, hcnt_imp⟩ :=
      mapped_and_small_eq_of_zero_new_mmap hinv hnd' hextra.2.2.2.2.2.1 hzero
    refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
      hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
      hlift_wf (hwf_imp hwf), hlift_cnt (hcnt_imp hcnt),
      by rw [hmc'', hmc']; exact hse, ?_⟩
    rw [hsp'', hsp', hsurp'']; omega
  · obtain ⟨hmc', hsp', hor_wf, hcnt_bound⟩ :=
      mapped_and_small_of_one_new_mmap (gidLo := gidLo) (bStart := bStart) (bEnd := bEnd)
        hinv hnd' hextra.2.2.2.2.2.1 hnewG_mem hnewG_mp hnewG_gid honly1
    have hse'' : (if scFlag then 1000 else 500) ≤ 2 * mappedGroupCount st'' + slotsRem := by
      rw [hmc'', hmc']; omega
    rcases swissSlotted_stride_vs_page hswiss hlt hch with
      ⟨h39, h1, hpg_lt, _⟩ | ⟨hcls, hstr_le⟩
    · obtain ⟨_, hget_some, hng_sc, hng_li, hng_pb, hng_str⟩ := h39_fn ⟨h39, h1, hpg_lt⟩
      have hg_eq : st'.groups[gPos]'hgPos = newG := by
        rw [List.getElem?_eq_getElem hgPos] at hget_some; exact Option.some.inj hget_some
      have hps_new : isPoolSmall gidLo bStart bEnd newG = false := by
        unfold isPoolSmall; simp [show ¬ newG.sc ≤ 36 by omega]
      have hsurp_new : reqSwissSurplus newG req + newG.physBytes = Pure.tableAllocCost req := by
        rcases Pure.swissSlotted_sizeClass_props hswiss hlt hch with
          ⟨_, hchain⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exfalso; revert hchain; unfold Pure.isSwissSmallChainSc
          simp only [Bool.or_eq_true, beq_iff_eq]; omega
        · omega
        · omega
        · have hpbv : Arm64.pageAlignUp (34824 + 20) = 36864 := by decide
          rw [hpbv] at hng_pb
          unfold reqSwissSurplus
          simp [hng_sc, hng_li, hng_pb, hng_str]; decide
        · have hpbv : Arm64.pageAlignUp (69640 + 20) = 73728 := by decide
          rw [hpbv] at hng_pb
          unfold reqSwissSurplus
          simp [hng_sc, hng_li, hng_pb, hng_str]; decide
      refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
        hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
        hlift_wf fun g' hg' hps' => ?_,
        hlift_cnt fun r hr32 => ?_, hse'', ?_⟩
      · rcases hor_wf g' hg' hps' with rfl | ⟨g0, hg0, hps0, _, hsc0, hli0, hmp0, _⟩
        · rw [hps_new] at hps'; nomatch hps'
        · obtain ⟨a, b, c, d⟩ := hwf g0 hg0 hps0
          unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc0, hli0, hmp0]
          exact ⟨a, b, c, d⟩
      · have hb := hcnt_bound r hr32; rw [hps_new] at hb; simp at hb
        exact Nat.le_trans hb (hcnt r hr32)
      · rw [hsp'', hsp', hsurp'', hg_eq]; simp only [hps_new, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hnew_wf_and_36 : newG.sc ≤ 36 ∧ PoolSmallGroupWf newG := by
        rcases hcls with ⟨hchain, _⟩ | (rfl | rfl)
        · obtain ⟨hret, hle32, _, hli1, hmod2, _, hpb⟩ := hch32_fn ⟨Or.inl hchain, hstr_le⟩
          exact ⟨by omega, hret, hpb, fun _ => ⟨hli1, hmod2⟩, fun h36 => by omega⟩
        · obtain ⟨hret, hle32, _, hli1, hmod2, _, hpb⟩ := hch32_fn ⟨Or.inr rfl, hstr_le⟩
          exact ⟨by omega, hret, hpb, fun _ => ⟨hli1, hmod2⟩, fun h36 => by omega⟩
        · obtain ⟨hret, hsc36, _, hpb, hli_or⟩ := h36_fn ⟨rfl, hstr_le⟩
          have hreq17 : req = 17416 := by
            rcases Pure.swissSlotted_sizeClass_props hswiss hlt hch with
              ⟨_, hc⟩ | ⟨_, hs, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hs, _⟩ | ⟨_, hs, _⟩
            · exfalso; revert hc; decide
            · omega
            · rfl
            · omega
            · omega
          refine ⟨by omega, hret, hsc36 ▸ hpb, fun hlt32 => by omega, fun _ => ?_⟩
          rcases hli_or with h2 | ⟨_, _, _, hpb_eq⟩
          · exact Or.inl h2
          · right; rw [hpb_eq, hreq17]; decide
      have hps_new : isPoolSmall gidLo bStart bEnd newG = true := by
        unfold isPoolSmall isPoolGid
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hnewG_mp, hnew_wf_and_36.1⟩, by omega, Or.inr (by omega)⟩
      refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
        hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
        hlift_wf fun g' hg' hps' => ?_,
        hlift_cnt fun r hr32 => ?_, hse'', ?_⟩
      · rcases hor_wf g' hg' hps' with rfl | ⟨g0, hg0, hps0, _, hsc0, hli0, hmp0, _⟩
        · exact hnew_wf_and_36.2
        · obtain ⟨a, b, c, d⟩ := hwf g0 hg0 hps0
          unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc0, hli0, hmp0]
          exact ⟨a, b, c, d⟩
      · have hb := hcnt_bound r hr32
        by_cases hr_eq : newG.sc = r
        · subst hr_eq
          have ht := (poolSmall_lt32_tight_of_masks_zero (tier := 2) hinv hcw.1 (by decide)
            hr32 hnew_wf_and_36.2.1 hwf hsl4 hall0).1
          simp only [hps_new, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hb
          omega
        · simp only [hps_new, beq_false_of_ne hr_eq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hb
          exact Nat.le_trans hb (hcnt r hr32)
      · rw [hsp'', hsp', hsurp'']; simp only [hps_new, ↓reduceIte]
        omega

theorem poolStatePred_malloc_mmap_pre {nb lu lt : Nat} {scFlag : Bool}
    {st : Pure.MallocngState} {pe se req : Nat}
    (hpre_req : Pure.IsSwissTableReq req ∧ lt < 2 ∧ lu + Pure.tableAllocCost req ≤ nb)
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se) :
    (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
      Arm64.pageAlignUp (req + 20) ≤ pe ∧ 2 ≤ se := by
  obtain ⟨_, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsupply := metaSupply_nonempty_of_counts hinv hcw hma1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases scFlag <;> simp at hse <;> omega
  have hsp := (smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl hwf hcnt).1
  have hcost : Pure.tableAllocCost req = Arm64.pageAlignUp (req + 20) :=
    Pure.tableAllocCost_of_ge_mmap hge
  exact ⟨hsupply, by omega, by omega⟩

theorem poolStatePred_malloc_mmap_post {nb lu lt : Nat} {scFlag : Bool}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc} {pe se req physRem slotsRem : Nat}
    (hpre_req : Pure.IsSwissTableReq req ∧ lt < 2 ∧ lu + Pure.tableAllocCost req ≤ nb)
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hstep : Mmap63OpenStep true req pe se st st' newG physRem slotsRem) :
    PoolStatePred nb (lu + Pure.tableAllocCost req) (lt + 1) scFlag st' 0 physRem 0 slotsRem := by
  obtain ⟨_, hp_ge, hse2⟩ := poolStatePred_malloc_mmap_pre hpre_req hge hinv hP
  obtain ⟨_, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw', hma1', hsl', hmm', hng', hsurp', hmc', hsp', hwf', hcnt'⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hcost : Pure.tableAllocCost req = Arm64.pageAlignUp (req + 20) :=
    Pure.tableAllocCost_of_ge_mmap hge
  rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, rfl⟩ | ⟨hfalse, _⟩
  · refine ⟨rfl, rfl, hcw', hma1', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
      hg1, hg2, by omega, by omega,
      hwf' gidLo bStart bEnd hwf, hcnt' 2 gidLo bStart bEnd hcnt,
      by rw [hmc']; omega, ?_⟩
    rw [hsp', hsurp', hcost]; omega
  · simp at hfalse

theorem poolStatePred_free_post {nb lu lt : Nat} {scFlag : Bool}
    {st st' : Pure.MallocngState} {pe se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hpre_req : Pure.IsSwissTableReq req ∧ 1 ≤ lt ∧ Pure.tableAllocCost req ≤ lu ∧ lu ≤ nb)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    PoolStatePred nb (lu - Pure.tableAllocCost req) (lt - 1) scFlag st'
      0 (pe + unmapPages * 4096) 0 (se + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hswiss, hlt1, hcost_lu, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, hlt2, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw', hma_eq, hng_eq, hmc_eq, _, _, htot_dec, hwf', hcnt', _, hsp_ref⟩ :=
    FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  have href_swiss := (hsp_ref gidLo bStart bEnd).2.2 hswiss
  refine ⟨rfl, rfl, hcw', by omega, by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
    hg1, hg2, hng_eq ▸ hg3, by omega,
    hwf' gidLo bStart bEnd hwf, hcnt' 2 gidLo bStart bEnd hcnt,
    by by_cases hu : 0 < unmapPages <;> simp [hu] at hmc_eq ⊢ <;> omega, by omega⟩


/-! ### `BorrowPred` & Transitions -/

private theorem isPoolSmall_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2)
    {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    isPoolSmall gidLo bStart b1 g = isPoolSmall gidLo bStart b2 g := by
  rw [isPoolSmall_at_bEnd_ge_next hinv hb1 hg, isPoolSmall_at_bEnd_ge_next hinv hb2 hg]

private theorem smallSpent_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2) :
    smallSpent gidLo bStart b1 st = smallSpent gidLo bStart b2 st := by
  unfold smallSpent
  congr 2
  exact List.filter_congr fun g hg => isPoolSmall_bEnd_congr_of_ge_next hinv hb1 hb2 hg

private theorem poolCountsOk_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2)
    (hcnt : PoolCountsOk gidLo bStart b1 st) :
    PoolCountsOk gidLo bStart b2 st := by
  intro r hr32
  have heq : st.groups.filter (fun g => isPoolSmall gidLo bStart b2 g && (g.sc == r)) =
      st.groups.filter (fun g => isPoolSmall gidLo bStart b1 g && (g.sc == r)) :=
    List.filter_congr fun g hg => by
      rw [isPoolSmall_bEnd_congr_of_ge_next hinv hb2 hb1 hg]
  rw [heq]; exact hcnt r hr32

/-- Self-invariant pure state predicate for `Stdout` `LineWriter` borrow (`PoolModeHeap` under
    `ModeTag.borrow e0 gidLo bStart nb lu lt`), preserving the `PoolCore` reserve across
    standard `malloc` / `realloc` / `free` calls (`pa ≤ 180,224`, `sa ≤ 32`). -/
def BorrowPred (e0 gidLo bStart nb lu lt : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    CommonStructWf st ∧
    1 ≤ st.metaAreas.length ∧
    e0 ≤ 2 ∧ lt ≤ 2 ∧
    gidLo ≤ bStart ∧ bStart ≤ st.nextGroupId ∧
    500 ≤ se ∧
    (∀ g ∈ st.groups, isPoolSmall gidLo bStart st.nextGroupId g = true → PoolSmallGroupWf g) ∧
    PoolCountsOk gidLo bStart st.nextGroupId st ∧
    ∃ (mCalls eCur : Nat) (freedAny : Bool),
      12 * mCalls + sa ≤ 32 ∧
      (freedAny = false →
        pa + 131072 * mCalls ≤ 180224 ∧ Pure.totalUserAllocCount st ≤ e0 + mCalls + lt) ∧
      (freedAny = true →
        Pure.totalUserAllocCount st + 1 ≤ e0 + mCalls + lt) ∧
      e0 ≤ eCur ∧ eCur ≤ e0 + 1 ∧
      Pure.totalUserAllocCount st ≤ eCur + lt ∧
      (nb - lu) + poolReserve eCur + swissSurplus st ≤
        pe + smallSpent gidLo bStart st.nextGroupId st

theorem borrowPred_shift {e0 gidLo bStart nb lu lt : Nat}
    {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st phys1 physExtra slots1 slotsExtra) :
    BorrowPred e0 gidLo bStart nb lu lt st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra) := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  exact ⟨hcw, hma1, he0, hlt2, hg1, hg2, (by omega), hwf, hcnt,
    mCalls, eCur, freedAny, (by omega),
    fun hf => ⟨by have := (hfa_f hf).1; omega, (hfa_f hf).2⟩,
    hfa_t, he_lo, he_hi, htot, (by omega)⟩

theorem borrowPred_shiftMono (e0 gidLo bStart nb lu lt : Nat) :
    (BorrowPred e0 gidLo bStart nb lu lt).ShiftMono :=
  HeapStatePred.ShiftMono.mk borrowPred_shift

private theorem borrow_counts_step {e0 lt pa sa costP costS tot mCalls eCur : Nat} {freedAny : Bool}
    (he0 : e0 ≤ 2) (hlt2 : lt ≤ 2)
    (hcP_lo : 131120 ≤ costP) (hcP_pa : costP ≤ pa)
    (hcS_lo : 12 ≤ costS) (hcS_sa : costS ≤ sa)
    (hm_sa : 12 * mCalls + sa ≤ 32)
    (hfa_f : freedAny = false → pa + 131072 * mCalls ≤ 180224 ∧ tot ≤ e0 + mCalls + lt)
    (hfa_t : freedAny = true → tot + 1 ≤ e0 + mCalls + lt)
    (he_lo : e0 ≤ eCur) :
    tot ≤ 4 ∧
    poolReserve (e0 + 1) ≤ poolReserve eCur + 16384 ∧
    12 * (mCalls + 1) + (sa - costS) ≤ 32 ∧
    (freedAny = false → (pa - costP) + 131072 * (mCalls + 1) ≤ 180224 ∧ tot + 1 ≤ e0 + (mCalls + 1) + lt) ∧
    (freedAny = true → (tot + 1) + 1 ≤ e0 + (mCalls + 1) + lt) ∧
    e0 ≤ e0 + 1 ∧ e0 + 1 ≤ e0 + 1 ∧ tot + 1 ≤ (e0 + 1) + lt := by
  have hres : poolReserve (e0 + 1) ≤ poolReserve eCur + 16384 := by
    have hval : ∀ x : Nat, poolReserve x = (if x == 0 then 344064 else 344064 + 12288 + 16384 * (x - 1)) :=
      fun _ => rfl
    rw [hval, hval]
    rcases (by omega : e0 = 0 ∨ e0 = 1 ∨ e0 = 2) with rfl | rfl | rfl
    · by_cases hc0 : eCur = 0 <;> simp [hc0] <;> omega
    · have hc0 : (eCur == 0) = false := beq_false_of_ne (by omega)
      simp [hc0]
    · have hc0 : (eCur == 0) = false := beq_false_of_ne (by omega)
      simp [hc0]; omega
  cases freedAny with
  | false =>
    obtain ⟨hpa_m, htot_m⟩ := hfa_f rfl
    have hm0 : mCalls = 0 := by omega
    subst hm0
    exact ⟨(by omega), hres, (by omega), fun _ => ⟨(by omega), (by omega)⟩, (fun h => nomatch h),
      (by omega), Nat.le_refl _, (by omega)⟩
  | true =>
    have htot_m := hfa_t rfl
    have hm1 : mCalls ≤ 1 := by omega
    exact ⟨(by omega), hres, (by omega), (fun h => nomatch h), fun _ => (by omega),
      (by omega), Nat.le_refl _, (by omega)⟩

theorem borrowPred_malloc_slotted {e0 gidLo bStart nb lu lt pa pe sa se req physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st''
      (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨hcw, _, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, _, _, hbud⟩ := hP
  obtain ⟨htot4, hres_step, hm_sa', hfa_f', hfa_t', he_lo', he_hi', htot_e'⟩ :=
    borrow_counts_step he0 hlt2 (mallocPhysCost_ge_131120 hreq1) hpcost
      (mallocSlotsCost_ge_12 req) hscost hm_sa hfa_f hfa_t he_lo
  obtain ⟨hcw'', hma1'', hsl'', hmm'', hng_le, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, _, hsp'', _, hnd', hflen'', hprop''⟩ :=
    SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have husage : ∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8 :=
    fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1
      (by unfold Pure.totalUserAllocCount at htot4; omega) hc hall0
  have hstd_p : (pa + pe) - smallUsagePhysCap sc req ≤ physRem := hextra.2.2.2.2.2.2.2.2.1 husage
  have hstd_s : (sa + se) - Pure.allocSlotSlotsNeed sc ≤ slotsRem := hextra.2.2.2.2.2.2.2.1
  have hsneed_le := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hlt
  have hcap_le := smallUsagePhysCap_add_surplus_le_mallocPhysCost hreq1 hlt hsc48 hch
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ maxReqSwissSurplus sc req := by
    simpa [hg_sc] using reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req
  -- Every group in `st'.groups` has `groupId < st''.nextGroupId`:
  have hg'_lt_ng'' : ∀ g' ∈ st'.groups, g'.groupId < st''.nextGroupId := by
    have hnil'' : st''.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun g'' hg'' => ?_
      have := (inv_groups_wf hstep.1 g'' hg'').1; simp; omega
    have hlen0 : (st'.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId))).length = 0 := by
      rw [← hflen'' _ (fun _ _ hid _ _ _ _ => by simp [hid]), hnil'']; rfl
    have hnil' : st'.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId)) = [] :=
      List.eq_nil_of_length_eq_zero hlen0
    intro g' hg'
    have hf := List.filter_eq_nil_iff.mp hnil' g' hg'
    simp at hf; exact hf
  have hrel := hextra.2.2.2.2.2.1
  have hmatch_ps : ∀ g' ∈ st'.groups, isPoolSmall gidLo bStart st''.nextGroupId g' = true →
      ∃ g0 ∈ st.groups, isPoolSmall gidLo bStart st''.nextGroupId g0 = true ∧
        g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
        g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hps'
    have hlt_ng'' := hg'_lt_ng'' g' hg'
    have hlt_bs : g'.groupId < bStart := by
      unfold isPoolSmall isPoolGid at hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hps'
      omega
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp, hstr, _⟩ | ⟨hge_ng, _⟩
    · have hps0 : isPoolSmall gidLo bStart st''.nextGroupId g0 = true := by
        unfold isPoolSmall isPoolGid at hps' ⊢; rwa [← hid, ← hsc, ← hmp]
      exact ⟨g0, hg0, hps0, hid, hsc, hli, hmp, hstr⟩
    · omega
  have hsp_eq : smallSpent gidLo bStart st''.nextGroupId st'' =
      smallSpent gidLo bStart st.nextGroupId st := by
    rw [hsp'', smallSpent_bEnd_congr_of_ge_next (gidLo := gidLo) (bStart := bStart) hinv (Nat.le_refl _) hng_le]
    apply Nat.le_antisymm
    · refine nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hps' _ => ?_
      obtain ⟨g0, hg0, hps0, hid, _, _, hmp, _⟩ := hmatch_ps g' hg' hps'
      exact ⟨g0, hg0, hid, isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg0 ▸ hps0,
        by simp [Pure.GroupDesc.physBytes, hmp]⟩
    · refine nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => ?_
      obtain ⟨g', hg', hid, hsc, _, hmp, _⟩ := hrel.2 g0 hg0
      have hps0' := isPoolSmall_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hg0 ▸ hps0
      have hps' : isPoolSmall gidLo bStart st''.nextGroupId g' = true := by
        unfold isPoolSmall isPoolGid at hps0' ⊢; rwa [hid, hsc, hmp]
      exact ⟨g', hg', hid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp]⟩
  refine ⟨hcw'', hma1'', he0, hlt2, hg1, Nat.le_trans hg2 hng_le, by omega, ?_, ?_,
    mCalls + 1, e0 + 1, freedAny, hm_sa',
    fun hf => ⟨(hfa_f' hf).1, htot'' ▸ (hfa_f' hf).2⟩,
    fun ht => htot'' ▸ hfa_t' ht,
    he_lo', he_hi', htot'' ▸ htot_e', ?_⟩
  · refine hprop'' (fun g => isPoolSmall gidLo bStart st''.nextGroupId g = true → PoolSmallGroupWf g)
      (fun g1 g2 hid hsc hli hmp _ h1 hps2 => ?_) fun g' hg' hps' => ?_
    · have hps1 : isPoolSmall gidLo bStart st''.nextGroupId g1 = true := by
        unfold isPoolSmall isPoolGid at hps2 ⊢; rwa [hid, hsc, hmp]
      obtain ⟨a, b, c, d⟩ := h1 hps1
      unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [← hsc, ← hli, ← hmp]
      exact ⟨a, b, c, d⟩
    · obtain ⟨g0, hg0, hps0, _, hsc, hli, hmp, _⟩ := hmatch_ps g' hg' hps'
      obtain ⟨a, b, c, d⟩ := hwf g0 hg0
        (isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg0 ▸ hps0)
      unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc, hli, hmp]
      exact ⟨a, b, c, d⟩
  · intro r hr32
    rw [hflen'' _ (fun _ _ hid hsc _ hmp _ => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp])]
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hpg => ?_)
      (poolCountsOk_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hcnt r hr32)
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    obtain ⟨g0, hg0, hps0, hid, hsc, _, _, _⟩ := hmatch_ps g' hg' hpg.1
    exact ⟨g0, hg0, hid, by simp [hps0, ← hsc, hpg.2]⟩
  · rw [hsp_eq, hsurp'']; omega

theorem borrowPred_malloc_mmap {e0 gidLo bStart nb lu lt pa pe sa se req physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st'
      (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  have hreq1 : 1 ≤ req := by unfold Pure.MMAP_THRESHOLD at hge; omega
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, _, _, hbud⟩ := hP
  obtain ⟨htot4, hres_step, hm_sa', hfa_f', hfa_t', he_lo', he_hi', htot_e'⟩ :=
    borrow_counts_step he0 hlt2 (mallocPhysCost_ge_131120 hreq1) hpcost
      (mallocSlotsCost_ge_12 req) hscost hm_sa hfa_f hfa_t he_lo
  obtain ⟨hcw', hma1', hsl', hmm', hng', hsurp', _, hsp', hwf', hcnt'⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hng_le : st.nextGroupId ≤ st'.nextGroupId := by omega
  have hsupply := metaSupply_nonempty_of_counts hinv hcw hma1
    (by unfold Pure.totalUserAllocCount at htot4; omega)
    (by unfold Pure.totalUserAllocCount at htot4; omega)
  have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hcost_s : Pure.mallocSlotsCost req = 12 := by
    unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
  rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, rfl⟩ | ⟨_, hfr0, hav0, _⟩
  · refine ⟨hcw', hma1', he0, hlt2, hg1, by omega, by omega,
      hwf' gidLo bStart st'.nextGroupId fun g hg hps =>
        hwf g hg (isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg ▸ hps),
      hcnt' 2 gidLo bStart st'.nextGroupId
        (poolCountsOk_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hcnt),
      mCalls + 1, e0 + 1, freedAny, hm_sa',
      fun hf => ⟨(hfa_f' hf).1, htot' ▸ (hfa_f' hf).2⟩,
      fun ht => htot' ▸ hfa_t' ht,
      he_lo', he_hi', htot' ▸ htot_e', ?_⟩
    rw [hsp', smallSpent_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _), hsurp']
    omega
  · exfalso; rcases hsupply with hne | hpos
    · exact hne hfr0
    · omega

theorem borrowPred_free {e0 gidLo bStart nb lu lt pa pe sa se gPos idx allocId req off unmapPages : Nat}
    {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    BorrowPred e0 gidLo bStart nb lu lt st'
      (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  obtain ⟨hcw', hma_eq, hng_eq, _, _, _, htot_dec, hwf', hcnt', _, hsp_ref⟩ :=
    FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
  have href_sp := (hsp_ref gidLo bStart st.nextGroupId).2.1
  have htot_m : Pure.totalUserAllocCount st ≤ e0 + mCalls + lt := by
    cases freedAny
    · exact (hfa_f rfl).2
    · have := hfa_t rfl; omega
  refine ⟨hcw', (by omega), he0, hlt2, hg1, hng_eq ▸ hg2, (by omega),
    hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
    hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
    mCalls, eCur, true, hm_sa, (fun h => nomatch h), fun _ => (by omega),
    he_lo, he_hi, (by omega), ?_⟩
  rw [hng_eq]; omega

theorem borrowPred_inplace {e0 gidLo bStart nb lu lt pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    BorrowPred e0 gidLo bStart nb lu lt (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  by_cases hnew1 : 1 ≤ newReq
  · obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
      mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    obtain ⟨hcw', hma_eq, hng_eq, hsl_eq, hmm_eq, _, hsp_eq, hwf', hcnt', hsurp_le⟩ :=
      inPlaceResizeState_common_and_surplus hinv hcw hgPos hidx hsl hsc48 hle hnew1 hnew_lt
    have hold_lt := slot_req_lt_mmap_of_sc48 hinv hgPos hidx hsl hsc48
    have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
    have hrc : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have htot_eq : Pure.totalUserAllocCount (Pure.inPlaceResizeState st gPos idx allocId newReq off) =
        Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
    refine ⟨hcw', by omega, he0, hlt2, hg1, hng_eq ▸ hg2, by omega,
      hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
      hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
      mCalls, eCur, freedAny, by omega,
      fun hf => ⟨by have := (hfa_f hf).1; omega, htot_eq ▸ (hfa_f hf).2⟩,
      fun ht => htot_eq ▸ hfa_t ht, he_lo, he_hi, htot_eq ▸ htot, ?_⟩
    rw [hng_eq, hsp_eq, href0, Nat.add_zero, Nat.sub_sub_self hphys, hrc]; omega
  · have hz_new : newReq = 0 := by omega
    have hz_old : oldReq = 0 := by omega
    subst hz_new; subst hz_old
    rw [inPlaceResizeState_zero_eq hgPos hidx hsl]
    have hp0 : Pure.reallocPhysCost 0 ≤ pa := hphys
    have href0 : Pure.freePhysRefund 0 = 0 := rfl
    rw [href0, Nat.add_zero]
    exact borrowPred_shift (by omega) (by omega) hP

theorem borrowPred_mremap {e0 gidLo bStart nb lu lt pa pe sa se allocId oldReq newReq gPos off newPages : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    BorrowPred e0 gidLo bStart nb lu lt
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe sa se := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  have hmp_pos : 0 < newPages := by
    unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.MMAP_THRESHOLD at *
    omega
  obtain ⟨hcw', hma_eq, hng_eq, hsl_eq, hmm_eq, _, hsurp_eq, hsp_eq, hwf', hcnt'⟩ :=
    mremapResizeState_common_and_surplus (newBase := newBase) (off := off)
      hinv hcw hgPos hidx0 hsl0 hsc63 hmp_pos hthr
  have htot_eq : Pure.totalUserAllocCount
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off) =
      Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
  refine ⟨hcw', by omega, he0, hlt2, hg1, hng_eq ▸ hg2, hse,
    hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
    hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
    mCalls, eCur, freedAny, hm_sa,
    fun hf => ⟨by have := (hfa_f hf).1; omega, htot_eq ▸ (hfa_f hf).2⟩,
    fun ht => htot_eq ▸ hfa_t ht, he_lo, he_hi, htot_eq ▸ htot, ?_⟩
  rw [hng_eq, hsp_eq, hsurp_eq]; exact hbud

theorem borrowPred_of_poolStatePred {nb lu lt pe se : Nat} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt true st 0 pe 0 se) :
    ∃ (e0 gidLo : Nat),
      180224 ≤ pe ∧ 32 ≤ se ∧
      BorrowPred e0 gidLo st.nextGroupId nb lu lt st 180224 (pe - 180224) 32 (se - 32) := by
  obtain ⟨_, _, hcw, hma1, hlt2, e, gidLo, bStart, bEnd, _, hsc_fn, _, _, _,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨he2, hbs, hbe⟩ := hsc_fn rfl
  cases hbs; cases hbe
  have hsl : Pure.slottedUserAllocCount st ≤ e + 2 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsp_le := smallSpent_le_poolReserve_of_le_add_two hinv hcw he2 hsl hwf hcnt
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by unfold Pure.totalUserAllocCount at htot; omega)
    (by unfold Pure.totalUserAllocCount at htot; omega)
  have hps_eq : ∀ g ∈ st.groups,
      isPoolSmall gidLo st.nextGroupId st.nextGroupId g = isPoolSmall gidLo gidLo gidLo g := by
    intro g hg
    have hlt_ng := (inv_groups_wf hinv g hg).1
    unfold isPoolSmall isPoolGid
    by_cases hlo : gidLo ≤ g.groupId <;> simp [hlo, hlt_ng, show ¬ st.nextGroupId ≤ g.groupId by omega]
  have hsp_eq : smallSpent gidLo st.nextGroupId st.nextGroupId st = smallSpent gidLo gidLo gidLo st := by
    unfold smallSpent; congr 2; exact List.filter_congr fun g hg => hps_eq g hg
  simp only [ ↓reduceIte, Bool.toNat_true, Nat.mul_one] at hse hbud
  refine ⟨e, gidLo, (by omega), (by omega),
    hcw, hma1, he2, hlt2, (by omega), Nat.le_refl _, (by omega),
    fun g hg hps => hwf g hg (hps_eq g hg ▸ hps),
    fun r hr32 => ?_,
    0, e, false, (by decide), fun _ => ⟨(by decide), (by omega)⟩, (fun h => nomatch h),
    Nat.le_refl _, (by omega), htot, ?_⟩
  · have heq : st.groups.filter (fun g => isPoolSmall gidLo st.nextGroupId st.nextGroupId g && (g.sc == r)) =
        st.groups.filter (fun g => isPoolSmall gidLo gidLo gidLo g && (g.sc == r)) :=
      List.filter_congr fun g hg => by rw [hps_eq g hg]
    rw [heq]; exact hcnt r hr32
  · rw [hsp_eq]; omega

theorem poolStatePred_of_borrowPred {e0 gidLo bStart nb lu lt pe se : Nat}
    {st : Pure.MallocngState}
    (hB : BorrowPred e0 gidLo bStart nb lu lt st 0 pe 0 se) :
    PoolStatePred nb lu lt false st 0 pe 0 se := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    _, eCur, _, _, _, _, _, he_hi, htot, hbud⟩ := hB
  exact ⟨rfl, rfl, hcw, hma1, hlt2, eCur, gidLo, bStart, st.nextGroupId,
    (by omega), (fun h => nomatch h), hg1, hg2, Nat.le_refl _,
    htot, hwf, hcnt, (by dsimp; omega), (by dsimp; omega)⟩


/-! ## 3. Spatial Mode-Indexed Heap (`PoolModeHeap`) & `mkPoolMallocngIface` -/

/-- State predicate selected by `ModeTag`: `.plain` imposes `True`, while `.borrow` maintains
    `BorrowPred` so a borrowed `Stdout` `LineWriter` can run arbitrary `malloc`/`realloc`/`free`
    calls without corrupting the `SwissTable` pool reserve. -/
def ModeTag.pred : ModeTag → HeapStatePred
  | .plain => fun _ _ _ _ _ => True
  | .borrow e0 gidLo bStart nb lu lt => BorrowPred e0 gidLo bStart nb lu lt

theorem ModeTag.pred_shiftMono (tag : ModeTag) : tag.pred.ShiftMono := by
  cases tag with
  | plain => exact HeapStatePred.shiftMono_true
  | borrow e0 gidLo bStart nb lu lt => exact borrowPred_shiftMono e0 gidLo bStart nb lu lt

theorem ModeTag.pred_malloc_slotted (tag : ModeTag)
    {pa pe sa se req physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    tag.pred st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_malloc_slotted hreq1 hlt hpcost hscost hinv hP hstep

theorem ModeTag.pred_malloc_mmap (tag : ModeTag)
    {pa pe sa se req physRem slotsRem : Nat} {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    tag.pred st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_malloc_mmap hge hpcost hscost hinv hP hstep

theorem ModeTag.pred_free (tag : ModeTag)
    {pa pe sa se gPos idx allocId req off unmapPages : Nat} {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    tag.pred st' (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_free hgPos hidx hinv hP hsl hpost

theorem ModeTag.pred_inplace (tag : ModeTag)
    {pa pe sa se allocId oldReq newReq gPos idx off : Nat} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    tag.pred (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_inplace hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys

theorem ModeTag.pred_mremap (tag : ModeTag)
    {pa pe sa se allocId oldReq newReq gPos off newPages : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    tag.pred (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe sa se := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_mremap hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr

/-- `ErrnoOwn`-free mode-indexed `mallocng` heap ownership parameterized by fractional mode token
    `γm` and allocation-table ghost name `γh`. -/
def PoolModeHeapCore (γm γh : GName) (pl : LinkPlacement) (pa sa : Nat) : SepProp :=
  ∃ₛ tag : ModeTag,
    ghostDfracBytes γm (.own Qp.half) tag.encode ∗
    MallocngHeapCoreP tag.pred γh pl pa sa

/-- Full mode-indexed `mallocng` heap ownership (`ErrnoOwn ∗ PoolModeHeapCore`). -/
def PoolModeHeap (γm γh : GName) (pl : LinkPlacement) (pa sa : Nat) : SepProp :=
  ErrnoOwn ∗ PoolModeHeapCore γm γh pl pa sa

theorem PoolModeHeap_eq_errno_sep (γm γh : GName) (pl : LinkPlacement) (pa sa : Nat) :
    PoolModeHeap γm γh pl pa sa = (ErrnoOwn ∗ PoolModeHeapCore γm γh pl pa sa) := rfl

theorem PoolModeHeap_eq_exists (γm γh : GName) (pl : LinkPlacement) (pa sa : Nat) :
    PoolModeHeap γm γh pl pa sa =
      ∃ₛ tag : ModeTag,
        ghostDfracBytes γm (.own Qp.half) tag.encode ∗
        MallocngHeapP tag.pred γh pl pa sa := by
  unfold PoolModeHeap PoolModeHeapCore
  rw [sepExists_sepConj_right]
  congr 1; funext tag
  rw [MallocngHeapP_eq_errno_sep]
  ac_rfl

theorem PoolModeHeapCore_mono {γm γh : GName} {pl : LinkPlacement}
    {pa1 pa2 sa1 sa2 : Nat} (hp : pa2 ≤ pa1) (hs : sa2 ≤ sa1) :
    PoolModeHeapCore γm γh pl pa1 sa1 ⊢ PoolModeHeapCore γm γh pl pa2 sa2 := by
  unfold PoolModeHeapCore
  refine sepExists_mono fun tag => ?_
  exact sepConj_mono_right _ (MallocngHeapCoreP_mono (ModeTag.pred_shiftMono tag) hp hs)

theorem PoolModeHeap_mono {γm γh : GName} {pl : LinkPlacement}
    {pa1 pa2 sa1 sa2 : Nat} (hp : pa2 ≤ pa1) (hs : sa2 ≤ sa1) :
    PoolModeHeap γm γh pl pa1 sa1 ⊢ PoolModeHeap γm γh pl pa2 sa2 :=
  sepConj_mono_right ErrnoOwn (PoolModeHeapCore_mono hp hs)

theorem abiCallOk_frame_conseq {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec outSpec : AbiSpec} (T : SepProp)
    (hok : AbiCallOk onExit entry ctx spec)
    (hsn : spec.stackNeed ≤ outSpec.stackNeed)
    (hpre : ∀ rb, outSpec.pre rb ⊢ spec.pre rb ∗ T)
    (hpost : ∀ rb rb', spec.post rb rb' ∗ T ⊢ outSpec.post rb rb') :
    AbiCallOk onExit entry ctx outSpec :=
  AbiCallOk.conseq (spec := spec.frame T) (spec' := outSpec) hsn hpre hpost
    (AbiCallOk.frame T hok)

theorem abiCallOk_lift_exists {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {outSpec : AbiSpec}
    (spec : α → AbiSpec) (T : α → SepProp)
    (hsn : ∀ a, (spec a).stackNeed ≤ outSpec.stackNeed)
    (hpre : ∀ rb, outSpec.pre rb ⊢ ∃ₛ a : α, (spec a).pre rb ∗ T a)
    (hpost : ∀ a rb rb', (spec a).post rb rb' ∗ T a ⊢ outSpec.post rb rb')
    (hok : ∀ a, AbiCallOk onExit entry ctx (spec a)) :
    AbiCallOk onExit entry ctx outSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpull :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp outSpec.stackNeed ∗ outSpec.pre rb ⊢
      ∃ₛ a : α,
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp outSpec.stackNeed ∗ ((spec a).pre rb ∗ T a) := by
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
    simp only [sepExists_sepConj_right]
    exact Entails.rfl
  refine Reaches.mono_pre hpull (Reaches.exists_left fun a => ?_)
  let spec' : AbiSpec :=
    { stackNeed := outSpec.stackNeed
      pre := fun rb => (spec a).pre rb ∗ T a
      post := outSpec.post }
  have ha : AbiCallOk onExit entry ctx spec' :=
    AbiCallOk.conseq (spec := (spec a).frame (T a)) (spec' := spec')
      (hsn a) (fun _ => Entails.rfl) (hpost a) (AbiCallOk.frame (T a) (hok a))
  exact ha rb outSpec.stackNeed hsp (Nat.le_refl _)

/-- Construct a mode-indexed `MallocngIface onExit pl` backed by mode token `γm`, allocation table
    `γh`, and `MuslAllocVmaDepsIface` leaf contracts (`muslDeps`). -/
def mkPoolMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γm γh : GName) : MallocngIface onExit pl :=
  let deps : MallocngDepsIface onExit pl := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx : SepProp := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  have hcode_wrap_r : ctx ⊢ CodeAtomLoaded reallocAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_wrap_f : ctx ⊢ CodeAtomLoaded freeAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeb5048_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : ctx ⊢ deps.Ctx := by
    dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans
      (show ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
        dsimp only [ctx]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx
  have h_libc_malloc_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
        (mallocNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4880) :=
    fun tag pa sa =>
      libc_malloc_impl_pq_sym_ok (P := tag.pred) (Q := tag.pred) hpl deps Entails.rfl pa sa
        (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_slotted tag h1 hlt hpc hsc hinv hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_mmap tag hge hpc hsc hinv hP hstep)
  have h_malloc_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4880) :=
    fun tag pa sa =>
      malloc_pq_sym_ok (P := tag.pred) (Q := tag.pred) hpl deps Entails.rfl pa sa
        (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_slotted tag h1 hlt hpc hsc hinv hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_mmap tag hge hpc hsc hinv hP hstep)
  have h_libc_free_blk_tag : ∀ (tag : ModeTag) (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "__libc_free") ctx
        (freeBlockBudgetSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) p r pa sa 1680) :=
    fun tag p r pa sa =>
      libc_free_block_pq_sym_ok (P := tag.pred) (Q := tag.pred) hpl deps hcode_lf hcode_nf hsc_ro
        hnl0 hdeps_ctx p r pa sa
        (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost =>
          ModeTag.pred_free tag hgPos hidx hinv hP hsl hpost)
  have h_libc_malloc : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
        (mallocNonOomSpec (PoolModeHeap γm γh pl) (MallocngBlock γh) pa sa 4880) :=
    fun pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => mallocNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4880)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [mallocNonOomSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [mallocNonOomSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa - Pure.mallocPhysCost rb.x0.toNat)
                  (sa - Pure.mallocSlotsCost rb.x0.toNat)) tag))))
          sep_perm)
        (fun tag => h_libc_malloc_tag tag pa sa)
  { Ctx := ctx
    Heap := PoolModeHeap γm γh pl
    HeapCore := PoolModeHeapCore γm γh pl
    Block := MallocngBlock γh
    heap_eq_errno_sep := PoolModeHeap_eq_errno_sep γm γh pl
    Heap_mono := PoolModeHeap_mono
    HeapCore_mono := PoolModeHeapCore_mono
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := fun pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => mallocNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4880)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [mallocNonOomSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [mallocNonOomSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa - Pure.mallocPhysCost rb.x0.toNat)
                  (sa - Pure.mallocSlotsCost rb.x0.toNat)) tag))))
          sep_perm)
        (fun tag => h_malloc_tag tag pa sa)
    libc_malloc_impl_ok := h_libc_malloc
    realloc_null_ok := fun pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => reallocNullNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4960)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [reallocNullNonOomSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [reallocNullNonOomSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa - Pure.mallocPhysCost rb.x1.toNat)
                  (sa - Pure.mallocSlotsCost rb.x1.toNat)) tag))))
          sep_perm)
        (fun tag => realloc_null_p_sym_ok hpl hcode_wrap_r hcode_lr (h_libc_malloc_tag tag) pa sa)
    libc_realloc_null_ok := fun pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => reallocNullNonOomSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) pa sa 4960)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [reallocNullNonOomSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [reallocNullNonOomSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa - Pure.mallocPhysCost rb.x1.toNat)
                  (sa - Pure.mallocSlotsCost rb.x1.toNat)) tag))))
          sep_perm)
        (fun tag => libc_realloc_null_p_sym_ok hpl hcode_lr (h_libc_malloc_tag tag) pa sa)
    realloc_ok := fun ptr bs oldReq pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => reallocGrowSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) ptr bs oldReq pa sa 4960)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [reallocGrowSpec]
          rw [PoolModeHeap_eq_exists]
          simp only [sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [reallocGrowSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_intro
                (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                  MallocngHeapP t.pred γh pl
                    (pa - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
                    (sa - Pure.reallocSlotsCost rb.x1.toNat)) tag)))))
          sep_perm)
        (fun tag => realloc_grow_p_sym_ok hpl deps (ModeTag.pred_shiftMono tag) hcode_wrap_r hcode_lr
          hsc_ro hdeb5048_ro hdeps_ctx (h_libc_malloc_tag tag) (h_libc_free_blk_tag tag)
          ptr bs oldReq pa sa
          (fun _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hsc48 hle _ hnew_thr hphys _ =>
            ModeTag.pred_inplace tag hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys)
          (fun _ _ _ _ _ _ _ hgPos hidx0 _ _ hinv _ hP hsl0 hsc63 _ hnp_eq _ hthr _ _ _ _ _ _ =>
            ModeTag.pred_mremap tag hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr))
    libc_realloc_ok := fun ptr bs oldReq pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => reallocGrowSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) ptr bs oldReq pa sa 4960)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [reallocGrowSpec]
          rw [PoolModeHeap_eq_exists]
          simp only [sepExists_sepConj_right]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag rb rb' => by
          dsimp only [reallocGrowSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_intro
                (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                  MallocngHeapP t.pred γh pl
                    (pa - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
                    (sa - Pure.reallocSlotsCost rb.x1.toNat)) tag)))))
          sep_perm)
        (fun tag => libc_realloc_grow_p_sym_ok hpl deps (ModeTag.pred_shiftMono tag) hcode_lr
          hsc_ro hdeb5048_ro hdeps_ctx (h_libc_malloc_tag tag) (h_libc_free_blk_tag tag)
          ptr bs oldReq pa sa
          (fun _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hsc48 hle _ hnew_thr hphys _ =>
            ModeTag.pred_inplace tag hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys)
          (fun _ _ _ _ _ _ _ hgPos hidx0 _ _ hinv _ hP hsl0 hsc63 _ hnp_eq _ hthr _ _ _ _ _ _ =>
            ModeTag.pred_mremap tag hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr))
    free_ok := fun rf pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => freeBudgetSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) rf pa sa 1680)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [freeBudgetSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_left]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag _rb _rb' => by
          dsimp only [freeBudgetSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans (by sep_perm)
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa + rf) sa) tag))
        (fun tag => free_p_sym_ok hpl deps hcode_wrap_f hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
          rf pa sa
          (fun _ _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost =>
            ModeTag.pred_free tag hgPos hidx hinv hP hsl hpost))
    libc_free_ok := fun rf pa sa =>
      abiCallOk_lift_exists
        (fun tag : ModeTag => freeBudgetSpec (MallocngHeapP tag.pred γh pl) (MallocngBlock γh) rf pa sa 1680)
        (fun tag => ghostDfracBytes γm (.own Qp.half) tag.encode)
        (fun _ => Nat.le_refl _)
        (fun rb => by
          dsimp only [freeBudgetSpec]; rw [PoolModeHeap_eq_exists, sepExists_sepConj_left]
          exact sepExists_mono fun _ => by sep_perm)
        (fun tag _rb _rb' => by
          dsimp only [freeBudgetSpec]; rw [PoolModeHeap_eq_exists]
          refine Entails.trans (by sep_perm)
            (sepExists_intro
              (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
                MallocngHeapP t.pred γh pl (pa + rf) sa) tag))
        (fun tag => libc_free_p_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
          rf pa sa
          (fun _ _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost =>
            ModeTag.pred_free tag hgPos hidx hinv hP hsl hpost)) }

@[simp] theorem mkPoolMallocngIface_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γm γh : GName) :
    (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).mallocStackNeed = 4880 := rfl

@[simp] theorem mkPoolMallocngIface_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γm γh : GName) :
    (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).reallocStackNeed = 4960 := rfl

@[simp] theorem mkPoolMallocngIface_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γm γh : GName) :
    (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).freeStackNeed = 1680 := rfl

theorem mkPoolMallocngIface_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γm γh : GName) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      muslDeps.Ctx) ⊢
      (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx := by
  change (MallocngLoadedAtoms pl ∗
    MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
    muslDeps.Ctx) ⊢
    MallocngCodeRodataCtx pl muslDeps.Ctx auxvPtr pairs randPtr rand16 secureByte
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

/-! ## 4. Staged Startup (`PoolInitHeap`), Table Pool (`TablePool`), & `Stdout` Borrow -/

private theorem MallocngHeapCoreP_rebudget {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {pa1 sa1 pa2 sa2 : Nat}
    (himp : ∀ st pe1 se1,
      Pure.MallocngStateInv st →
      P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngHeapCoreP P γ pl pa1 sa1 ⊢ MallocngHeapCoreP Q γ pl pa2 sa2 := by
  unfold MallocngHeapCoreP
  refine sepExists_elim fun st => sepExists_elim fun pe1 =>
    sepExists_elim fun se1 => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨pe2, se2, hp_eq, hs_eq, hQ⟩ := himp st pe1 se1 hinv hP
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap2 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      pa2 + pe2 ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap2, hQ⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

/-- `ErrnoOwn`-free staged startup heap (`k = 0, 1, 2, 3`). -/
def PoolInitHeapCore (γm γh : GName) (pl : LinkPlacement) (k pa sa : Nat) : SepProp :=
  ghostDfracBytes γm .full ModeTag.plain.encode ∗
  MallocngHeapCoreP (InitHeapPred k) γh pl pa sa

/-- Full staged startup heap (`ErrnoOwn ∗ PoolInitHeapCore`). -/
def PoolInitHeap (γm γh : GName) (pl : LinkPlacement) (k pa sa : Nat) : SepProp :=
  ErrnoOwn ∗ PoolInitHeapCore γm γh pl k pa sa

theorem PoolInitHeap_eq_errno_sep (γm γh : GName) (pl : LinkPlacement) (k pa sa : Nat) :
    PoolInitHeap γm γh pl k pa sa = (ErrnoOwn ∗ PoolInitHeapCore γm γh pl k pa sa) := rfl

theorem PoolInitHeap_eq_token_sep (γm γh : GName) (pl : LinkPlacement) (k pa sa : Nat) :
    PoolInitHeap γm γh pl k pa sa =
      (MallocngHeapP (InitHeapPred k) γh pl pa sa ∗
        ghostDfracBytes γm .full ModeTag.plain.encode) := by
  unfold PoolInitHeap PoolInitHeapCore
  rw [MallocngHeapP_eq_errno_sep]
  ac_rfl

theorem PoolInitHeapCore_mono {γm γh : GName} {pl : LinkPlacement}
    {k pa pa' sa sa' : Nat} (hp : pa' ≤ pa) (hs : sa' ≤ sa) :
    PoolInitHeapCore γm γh pl k pa sa ⊢ PoolInitHeapCore γm γh pl k pa' sa' :=
  sepConj_mono_right _ (MallocngHeapCoreP_mono (initHeapPred_shiftMono k) hp hs)

theorem PoolInitHeapCore_step12 (γm γh : GName) (pl : LinkPlacement) (pa sa : Nat) :
    PoolInitHeapCore γm γh pl 1 pa sa ⊢ PoolInitHeapCore γm γh pl 2 pa sa :=
  sepConj_mono_right _ (MallocngHeapCoreP_imp fun _ _ _ _ ⟨hcw, htot, hma, hsurp⟩ =>
    ⟨hcw, by omega, fun _ => hma (Nat.le_refl 1), hsurp⟩)

theorem PoolInitHeapCore_to_modeHeapCore (γm γh : GName) (pl : LinkPlacement) (k pa sa : Nat) :
    PoolInitHeapCore γm γh pl k pa sa ⊢ PoolModeHeapCore γm γh pl pa sa := by
  unfold PoolInitHeapCore PoolModeHeapCore
  refine Entails.trans ?_ (sepExists_intro
    (fun tag : ModeTag => ghostDfracBytes γm (.own Qp.half) tag.encode ∗
      MallocngHeapCoreP tag.pred γh pl pa sa) ModeTag.plain)
  rw [ghostDfracBytes_full_eq_halves]
  exact sepConj_mono (sepConj_elim_left _ _)
    (MallocngHeapCoreP_imp fun _ _ _ _ _ => trivial)

theorem mkPoolMallocngIface_init_heapCore0 (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ Pure.MAX_HEAP_PHYS_INIT) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlots slotsInit) ⊢
      |==> ∃ₛ γm : GName, ∃ₛ γh : GName,
        PoolInitHeapCore γm γh pl 0 physInit slotsInit := by
  have hctx_bss :
      BssDataAtomInit malloc_contextAtom pl =
        ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) := rfl
  have hlock_bss :
      BssDataAtomInit malloc_lockAtom pl =
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 := rfl
  have hrep_bss :
      BssDataAtomInit malloc_replacedAtom pl =
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 := rfl
  unfold MallocngGlobalsInit
  rw [hctx_bss, hlock_bss, hrep_bss]
  simp only [sepConj_assoc]
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        (brkOwn brk0 brk0 ∗ (physMem physInit ∗ vaSlots slotsInit))))
  change R ⊢ |==> ∃ₛ γm : GName, ∃ₛ γh : GName, PoolInitHeapCore γm γh pl 0 physInit slotsInit
  have hpair : R ⊢ |==>
      ((∃ₛ γm, ghostDfracBytes γm .full ModeTag.plain.encode) ∗
        (∃ₛ γh, MallocngHeapCoreP (InitHeapPred 0) γh pl physInit slotsInit)) := by
    refine Entails.trans (by rw [← emp_sepConj R]; exact Entails.refl _) ?_
    exact Entails.trans
      (sepConj_mono (ghostDfracBytes_alloc ModeTag.plain.encode)
        (MallocngHeapCoreP_init pl brk0 physInit slotsInit hmin hbrk hphys
          (initHeapPred_zero_empty brk0 physInit slotsInit)))
      (bupd_sepConj _ _)
  refine Entails.trans hpair (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γm => ?_
  rw [sepExists_sepConj_right]
  exact Entails.rfl

/-- Allocator-level `malloc(req)` startup-step `AbiSpec` (`initHeap k → initHeap (k + 1)`). -/
def mallocInitStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    initHeap (k + 1) (physAvail - Pure.mallocPhysCost req)
      (slotsAvail - Pure.mallocSlotsCost req)

theorem malloc_init_step_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γm γh : GName) (k pa sa : Nat) (hk : k < 2) :
    AbiCallOk onExit (pl.symAddr "malloc")
      (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
      (mallocInitStepSpec (PoolInitHeap γm γh pl) (MallocngBlock γh) k pa sa 4880) := by
  let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx := (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
  have hk5 : k ≤ 5 := by omega
  refine abiCallOk_frame_conseq (ghostDfracBytes γm .full ModeTag.plain.encode)
    (malloc_pq_sym_ok (ctx := ctx) (P := InitHeapPred k) (Q := InitHeapPred (k + 1)) (γ := γh)
      hpl deps Entails.rfl pa sa
      (fun _ _ _ _ _ _ _ h1 hlt hpc _ hinv _ hP hstep =>
        initHeapPred_step_slotted hk5 h1 hlt hpc hinv hP hstep)
      (fun _ _ _ _ _ _ _ _ hge _ hpc _ hinv _ hP hstep =>
        initHeapPred_step_mmap hk5 hge hpc hinv hP hstep))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [mallocInitStepSpec, mallocStepSpec, mallocNonOomSpec, AbiSpec.frame]
      rw [PoolInitHeap_eq_token_sep]; sep_perm)
    (fun rb rb' => by
      dsimp only [mallocInitStepSpec, mallocStepSpec, mallocNonOomSpec, AbiSpec.frame]
      rw [PoolInitHeap_eq_token_sep]; sep_perm)

theorem realloc_init2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γm γh : GName) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc")
      (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
      (reallocGrowSpec (PoolInitHeap γm γh pl 2) (MallocngBlock γh) ptr bs oldReq pa sa 4960) := by
  let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx := (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
  have hcode_wrap_r : ctx ⊢ CodeAtomLoaded reallocAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeb5048_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : ctx ⊢ deps.Ctx := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans
      (show ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
        dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx
  refine abiCallOk_frame_conseq (ghostDfracBytes γm .full ModeTag.plain.encode)
    (realloc_grow_pq_sym_ok (ctx := ctx) (P := InitHeapPred 2) (Q := InitHeapPred 3) (γ := γh)
      hpl deps (initHeapPred_shiftMono 2) hcode_wrap_r hcode_lr hsc_ro hdeb5048_ro hdeps_ctx
      (fun pa' sa' => libc_malloc_impl_pq_sym_ok (ctx := ctx) (P := InitHeapPred 2)
        (Q := InitHeapPred 3) (γ := γh)
        hpl deps Entails.rfl pa' sa'
        (fun _ _ _ _ _ _ _ h1 hlt hpc _ hinv _ hP hstep =>
          initHeapPred_step_slotted (by decide) h1 hlt hpc hinv hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc _ hinv _ hP hstep =>
          initHeapPred_step_mmap (by decide) hge hpc hinv hP hstep))
      (fun p r pa' sa' => libc_free_block_pq_sym_ok (ctx := ctx) (P := InitHeapPred 3)
        (Q := InitHeapPred 2) (γ := γh)
        hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx p r pa' sa'
        (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost =>
          initHeapPred_free_3_to_2 hgPos hidx hinv hP hsl hpost))
      ptr bs oldReq pa sa
      (fun _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hsc48 hle _ hnew_thr hphys _ =>
        initHeapPred_inplace hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys)
      (fun _ _ _ _ _ _ _ hgPos hidx0 _ _ hinv _ hP hsl0 hsc63 _ hnp_eq _ hthr _ _ _ _ _ _ =>
        initHeapPred_mremap hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [reallocGrowSpec]; rw [PoolInitHeap_eq_token_sep]; sep_perm)
    (fun rb rb' => by
      dsimp only [reallocGrowSpec]; rw [PoolInitHeap_eq_token_sep]; sep_perm)

/-- `ErrnoOwn`-free `SwissTable` allocator pool ownership (`TablePoolCore`). -/
def TablePoolCore (γm γh : GName) (pl : LinkPlacement)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : SepProp :=
  ghostDfracBytes γm .full ModeTag.plain.encode ∗
  MallocngHeapCoreP (PoolStatePred netBudget liveUsed liveTables sc) γh pl 0 0

/-- Full `SwissTable` allocator pool ownership (`ErrnoOwn ∗ TablePoolCore`). -/
def TablePool (γm γh : GName) (pl : LinkPlacement)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : SepProp :=
  ErrnoOwn ∗ TablePoolCore γm γh pl netBudget liveUsed liveTables sc

/-- One-shot `Stdout` `LineWriter` borrow token paired with `PoolModeHeapCore`. -/
def TableStdoutBorrow (γm : GName) (nb lu lt pa sa : Nat) : SepProp :=
  ⌜pa = 180224 ∧ sa = 32⌝ ∗
  ∃ₛ (e0 gidLo bStart : Nat),
    ghostDfracBytes γm (.own Qp.half) (ModeTag.borrow e0 gidLo bStart nb lu lt).encode

theorem TablePool_eq_errno_sep (γm γh : GName) (pl : LinkPlacement)
    (nb lu lt : Nat) (sc : Bool) :
    TablePool γm γh pl nb lu lt sc = (ErrnoOwn ∗ TablePoolCore γm γh pl nb lu lt sc) := rfl

theorem TablePool_eq_token_sep (γm γh : GName) (pl : LinkPlacement)
    (nb lu lt : Nat) (sc : Bool) :
    TablePool γm γh pl nb lu lt sc =
      (MallocngHeapP (PoolStatePred nb lu lt sc) γh pl 0 0 ∗
        ghostDfracBytes γm .full ModeTag.plain.encode) := by
  unfold TablePool TablePoolCore
  rw [MallocngHeapP_eq_errno_sep]
  ac_rfl

theorem TablePoolCore_mono {γm γh : GName} {pl : LinkPlacement}
    {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb) :
    TablePoolCore γm γh pl nb lu lt sc ⊢ TablePoolCore γm γh pl nb' lu lt sc :=
  sepConj_mono_right _ (MallocngHeapCoreP_imp fun _ _ _ _ h => poolStatePred_mono hle h)

theorem poolCore_of_initHeapCore (γm γh : GName) (pl : LinkPlacement) (netBudget : Nat) :
    PoolInitHeapCore γm γh pl 2 (Pure.HASHBROWN_POOL_OVERHEAD + netBudget) 2048 ⊢
      |==> TablePoolCore γm γh pl netBudget 0 0 true := by
  refine Entails.trans ?_ (bupd_intro _)
  exact sepConj_mono_right _ (MallocngHeapCoreP_rebudget fun st pe1 se1 hinv hP =>
    ⟨Pure.HASHBROWN_POOL_OVERHEAD + netBudget + pe1, 2048 + se1,
      by omega, by omega, poolStatePred_of_initHeap2 hinv hP⟩)

theorem modeHeapCore_of_tablePoolCore (γm γh : GName) (pl : LinkPlacement)
    (netBudget : Nat) (sc : Bool) :
    TablePoolCore γm γh pl netBudget 0 0 sc ⊢
      |==> PoolModeHeapCore γm γh pl netBudget 64 := by
  refine Entails.trans ?_ (bupd_intro _)
  unfold TablePoolCore PoolModeHeapCore
  refine Entails.trans ?_ (sepExists_intro
    (fun tag : ModeTag => ghostDfracBytes γm (.own Qp.half) tag.encode ∗
      MallocngHeapCoreP tag.pred γh pl netBudget 64) ModeTag.plain)
  rw [ghostDfracBytes_full_eq_halves]
  refine sepConj_mono (sepConj_elim_left _ _) ?_
  exact MallocngHeapCoreP_rebudget fun _ pe1 se1 hinv hP =>
    let ⟨hnb, h64⟩ := poolStatePred_to_plain_budgets hinv hP
    ⟨pe1 - netBudget, se1 - 64, by omega, by omega, trivial⟩

theorem borrow_stdout_modeHeapCore (γm γh : GName) (pl : LinkPlacement) (nb lu lt : Nat) :
    TablePoolCore γm γh pl nb lu lt true ⊢ |==> ∃ₛ pa sa,
      ⌜Pure.mallocPhysCost 1024 ≤ pa ∧ Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
      PoolModeHeapCore γm γh pl pa sa ∗
      TableStdoutBorrow γm nb lu lt pa sa := by
  unfold TablePoolCore MallocngHeapCoreP
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun st => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun pe1 => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun se1 => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun retiredIds => ?_
  rw [← sepConj_assoc, sepConj_comm (ghostDfracBytes _ _ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hinv, hcap0, hP⟩ => ?_
  obtain ⟨e0, gidLo, hpe_ge, hse_ge, hB⟩ := borrowPred_of_poolStatePred hinv hP
  let tag : ModeTag := ModeTag.borrow e0 gidLo st.nextGroupId nb lu lt
  have hupd : ghostDfracBytes γm .full ModeTag.plain.encode ⊢
      |==> ghostDfracBytes γm .full tag.encode :=
    ghostDfracBytes_update γm ModeTag.plain.encode tag.encode
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r _ _)) (bupd_mono ?_)
  rw [ghostDfracBytes_full_eq_halves]
  refine Entails.trans ?_ (sepExists_intro _ 180224)
  refine Entails.trans ?_ (sepExists_intro _ 32)
  have h1024 : Pure.mallocPhysCost 1024 ≤ 180224 ∧ Pure.mallocSlotsCost 1024 ≤ 32 := by decide
  refine pure_sepConj_intro_left h1024 ?_
  have hp_eq : 180224 + (pe1 - 180224) = 0 + pe1 := by omega
  have hs_eq : 32 + (se1 - 32) = 0 + se1 := by omega
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      180224 + (pe1 - 180224) ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  unfold PoolModeHeapCore TableStdoutBorrow
  have hcore :
      (ghostDfracBytes γm (.own Qp.half) tag.encode ∗
        (ghostNatMapAuth γh st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γh aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList groupSep st.groups ∗
          physMem (0 + pe1) ∗
          vaSlots (0 + se1))) ⊢
      ∃ₛ t : ModeTag,
        ghostDfracBytes γm (.own Qp.half) t.encode ∗
        MallocngHeapCoreP t.pred γh pl 180224 32 := by
    refine Entails.trans ?_ (sepExists_intro
      (fun t : ModeTag => ghostDfracBytes γm (.own Qp.half) t.encode ∗
        MallocngHeapCoreP t.pred γh pl 180224 32) tag)
    refine sepConj_mono_right _ ?_
    unfold MallocngHeapCoreP
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ (pe1 - 180224))
    refine Entails.trans ?_ (sepExists_intro _ (se1 - 32))
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    rw [← hp_eq, ← hs_eq]
    exact pure_sepConj_intro_left ⟨hinv, hcap', hB⟩ Entails.rfl
  have hbor :
      ghostDfracBytes γm (.own Qp.half) tag.encode ⊢
      ⌜180224 = 180224 ∧ 32 = 32⌝ ∗
      ∃ₛ (e' g' b' : Nat),
        ghostDfracBytes γm (.own Qp.half) (ModeTag.borrow e' g' b' nb lu lt).encode := by
    refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ e0)
    refine Entails.trans ?_ (sepExists_intro _ gidLo)
    exact sepExists_intro
      (fun b' : Nat => ghostDfracBytes γm (.own Qp.half) (ModeTag.borrow e0 gidLo b' nb lu lt).encode)
      st.nextGroupId
  refine Entails.trans (by sep_perm) (sepConj_mono hcore hbor)

theorem return_stdout_modeHeapCore (γm γh : GName) (pl : LinkPlacement)
    (nb lu lt pa sa : Nat) :
    PoolModeHeapCore γm γh pl (pa - Pure.mallocPhysCost 1024) (sa - Pure.mallocSlotsCost 1024) ∗
      TableStdoutBorrow γm nb lu lt pa sa ⊢
      |==> TablePoolCore γm γh pl nb lu lt false := by
  unfold TableStdoutBorrow
  rw [← sepConj_assoc, sepConj_comm (PoolModeHeapCore _ _ _ _ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
  subst hpa; subst hsa
  have hc_p : 180224 - Pure.mallocPhysCost 1024 = 0 := by decide
  have hc_s : 32 - Pure.mallocSlotsCost 1024 = 0 := by decide
  rw [hc_p, hc_s]
  unfold PoolModeHeapCore
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun tag => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun e0 => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun gidLo => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bStart => ?_
  let tagB : ModeTag := ModeTag.borrow e0 gidLo bStart nb lu lt
  refine Entails.trans
    (show ((ghostDfracBytes γm (.own Qp.half) tag.encode ∗
        MallocngHeapCoreP tag.pred γh pl 0 0) ∗
      ghostDfracBytes γm (.own Qp.half) tagB.encode) ⊢
      (ghostDfracBytes γm (.own Qp.half) tagB.encode ∗
        (ghostDfracBytes γm (.own Qp.half) tag.encode ∗
          MallocngHeapCoreP tag.pred γh pl 0 0)) by sep_perm) ?_
  rw [← sepConj_assoc]
  have hag : (ghostDfracBytes γm (.own Qp.half) tagB.encode ∗
      ghostDfracBytes γm (.own Qp.half) tag.encode) ⊢ ⌜tagB.encode = tag.encode⌝ :=
    ghostDfracBytes_agree γm (.own Qp.half) (.own Qp.half) tagB.encode tag.encode
  refine Entails.trans (sepConj_mono_left _ (assert_pure_left hag)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun heq => ?_
  have htag : tag = tagB := (ModeTag.encode_injective heq).symm
  subst htag
  rw [← ghostDfracBytes_full_eq_halves]
  unfold TablePoolCore
  refine Entails.trans
    (sepConj_mono (ghostDfracBytes_update γm tagB.encode ModeTag.plain.encode)
      (MallocngHeapCoreP_imp fun _ _ _ _ hB => poolStatePred_of_borrowPred hB))
    (bupd_frame_r _ _)

/-- Allocator-level `malloc(req)` `AbiSpec` over `TablePool` (`IsSwissTableReq req`, `lt < 2`,
    `lu + tableAllocCost req ≤ nb`). -/
def mallocTableSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜Pure.IsSwissTableReq req ∧ liveTables < 2 ∧ liveUsed + Pure.tableAllocCost req ≤ netBudget⌝ ∗
    pool netBudget liveUsed liveTables sc
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTables + 1) sc

/-- Allocator-level `free(ptr)` `AbiSpec` over `TablePool`. -/
def freeTableSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      Pure.IsSwissTableReq req ∧
      1 ≤ liveTables ∧
      Pure.tableAllocCost req ≤ liveUsed ∧
      liveUsed ≤ netBudget⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool netBudget liveUsed liveTables sc
  post := fun _rb _rb' =>
    pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc

theorem malloc_table_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γm γh : GName) (nb lu lt : Nat) (sc : Bool) :
    AbiCallOk onExit (pl.symAddr "malloc")
      (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
      (mallocTableSpec (TablePool γm γh pl) (MallocngBlock γh) nb lu lt sc 4880) := by
  let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx := (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
  let reqPre := fun req : Nat => Pure.IsSwissTableReq req ∧ lt < 2 ∧ lu + Pure.tableAllocCost req ≤ nb
  refine abiCallOk_frame_conseq (ghostDfracBytes γm .full ModeTag.plain.encode)
    (malloc_pool_step_sym_ok (ctx := ctx) (reqPre := reqPre)
      (P := PoolStatePred nb lu lt sc)
      (Q := fun req => PoolStatePred nb (lu + Pure.tableAllocCost req) (lt + 1) sc)
      (γ := γh)
      hpl deps Entails.rfl
      (fun req h => ⟨Nat.le_trans (by decide) (Pure.isSwissTableReq_bounds h.1).1,
        (Pure.isSwissTableReq_bounds h.1).2⟩)
      (fun _ _ _ _ _ hrpre hlt hinv hP hch =>
        poolStatePred_malloc_slotted_pre hrpre hlt hinv hP hch)
      (fun _ _ _ _ _ _ _ hrpre hlt hinv _ hP hstep =>
        poolStatePred_malloc_slotted_post hrpre hlt hinv hP hstep)
      (fun _ _ _ _ hrpre hge hinv hP =>
        poolStatePred_malloc_mmap_pre hrpre hge hinv hP)
      (fun _ _ _ _ _ _ _ _ hrpre hge hinv _ hP hstep =>
        poolStatePred_malloc_mmap_post hrpre hge hinv hP hstep))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [mallocTableSpec, mallocPoolStepSpec, reqPre]
      rw [TablePool_eq_token_sep]; sep_perm)
    (fun rb rb' => by
      dsimp only [mallocTableSpec, mallocPoolStepSpec]
      rw [TablePool_eq_token_sep]; sep_perm)

theorem free_table_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γm γh : GName) (ptr : BitVec 64) (req nb lu lt : Nat) (sc : Bool) :
    AbiCallOk onExit (pl.symAddr "free")
      (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
      (freeTableSpec (TablePool γm γh pl) (MallocngBlock γh) ptr req nb lu lt sc 1680) := by
  let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx := (mkPoolMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γm γh).Ctx
  have hcode_wrap_f : ctx ⊢ CodeAtomLoaded freeAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : ctx ⊢ deps.Ctx := by
    dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans
      (show ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
        dsimp only [ctx, mkPoolMallocngIface]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeTableSpec]
  refine Reaches.assert_pure
    (φ := Pure.IsSwissTableReq req ∧ 1 ≤ lt ∧ Pure.tableAllocCost req ≤ lu ∧ lu ≤ nb)
    (by
      refine Entails.trans
        (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_left _ _)
              (pure_elim fun h => pure_intro h.2.2)))))
    fun hpre_req => ?_
  have hok : AbiCallOk onExit (pl.symAddr "free") ctx
      (freeTableSpec (TablePool γm γh pl) (MallocngBlock γh) ptr req nb lu lt sc 1680) :=
    abiCallOk_frame_conseq
      (ghostDfracBytes γm .full ModeTag.plain.encode)
      (free_pool_step_sym_ok (ctx := ctx) (P := PoolStatePred nb lu lt sc)
        (Q := PoolStatePred nb (lu - Pure.tableAllocCost req) (lt - 1) sc)
        (γ := γh)
        hpl deps hcode_wrap_f hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req
        (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost =>
          poolStatePred_free_post hgPos hidx hpre_req hinv hP hsl hpost))
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [freeTableSpec]
        rw [TablePool_eq_token_sep]
        refine pure_sepConj_elim_left fun h => ?_
        have hp : rb.x0 = ptr ∧ ptr ≠ 0#64 := ⟨h.1, h.2.1⟩
        sep_frame)
      (fun _rb _rb' => by
        dsimp only [freeTableSpec]; rw [TablePool_eq_token_sep]; sep_perm)
  exact hok rb0 1680 hsp0 (Nat.le_refl _)

end VerifiedLibraries.Mallocng

end
