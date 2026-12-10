/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapMid

/-!
# Root `mmap` Preparation Helpers (`AllocSlotNewMmapPrep`)

Spatial page-splitting, context-frame splitting, active-ring head lookup, and bitmask/clamping
helpers for `AllocSlotNewMmap`:
- `rootMmap_page_props` & `zeroPage_to_newGroupSep`: page-length bounds and splitting zero-filled
  `mmap` pages into uninitialized group header, `cnt` free slots (`[slot - 4] = 0#8`), group end
  canary `[endAll] = 0#8`, uninitialized page tail, and `anonRange`.
- `mallocCtxMmapFrameSep`, `allocMetaStateSep_eq_mmap_split`, `mallocCtxMmapFrameSep_set_mc`,
  and `activeHeadMetaAddr_insertRoot`.
- `mask12_getLsbD`, `mask52hi_getLsbD`, and `clamp_active_bv`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Page-Length Bounds & Zero-Page Spatial Splitting -/

private theorem pageAlignUp_mono {a b : Nat} (h : a ≤ b) :
    Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

private theorem pageAlignUp_of_aligned {a : Nat} (ha : a % 4096 = 0) :
    Arm64.pageAlignUp a = a := by
  unfold Arm64.pageAlignUp
  change ((a + 4095) / 4096) * 4096 = a
  omega

theorem rootMmap_page_props {sc req cnt pgLen : Nat}
    (hpre : RootMmapPre sc req cnt pgLen) (hreq_lt : req < Pure.MMAP_THRESHOLD) :
    let mapPages := pgLen / 4096
    let s := Pure.groupStride sc (cnt - 1) mapPages
    pgLen % 4096 = 0 ∧
    mapPages * 4096 = pgLen ∧
    0 < mapPages ∧
    mapPages ≤ 256 ∧
    mapPages < 2 ^ 52 ∧
    0 < pgLen ∧
    pgLen ≤ 1048576 ∧
    Arm64.pageAlignUp pgLen = pgLen ∧
    pgLen + 4096 ≤ Pure.allocSlotPhysNeed sc req ∧
    16 ≤ s ∧
    16 + cnt * s ≤ pgLen := by
  rcases hpre with ⟨hsc7, hsc, hcnt1, hcnt32, hbranch⟩
  have hm_thresh : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hmod : pgLen % 4096 = 0 := by
    rcases hbranch with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
      · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hmp_mul : (pgLen / 4096) * 4096 = pgLen := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hpg_bounds : 4096 ≤ pgLen ∧ pgLen ≤ 1048576 := by
    rcases hbranch with ⟨hprod, rfl, _⟩ | ⟨_, _, rfl⟩
    · have h1m : cnt * Pure.sizeClassStride sc + 16 ≤ 1048576 := by
        have h16 : Pure.sizeClassStride sc % 16 = 0 :=
          (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val % 16 = 0) ⟨sc, hsc⟩
        have hm : (cnt * Pure.sizeClassStride sc) % 16 = 0 := by rw [Nat.mul_mod, h16, Nat.mul_zero]
        omega
      have hpos : 1 ≤ cnt * Pure.sizeClassStride sc + 16 := by omega
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpg_id : Arm64.pageAlignUp pgLen = pgLen :=
    pageAlignUp_of_aligned hmod
  have hphys : pgLen + 4096 ≤ Pure.allocSlotPhysNeed sc req := by
    unfold Pure.allocSlotPhysNeed
    split
    · next hle24 =>
      rcases hbranch with ⟨_, rfl, _⟩ | ⟨_, h28, _⟩
      · have h24_max : 32 * Pure.sizeClassStride sc + 16 ≤ 81424 :=
          (by decide : ∀ s : Fin 25, 32 * Pure.sizeClassStride s.val + 16 ≤ 81424) ⟨sc, by omega⟩
        have hle_c : cnt * Pure.sizeClassStride sc + 16 ≤ 81424 := by
          have := Nat.mul_le_mul_right (Pure.sizeClassStride sc) hcnt32; omega
        have hpg_81k : Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16) ≤ 81920 := by
          unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
        omega
      · omega
    · next hgt24 =>
      have hle_max : pgLen ≤ Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) := by
        rcases hbranch with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩
        · refine pageAlignUp_mono (Nat.le_trans ?_ (Nat.le_max_right _ _))
          have := Nat.mul_le_mul_right (Pure.sizeClassStride sc) hcnt32; omega
        · exact pageAlignUp_mono (Nat.le_max_left _ _)
      have h1 : pgLen + 4096 ≤ 1081344 := by omega
      have h2 : pgLen + 4096 ≤ 16384 + Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) := by omega
      exact Nat.le_min.mpr ⟨h1, h2⟩
  have hs_props : 16 ≤ Pure.groupStride sc (cnt - 1) (pgLen / 4096) ∧
      16 + cnt * Pure.groupStride sc (cnt - 1) (pgLen / 4096) ≤ pgLen := by
    unfold Pure.groupStride; simp only [hsc, ↓reduceIte]
    by_cases hc1 : cnt = 1
    · subst hc1
      have hmp_pos : 0 < pgLen / 4096 := by omega
      simp [hmp_pos, hmp_mul]; omega
    · have hne0 : (cnt - 1 == 0) = false := by simp; omega
      simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hstr_ge := (Pure.sizeClassStride_bounds hsc).1
      rcases hbranch with ⟨_, rfl, _⟩ | ⟨hc1', _, _⟩
      · refine ⟨hstr_ge, ?_⟩
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      · exact absurd hc1' hc1
  exact ⟨hmod, hmp_mul, by omega, by omega, by omega, by omega, hpg_bounds.2,
    hpg_id, hphys, hs_props.1, hs_props.2⟩

private theorem replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem zeroSlots_bupd (g : Pure.GroupDesc) (hs : 16 ≤ g.stride) :
    ∀ (n idx : Nat),
      g.groupAddr.toNat + 12 + (idx + n) * g.stride < 2 ^ 64 →
      ptsTo (g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride)) .full (List.replicate (n * g.stride) 0#8) ⊢
        |==> sepList (slotSep g) ((List.replicate n (Pure.SlotStatus.free none)).zipIdx idx) := by
  intro n
  induction n with
  | zero =>
    intro idx _
    simp only [Nat.zero_mul, List.replicate, List.zipIdx, sepList_nil, ptsTo_nil]
    exact bupd_intro emp
  | succ m ih =>
    intro idx hbnd
    have hmul_split : (m + 1) * g.stride = 1 + (3 + ((g.stride - 4) + m * g.stride)) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hrep : List.replicate ((m + 1) * g.stride) 0#8 =
        [0#8] ++ (List.replicate 3 0#8 ++ (List.replicate (g.stride - 4) 0#8 ++ List.replicate (m * g.stride) 0#8)) := by
      rw [hmul_split, replicate_add, replicate_add, replicate_add]; rfl
    let base := g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride)
    have hbase_nat : base.toNat = g.groupAddr.toNat + (12 + idx * g.stride) := by
      dsimp only [base]
      have : (idx + (m + 1)) * g.stride = idx * g.stride + (m + 1) * g.stride := Nat.add_mul idx (m + 1) g.stride
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 12 + idx * g.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + idx * g.stride) < 2 ^ 64)]
    have hslot_eq : g.slotAddr idx = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride) := rfl
    have hslot_nat : (g.slotAddr idx).toNat = g.groupAddr.toNat + (16 + idx * g.stride) := by
      rw [hslot_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (idx + (m + 1)) * g.stride = idx * g.stride + (m + 1) * g.stride := Nat.add_mul idx (m + 1) g.stride
      rw [Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]
    have hsub4 : g.slotAddr idx - 4#64 = base := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ (g.slotAddr idx).toNat; omega)),
          hslot_nat, hbase_nat]
      change g.groupAddr.toNat + (16 + idx * g.stride) - 4 = g.groupAddr.toNat + (12 + idx * g.stride)
      omega
    have hsub3 : g.slotAddr idx - 3#64 = base + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ (g.slotAddr idx).toNat; omega)),
          BitVec.toNat_add, hslot_nat, hbase_nat]
      change g.groupAddr.toNat + (16 + idx * g.stride) - 3 =
        (g.groupAddr.toNat + (12 + idx * g.stride) + 1) % 2 ^ 64
      have : (idx + (m + 1)) * g.stride = idx * g.stride + (m + 1) * g.stride := Nat.add_mul idx (m + 1) g.stride
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hslot_add : g.slotAddr idx = (base + 1#64) + 3#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hsub3, BitVec.sub_add_cancel]
    have hnext_addr : g.slotAddr idx + BitVec.ofNat 64 (g.stride - 4) =
        g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := by
      apply BitVec.eq_of_toNat_eq
      have : (idx + (m + 1)) * g.stride = idx * g.stride + (m + 1) * g.stride := Nat.add_mul idx (m + 1) g.stride
      have : (idx + 1) * g.stride = idx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
      rw [BitVec.toNat_add, BitVec.toNat_add, hslot_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hl_all : (idx + (m + 1)) * g.stride = idx * g.stride + g.stride + m * g.stride := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [hrep]
    change ptsTo base .full _ ⊢ _
    rw [ptsTo_append (by simp; omega),
        show base + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = base + 1#64 from rfl,
        ptsTo_append (by simp; omega),
        show (base + 1#64) + BitVec.ofNat 64 (List.replicate 3 0#8).length = g.slotAddr idx by
          rw [List.length_replicate, ← hslot_add],
        ptsTo_append (by simp; omega),
        show g.slotAddr idx + BitVec.ofNat 64 (List.replicate (g.stride - 4) 0#8).length =
          g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) by
          rw [List.length_replicate, hnext_addr],
        ← hsub3, ← hsub4]
    simp only [List.replicate_succ, List.zipIdx_cons, sepList_cons]
    rw [show slotSep g (Pure.SlotStatus.free none, idx) =
      (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
       ptsToUninit (g.slotAddr idx - 3#64) 3 ∗
       ptsToUninit (g.slotAddr idx) (g.stride - 4)) from rfl]
    have hu3 := ptsTo_uninit_of_full (g.slotAddr idx - 3#64) (List.replicate 3 0#8)
    have hus := ptsTo_uninit_of_full (g.slotAddr idx) (List.replicate (g.stride - 4) 0#8)
    simp only [List.length_replicate] at hu3 hus
    have hih := ih (idx + 1) (by
      have : (idx + 1 + m) = idx + (m + 1) := by omega
      rw [this]; exact hbnd)
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono hu3
      (Entails.trans (sepConj_mono hus hih) (bupd_sepConj _ _))) (bupd_sepConj _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    sep_frame

theorem zeroPage_to_newGroupSep {vg : VaGranularity} (newG : Pure.GroupDesc)
    (hslots : newG.slots = List.replicate (newG.lastIdx + 1) (.free none))
    (hmp : 0 < newG.mapPages)
    (hs : 16 ≤ newG.stride)
    (hfit : 16 + (newG.lastIdx + 1) * newG.stride ≤ newG.mapPages * 4096)
    (hva : newG.groupAddr.toNat + newG.mapPages * 4096 ≤ USER_VA_LIMIT) :
    (ptsTo newG.groupAddr .full (List.replicate (newG.mapPages * 4096) 0#8) ∗
      anonRange newG.groupAddr (newG.mapPages * 4096) ∗
      vmaTokenAt vg newG.groupAddr (newG.mapPages * 4096)) ⊢
    |==> (ptsToUninit newG.groupAddr 8 ∗
          ptsToUninit (newG.groupAddr + 8#64) 1 ∗
          ptsToUninit (newG.groupAddr + 9#64) 3 ∗
          newGroupBodyTailSepAt vg newG) := by
  let cnt := newG.lastIdx + 1
  let mapBytes := newG.mapPages * 4096
  have hcnt_def : cnt = newG.lastIdx + 1 := rfl
  have hmb_def : mapBytes = newG.mapPages * 4096 := rfl
  let endAll := newG.groupAddr + BitVec.ofNat 64 (12 + cnt * newG.stride)
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hrep : List.replicate mapBytes 0#8 =
      List.replicate 8 0#8 ++ (List.replicate 1 0#8 ++ (List.replicate 3 0#8 ++
        (List.replicate (cnt * newG.stride) 0#8 ++
          ([0#8] ++ List.replicate (mapBytes - (13 + cnt * newG.stride)) 0#8)))) := by
    have hsplit : mapBytes = 8 + (1 + (3 + (cnt * newG.stride + (1 + (mapBytes - (13 + cnt * newG.stride)))))) := by
      rw [← hcnt_def, ← hmb_def] at hfit; omega
    conv => lhs; rw [hsplit]
    rw [replicate_add, replicate_add, replicate_add, replicate_add, replicate_add]
    rfl
  have ha8 : newG.groupAddr + BitVec.ofNat 64 (List.replicate 8 (0#8 : BitVec 8)).length =
      newG.groupAddr + 8#64 := rfl
  have ha9 : (newG.groupAddr + 8#64) + BitVec.ofNat 64 (List.replicate 1 (0#8 : BitVec 8)).length =
      newG.groupAddr + 9#64 := by rw [List.length_replicate]; bv_omega
  have ha12 : (newG.groupAddr + 9#64) + BitVec.ofNat 64 (List.replicate 3 (0#8 : BitVec 8)).length =
      newG.groupAddr + BitVec.ofNat 64 (12 + 0 * newG.stride) := by
    rw [List.length_replicate, Nat.zero_mul, Nat.add_zero]; bv_omega
  have hend : (newG.groupAddr + BitVec.ofNat 64 (12 + 0 * newG.stride)) +
      BitVec.ofNat 64 (List.replicate (cnt * newG.stride) (0#8 : BitVec 8)).length = endAll := by
    dsimp only [endAll]; rw [List.length_replicate, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [← hcnt_def, ← hmb_def] at hfit
    rw [Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cnt * newG.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 12 + cnt * newG.stride < 2 ^ 64)]
  change (ptsTo newG.groupAddr .full (List.replicate mapBytes 0#8) ∗
    (anonRange newG.groupAddr mapBytes ∗ vmaTokenAt vg newG.groupAddr mapBytes)) ⊢ _
  rw [← hcnt_def, ← hmb_def] at hfit; rw [← hmb_def] at hva
  rw [hrep, ptsTo_append (by simp; omega), ha8, ptsTo_append (by simp; omega), ha9,
      ptsTo_append (by simp; omega), ha12, ptsTo_append (by simp; omega), hend,
      ptsTo_append (by simp; omega),
      show endAll + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = endAll + 1#64 from rfl]
  unfold newGroupBodyTailSepAt
  simp only [hmp, ↓reduceIte, hslots]
  have hu0 := ptsTo_uninit_of_full newG.groupAddr (List.replicate 8 0#8)
  have hu8 := ptsTo_uninit_of_full (newG.groupAddr + 8#64) (List.replicate 1 0#8)
  have hu9 := ptsTo_uninit_of_full (newG.groupAddr + 9#64) (List.replicate 3 0#8)
  have hut := ptsTo_uninit_of_full (endAll + 1#64) (List.replicate (mapBytes - (13 + cnt * newG.stride)) 0#8)
  simp only [List.length_replicate] at hu0 hu8 hu9 hut
  by_cases htr : isTrimmedSingleMmapGroup newG = true
  · simp only [htr, ↓reduceIte]
    have htr_p : newG.sc < 48 ∧ newG.lastIdx = 0 ∧ 0 < newG.mapPages ∧
        newG.mapPages * 4096 - 16 < Pure.sizeClassStride newG.sc := by
      simpa [isTrimmedSingleMmapGroup] using htr
    have hstr_mp : newG.stride = mapBytes - 16 := by
      dsimp only [mapBytes]
      unfold Pure.GroupDesc.stride Pure.groupStride
      simp [htr_p.2.1, htr_p.2.2.1]
    have hcnt1 : cnt = 1 := by omega
    have hmul_eq : cnt * newG.stride = 4 + (mapBytes - 20) := by
      rw [hcnt1, Nat.one_mul, hstr_mp]; omega
    have h4 : ([0#8, 0#8] ++ leBytes16 0#16 : List (BitVec 8)) = List.replicate 4 0#8 := rfl
    have ha12_eq : newG.groupAddr + BitVec.ofNat 64 (12 + 0 * newG.stride) = newG.groupAddr + 12#64 := by
      simp only [Nat.zero_mul, Nat.add_zero]
    have ha16_eq : (newG.groupAddr + 12#64) +
        BitVec.ofNat 64 (([0#8, 0#8] ++ leBytes16 0#16 : List (BitVec 8))).length =
        newG.groupAddr + 16#64 := by
      rw [h4, List.length_replicate]; bv_omega
    have hrep_slot : List.replicate (cnt * newG.stride) 0#8 =
        ([0#8, 0#8] ++ leBytes16 0#16) ++ List.replicate (mapBytes - 20) 0#8 := by
      rw [hmul_eq, replicate_add, h4]
    rw [ha12_eq, hrep_slot,
        ptsTo_append (by rw [h4, List.length_replicate, List.length_replicate]; omega),
        ha16_eq]
    have hsl_id :
        (ptsTo (newG.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
          ptsTo (newG.groupAddr + 16#64) .full (List.replicate (mapBytes - 20) 0#8)) ⊢
        |==> (ptsTo (newG.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
          ptsTo (newG.groupAddr + 16#64) .full (List.replicate (mapBytes - 20) 0#8)) :=
      bupd_intro _
    change _ ⊢ |==> (ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
      ptsToUninit (newG.groupAddr + 9#64) 3 ∗
      ((ptsTo (newG.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (newG.groupAddr + 16#64) .full (List.replicate (mapBytes - 20) 0#8)) ∗
        (ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (mapBytes - (13 + cnt * newG.stride)) ∗
          anonRange newG.groupAddr mapBytes ∗ vmaTokenAt vg newG.groupAddr mapBytes)))
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hu0
      (Entails.trans (sepConj_mono hu8 (Entails.trans (sepConj_mono hu9
        (Entails.trans (sepConj_mono hsl_id (Entails.trans (sepConj_mono_right _ hut) (bupd_frame_l _ _)))
          (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    sep_frame
  · simp only [htr, Bool.false_eq_true, ↓reduceIte]
    have hsl := zeroSlots_bupd newG hs cnt 0 (by simp only [Nat.zero_add]; omega)
    change _ ⊢ |==> (ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
      ptsToUninit (newG.groupAddr + 9#64) 3 ∗
      (sepList (slotSep newG) ((List.replicate cnt (Pure.SlotStatus.free none)).zipIdx 0) ∗
        (ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (mapBytes - (13 + cnt * newG.stride)) ∗
          anonRange newG.groupAddr mapBytes ∗ vmaTokenAt vg newG.groupAddr mapBytes)))
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hu0
      (Entails.trans (sepConj_mono hu8 (Entails.trans (sepConj_mono hu9
        (Entails.trans (sepConj_mono hsl (Entails.trans (sepConj_mono_right _ hut) (bupd_frame_l _ _)))
          (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    sep_frame

/-! ## 2. Context Frame & Active-Ring Head Helpers for Root `mmap` -/

@[irreducible] def mallocCtxMmapFrameSep (pl : LinkPlacement) (st : Pure.MallocngState) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep ctxAddr st ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageSep ctxAddr st ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesSep ctxAddr st ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx

theorem allocMetaStateSep_eq_mmap_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (physB slotsB : Nat) :
    allocMetaStateSepAt vg pl st physB slotsB =
      (ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        physMem physB ∗ vaSlotsAt vg slotsB ∗ mallocCtxMmapFrameSep pl st) := by
  rw [allocMetaStateSep_eq_slotFields pl st physB slotsB]
  unfold mallocCtxTailSepAt mallocCtxMmapFrameSep; dsimp only; ac_rfl

theorem mallocCtxMmapFrameSep_set_mc (pl : LinkPlacement) (st : Pure.MallocngState) (mc' : Nat) :
    mallocCtxMmapFrameSep pl { st with mmapCounter := mc' } = mallocCtxMmapFrameSep pl st := by
  unfold mallocCtxMmapFrameSep; dsimp only
  let ca := pl.atomAddr malloc_contextAtom.id
  rw [mallocCtxHeadSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl rfl,
      mallocCtxMidSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl rfl,
      mallocCtxUsageSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl,
      mallocCtxUnmapSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl,
      mallocCtxBouncesSep_congr ca (st := st) (st' := { st with mmapCounter := mc' }) rfl]

theorem activeHeadMetaAddr_insertRoot {st : Pure.MallocngState} {sc : Nat} {newG : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hsc : sc < 48) (hgid : newG.groupId = st.nextGroupId) :
    let st' := Pure.insertRootMmapGroupState st sc newG
    activeHeadMetaAddr st' sc = newG.metaAddr ∧
    (∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) := by
  intro st'
  obtain ⟨hlen_act, hrings_wf⟩ := inv_activeRings_wf hinv
  have hwf_all := inv_groups_wf hinv
  have hnone_new : st.groups.find? (fun g => g.groupId == newG.groupId) = none := by
    rw [List.find?_eq_none]
    intro g hg; simp only [beq_iff_eq]
    have := (hwf_all g hg).1; omega
  constructor
  · unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD sc [] = [newG.groupId] := by
      dsimp only [st', Pure.insertRootMmapGroupState]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    rw [hget]; dsimp only [List.head?, st', Pure.insertRootMmapGroupState]
    rw [List.find?_append, hnone_new]; simp
  · intro i hi_ne
    unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD i [] = st.activeRings.getD i [] := by
      dsimp only [st', Pure.insertRootMmapGroupState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi_ne)]
    rw [hget]
    by_cases hi48 : i < 48
    · have hi_lt : i < st.activeRings.length := by omega
      have hget_i : st.activeRings.getD i [] = st.activeRings[i]'hi_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
      rw [hget_i]
      cases hhd : (st.activeRings[i]'hi_lt).head? with
      | none => rfl
      | some gid =>
        have hmem_ring : gid ∈ st.activeRings[i]'hi_lt := List.mem_of_head? hhd
        obtain ⟨g0, hg0_mem, hg0_id, _⟩ := (hrings_wf i hi_lt).2.1 gid hmem_ring
        have hfind_some : st.groups.find? (fun g => g.groupId == gid) = some g0 := by
          rw [← hg0_id]; exact find_gid_eq_some (inv_groups_nodup hinv).1 hg0_mem
        dsimp only [st', Pure.insertRootMmapGroupState]
        rw [List.find?_append, hfind_some]; rfl
    · have hget_out : st.activeRings.getD i [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget_out]; rfl

/-! ## 3. Bitmask & `active_idx` Clamping Helpers -/

theorem mask12_getLsbD (i : Nat) :
    (0xfff#64 : BitVec 64).getLsbD i = decide (i < 12) := by
  change (2 ^ 12 - 1 : Nat).testBit i = decide (i < 12)
  exact Nat.testBit_two_pow_sub_one 12 i

theorem mask52hi_getLsbD {i : Nat} (hi : i < 64) :
    (0xfffffffffffff000#64 : BitVec 64).getLsbD i = !decide (i < 12) := by
  have hnot : (0xfffffffffffff000#64 : BitVec 64) = ~~~0xfff#64 :=
    BitVec.eq_of_toNat_eq rfl
  rw [hnot, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, mask12_getLsbD]

theorem clamp_active_bv {sc cnt : Nat} (hsc : sc < 48) (hc1 : 1 ≤ cnt) (hc32 : cnt ≤ 32) :
    let udiv1 := (4080#64 : BitVec 64) / BitVec.ofNat 64 (Pure.sizeClassStride sc)
    let w1_sub := BitVec.truncate 32 udiv1 - 1#32
    let w20 := BitVec.truncate 32 (BitVec.ofNat 64 cnt)
    let w2 := w20 - 1#32
    let w1_lt := if BitVec.slt w1_sub w20 then w1_sub else w2
    let w1_ge := if !BitVec.slt w1_lt 0#32 then w1_lt else 0#32
    let act := Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)
    BitVec.zeroExtend 64 w1_ge = BitVec.ofNat 64 act ∧ act ≤ cnt - 1 := by
  refine ⟨?_, Nat.min_le_left _ _⟩
  exact (by decide : ∀ (s : Fin 48) (c : Fin 33), 1 ≤ c.val →
    let udiv1 := (4080#64 : BitVec 64) / BitVec.ofNat 64 (Pure.sizeClassStride s.val)
    let w1_sub := BitVec.truncate 32 udiv1 - 1#32
    let w20 := BitVec.truncate 32 (BitVec.ofNat 64 c.val)
    let w2 := w20 - 1#32
    let w1_lt := if BitVec.slt w1_sub w20 then w1_sub else w2
    let w1_ge := if !BitVec.slt w1_lt 0#32 then w1_lt else 0#32
    BitVec.zeroExtend 64 w1_ge =
      BitVec.ofNat 64 (Nat.min (c.val - 1) (4080 / Pure.sizeClassStride s.val - 1)))
    ⟨sc, hsc⟩ ⟨cnt, by omega⟩ hc1

/-! ## 4. Root `mmap` Small-Usage & `fastSmall` Choice Bounds -/

private abbrev swissRootProp (s cnt c : Nat) : Prop :=
  7 ≤ s →
  (Pure.isSwissSmallChainSc s = true ∨ s = 32) →
  2048 < cnt * Pure.sizeClassStride s + 16 →
  ((9 ≤ s ∧ s % 4 = 0 ∧ cnt = 7) ∨
    (9 ≤ s ∧ s % 4 = 1 ∧ cnt = 3) ∨
    (9 ≤ s ∧ s % 4 = 2 ∧ cnt = 5) ∨
    (s = 23 ∧ cnt = 2) ∨
    (27 ≤ s ∧ s % 4 = 3 ∧ cnt = 1)) →
  (c = cnt ∨ (s % 4 = 1 ∧ c = 2) ∨
    (s % 4 = 2 ∧ c = 3) ∨ (s % 4 = 0 ∧ (c = 3 ∨ c = 5))) →
  Pure.isSwissRetainedRootSc s = true ∧
  (Pure.isSwissSmallChainSc s = true → s ≤ 29) ∧
  2 ≤ c ∧
  (s % 4 = 0 ∨ s % 4 = 2 → 3 ≤ c) ∧
  Arm64.Process.pageAlignUp (c * Pure.sizeClassStride s + 16) ≤ Pure.maxSmallRootPhys s ∧
  (Pure.isSwissSmallChainSc s = true →
    Arm64.Process.pageAlignUp (c * Pure.sizeClassStride s + 16) ≤ 32768)

private theorem swiss_root_cnt_override_fin (s : Fin 33) (cnt c : Fin 8)
    (h7 : 7 ≤ s.val)
    (hsw : Pure.isSwissSmallChainSc s.val = true ∨ s.val = 32)
    (hgt : 2048 < cnt.val * Pure.sizeClassStride s.val + 16)
    (hrc : (9 ≤ s.val ∧ s.val % 4 = 0 ∧ cnt.val = 7) ∨
      (9 ≤ s.val ∧ s.val % 4 = 1 ∧ cnt.val = 3) ∨
      (9 ≤ s.val ∧ s.val % 4 = 2 ∧ cnt.val = 5) ∨
      (s.val = 23 ∧ cnt.val = 2) ∨
      (27 ≤ s.val ∧ s.val % 4 = 3 ∧ cnt.val = 1))
    (hov : c.val = cnt.val ∨ (s.val % 4 = 1 ∧ c.val = 2) ∨
      (s.val % 4 = 2 ∧ c.val = 3) ∨ (s.val % 4 = 0 ∧ (c.val = 3 ∨ c.val = 5))) :
    Pure.isSwissRetainedRootSc s.val = true ∧
    (Pure.isSwissSmallChainSc s.val = true → s.val ≤ 29) ∧
    2 ≤ c.val ∧
    (s.val % 4 = 0 ∨ s.val % 4 = 2 → 3 ≤ c.val) ∧
    Arm64.Process.pageAlignUp (c.val * Pure.sizeClassStride s.val + 16) ≤ Pure.maxSmallRootPhys s.val ∧
    (Pure.isSwissSmallChainSc s.val = true →
      Arm64.Process.pageAlignUp (c.val * Pure.sizeClassStride s.val + 16) ≤ 32768) := by
  have hall : ((List.range 33).all fun sv => (List.range 8).all fun cntv =>
      (List.range 8).all fun cv => decide (swissRootProp sv cntv cv)) = true := by decide
  have h1 := (List.all_eq_true.mp hall) s.val (List.mem_range.mpr s.isLt)
  have h2 := (List.all_eq_true.mp h1) cnt.val (List.mem_range.mpr cnt.isLt)
  have h3 := (List.all_eq_true.mp h2) c.val (List.mem_range.mpr c.isLt)
  exact of_decide_eq_true h3 h7 hsw hgt hrc hov

theorem allocSlot_root_fastSmall_cases {sc req cnt cnt' pgLen : Nat} {x5 : BitVec 64}
    {newG : Pure.GroupDesc}
    (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinUse : ∀ inUse < 8, ReachableSlotCnt sc inUse cnt → True)
    (hbounds : (sc ≤ 8 ∧ 4 ≤ cnt ∧ cnt ≤ 31) ∨
      (9 ≤ sc ∧ sc % 4 = 0 ∧ cnt ≤ 7 ∧ (sc ≤ 44 → cnt = 7)) ∨
      (9 ≤ sc ∧ sc % 4 = 1 ∧ cnt = 3) ∨
      (9 ≤ sc ∧ sc % 4 = 2 ∧ cnt = 5) ∨
      (sc = 23 ∧ cnt = 2) ∨
      (27 ≤ sc ∧ sc % 4 = 3 ∧ cnt = 1))
    (hgt2048 : 2048 < cnt * Pure.sizeClassStride sc + 16)
    (h39_x5 : 39 ≤ sc → x5 = 0#64)
    (hchoice : RootMmapChoice sc req cnt cnt' pgLen x5)
    (hpg_mod : pgLen % 4096 = 0) (hpg_pos : 0 < pgLen)
    (hng_sc : newG.sc = sc) (hng_li : newG.lastIdx = cnt' - 1)
    (hng_mp : newG.mapPages = pgLen / 4096) :
    let _ := hinUse
    (39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 →
      cnt' = 1 ∧ pgLen = Arm64.pageAlignUp (req + 20) ∧
      newG.sc = sc ∧ newG.lastIdx = 0 ∧
      newG.physBytes = Arm64.pageAlignUp (req + 20) ∧
      newG.stride < Pure.sizeClassStride sc) ∧
    ((Pure.isSwissSmallChainSc sc = true ∨ sc = 32) ∧
        Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20) →
      Pure.isSwissRetainedRootSc newG.sc = true ∧
      newG.sc ≤ 32 ∧
      (Pure.isSwissSmallChainSc sc = true → newG.sc ≤ 29) ∧
      1 ≤ newG.lastIdx ∧
      (newG.sc % 4 = 0 ∨ newG.sc % 4 = 2 → 2 ≤ newG.lastIdx) ∧
      Pure.sizeClassStride newG.sc ≤ newG.stride ∧
      pgLen ≤ Pure.maxSmallRootPhys sc ∧
      (Pure.isSwissSmallChainSc sc = true → pgLen ≤ 32768) ∧
      newG.physBytes ≤ Pure.maxSmallRootPhys newG.sc) ∧
    (sc = 36 ∧ Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20) →
      Pure.isSwissRetainedRootSc newG.sc = true ∧
      newG.sc = 36 ∧
      Pure.sizeClassStride 36 ≤ newG.stride ∧
      pgLen ≤ Pure.maxSmallRootPhys 36 ∧
      newG.physBytes ≤ Pure.maxSmallRootPhys 36 ∧
      (2 ≤ newG.lastIdx ∨
        (newG.lastIdx = 0 ∧ newG.physBytes = Arm64.pageAlignUp (req + 20)))) := by
  intro _
  have hmp_mul : newG.mapPages * 4096 = pgLen := by rw [hng_mp]; omega
  have hphys_eq : newG.physBytes = pgLen := hmp_mul
  have hmp_pos : 0 < newG.mapPages := by rw [hng_mp]; omega
  have hpag_eq : ∀ n, Arm64.Process.pageAlignUp n = Arm64.pageAlignUp n := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hsc39, _, hlt_str⟩
    have hcnt7 : cnt ≤ 7 := by
      rcases hbounds with ⟨_, _⟩ | ⟨_, _, hc7, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl⟩ <;> omega
    have hx5_0 := h39_x5 hsc39
    rcases hchoice with ⟨hnot, _⟩ | ⟨_, rfl, hpg⟩ | ⟨hge, _⟩
    · exact absurd ⟨hcnt7, hx5_0⟩ hnot
    · rw [hpag_eq] at hpg
      have hstr_eq : newG.stride = pgLen - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        rw [hng_sc, hng_li]; simp only [hsc, hmp_pos, decide_true, beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [hmp_mul]
      have hpg4096 : 4096 ≤ pgLen := by omega
      exact ⟨rfl, hpg, hng_sc, by rw [hng_li], hphys_eq.trans hpg, by omega⟩
    · rw [hpag_eq] at hge; omega
  · rintro ⟨hsw32, hge_str⟩
    have hsc32 : sc ≤ 32 := by
      rcases hsw32 with hsw | rfl
      · have h29 : sc ≤ 29 :=
          (by decide : ∀ s : Fin 48, Pure.isSwissSmallChainSc s.val = true → s.val ≤ 29) ⟨sc, hsc⟩ hsw
        omega
      · omega
    have hnot8 : ¬ sc ≤ 8 := by
      intro h8; rcases hsw32 with hsw | rfl
      · have hf : Pure.isSwissSmallChainSc sc = false :=
          (by decide : ∀ s : Fin 9, 7 ≤ s.val → Pure.isSwissSmallChainSc s.val = false) ⟨sc, by omega⟩ hsc7
        rw [hf] at hsw; nomatch hsw
      · omega
    have hstr9344 : Pure.sizeClassStride sc ≤ 9344 :=
      (by decide : ∀ s : Fin 33, Pure.sizeClassStride s.val ≤ 9344) ⟨sc, by omega⟩
    have hpg_req_lt : Arm64.Process.pageAlignUp (req + 20) < 16384 := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hc_ex : ∃ c, RootCntOverride sc cnt c ∧ cnt' = c ∧
        pgLen = Arm64.Process.pageAlignUp (c * Pure.sizeClassStride sc + 16) := by
      rcases hchoice with ⟨_, hce, hpg⟩ | ⟨hlt, _⟩ | ⟨_, ⟨c, hov, hc, hpg⟩ | ⟨h16k, _⟩⟩
      · exact ⟨cnt, Or.inl rfl, hce, hpg⟩
      · rw [hpag_eq] at hlt; omega
      · exact ⟨c, hov, hc, hpg⟩
      · omega
    obtain ⟨c, hov0, hc_eq, hpg⟩ := hc_ex
    have hov := hov0.untyped
    subst hc_eq
    have hrc_fin : (9 ≤ sc ∧ sc % 4 = 0 ∧ cnt = 7) ∨
        (9 ≤ sc ∧ sc % 4 = 1 ∧ cnt = 3) ∨
        (9 ≤ sc ∧ sc % 4 = 2 ∧ cnt = 5) ∨
        (sc = 23 ∧ cnt = 2) ∨
        (27 ≤ sc ∧ sc % 4 = 3 ∧ cnt = 1) := by
      rcases hbounds with ⟨h8, _⟩ | ⟨h9, hm0, _, h44⟩ | h1 | h2 | h23 | h27
      · exact absurd h8 hnot8
      · exact Or.inl ⟨h9, hm0, h44 (by omega)⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h23)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h27)))
    have hcnt_lt8 : cnt < 8 := by
      rcases hrc_fin with ⟨_, _, hc7⟩ | ⟨_, _, hc3⟩ | ⟨_, _, hc5⟩ | ⟨_, hc2⟩ | ⟨_, _, hc1⟩ <;> omega
    have hc_lt8 : cnt' < 8 := by
      rcases hov with hc0 | ⟨_, hc2⟩ | ⟨_, hc3⟩ | ⟨_, hc3 | hc5⟩ <;> omega
    obtain ⟨hret, hsw29, hc2, hmod_c3, hpg_max, hpg_32k⟩ :=
      swiss_root_cnt_override_fin ⟨sc, by omega⟩ ⟨cnt, hcnt_lt8⟩ ⟨cnt', hc_lt8⟩ hsc7 hsw32 hgt2048 hrc_fin hov
    dsimp only at hret hsw29 hc2 hmod_c3 hpg_max hpg_32k
    have hstr_multi : newG.stride = Pure.sizeClassStride sc := by
      unfold Pure.GroupDesc.stride; rw [hng_sc, hng_li]
      exact Pure.groupStride_multi_slot hsc (Or.inl (by omega))
    refine ⟨hng_sc ▸ hret, by omega, fun h => hng_sc ▸ hsw29 h, by omega,
      fun hm => by have := hmod_c3 (hng_sc ▸ hm); omega,
      by rw [hng_sc, hstr_multi]; exact Nat.le_refl _, hpg ▸ hpg_max, fun h => hpg ▸ hpg_32k h,
      by rw [hphys_eq, hng_sc, hpg]; exact hpg_max⟩
  · rintro ⟨rfl, hge_str⟩
    have hcnt7 : cnt = 7 := by
      rcases hbounds with ⟨h8, _⟩ | ⟨_, _, _, h44⟩ | ⟨_, hm1, _⟩ | ⟨_, hm2, _⟩ | ⟨h23, _⟩ | ⟨_, hm3, _⟩
      · omega
      · exact h44 (by omega)
      · omega
      · omega
      · omega
      · omega
    subst hcnt7
    have hret36 : Pure.isSwissRetainedRootSc 36 = true := by decide
    have hstr36 : Pure.sizeClassStride 36 = 18704 := by decide
    have hmax36 : Pure.maxSmallRootPhys 36 = 131072 := by decide
    have hmulti : ∀ c : Nat, (c = 7 ∨ c = 3 ∨ c = 5) → cnt' = c →
        pgLen = Arm64.Process.pageAlignUp (c * Pure.sizeClassStride 36 + 16) →
        Pure.sizeClassStride 36 ≤ newG.stride ∧ pgLen ≤ Pure.maxSmallRootPhys 36 ∧ 2 ≤ newG.lastIdx := by
      intro c hc hce hpg
      subst hce
      have hc3 : 3 ≤ cnt' := by rcases hc with hc7 | hc3 | hc5 <;> omega
      have hstr_m : newG.stride = Pure.sizeClassStride 36 := by
        unfold Pure.GroupDesc.stride; rw [hng_sc, hng_li]
        exact Pure.groupStride_multi_slot (by omega) (Or.inl (by omega))
      have hpg_le : pgLen ≤ Pure.maxSmallRootPhys 36 := by
        rw [hpg, hmax36]; rcases hc with rfl | rfl | rfl <;> decide
      exact ⟨by rw [hstr_m]; exact Nat.le_refl _, hpg_le, by omega⟩
    rcases hchoice with ⟨_, hce, hpg⟩ | ⟨hlt, _⟩ | ⟨_, ⟨c, hov0, hce, hpg⟩ | ⟨_, rfl, hpg⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hmulti 7 (Or.inl rfl) hce hpg
      exact ⟨hng_sc ▸ hret36, hng_sc, h1, h2, hphys_eq ▸ h2, Or.inl h3⟩
    · rw [hpag_eq] at hlt; omega
    · have hov := hov0.untyped
      have hc357 : c = 7 ∨ c = 3 ∨ c = 5 := by
        rcases hov with rfl | ⟨hm1, _⟩ | ⟨hm2, _⟩ | ⟨_, h35⟩
        · exact Or.inl rfl
        · omega
        · omega
        · exact Or.inr h35
      obtain ⟨h1, h2, h3⟩ := hmulti c hc357 hce hpg
      exact ⟨hng_sc ▸ hret36, hng_sc, h1, h2, hphys_eq ▸ h2, Or.inl h3⟩
    · rw [hpag_eq] at hpg
      have hstr_s : newG.stride = pgLen - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        rw [hng_sc, hng_li]; simp only [hsc, hmp_pos, decide_true, beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [hmp_mul]
      have hpg_le : pgLen ≤ Pure.maxSmallRootPhys 36 := by
        rw [hpg, ← hpag_eq, hmax36]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      exact ⟨hng_sc ▸ hret36, hng_sc, by omega, hpg_le, hphys_eq ▸ hpg_le,
        Or.inr ⟨by rw [hng_li], hphys_eq.trans hpg⟩⟩

theorem root_smallUsage_pgLen_le_max {sc req cnt cnt' pgLen : Nat} {x5 : BitVec 64}
    (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hbounds : (sc ≤ 8 ∧ 4 ≤ cnt ∧ cnt ≤ 31) ∨
      (9 ≤ sc ∧ sc % 4 = 0 ∧ cnt ≤ 7 ∧ (sc ≤ 44 → cnt = 7)) ∨
      (9 ≤ sc ∧ sc % 4 = 1 ∧ cnt = 3) ∨
      (9 ≤ sc ∧ sc % 4 = 2 ∧ cnt = 5) ∨
      (sc = 23 ∧ cnt = 2) ∨
      (27 ≤ sc ∧ sc % 4 = 3 ∧ cnt = 1))
    (hchoice : RootMmapChoice sc req cnt cnt' pgLen x5) :
    pgLen ≤ Pure.maxSmallRootPhys sc := by
  have h1_le : Arm64.Process.pageAlignUp (Pure.sizeClassStride sc + 16) ≤ Pure.maxSmallRootPhys sc :=
    (by decide : ∀ s : Fin 48, 7 ≤ s.val →
      Arm64.Process.pageAlignUp (Pure.sizeClassStride s.val + 16) ≤ Pure.maxSmallRootPhys s.val)
      ⟨sc, hsc⟩ hsc7
  have hreq_pg : Arm64.Process.pageAlignUp (req + 20) ≤
      Arm64.Process.pageAlignUp (Pure.sizeClassStride sc + 16) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hfin : ∀ (s : Fin 48) (cntF c' : Fin 8),
      9 ≤ s.val →
      ((s.val % 4 = 0 ∧ cntF.val ≤ 7) ∨
        (s.val % 4 = 1 ∧ cntF.val = 3) ∨
        (s.val % 4 = 2 ∧ cntF.val = 5) ∨
        (s.val = 23 ∧ cntF.val = 2) ∨
        (27 ≤ s.val ∧ s.val % 4 = 3 ∧ cntF.val = 1)) →
      (c'.val = cntF.val ∨ (s.val % 4 = 1 ∧ c'.val = 2) ∨
        (s.val % 4 = 2 ∧ c'.val = 3) ∨ (s.val % 4 = 0 ∧ (c'.val = 3 ∨ c'.val = 5))) →
      Arm64.Process.pageAlignUp (c'.val * Pure.sizeClassStride s.val + 16) ≤
        Pure.maxSmallRootPhys s.val := by decide
  have hcnt_le : ∀ c : Nat, RootCntOverride sc cnt c →
      Arm64.Process.pageAlignUp (c * Pure.sizeClassStride sc + 16) ≤ Pure.maxSmallRootPhys sc := by
    intro c hov0
    have hov := hov0.untyped
    rcases hbounds with ⟨hsc8, _, hcnt31⟩ | ⟨hsc9, hm0, hcnt7, _⟩ | ⟨hsc9, hm1, hcnt3⟩ |
      ⟨hsc9, hm2, hcnt5⟩ | ⟨hsc23_eq, hcnt2⟩ | ⟨hsc27, hm3, hcnt1⟩
    · have hc31 : c ≤ 31 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      have hmax8 : Pure.maxSmallRootPhys sc = 8192 := by
        unfold Pure.maxSmallRootPhys; simp [show ¬ sc < 7 by omega, hsc8]
      have hstr8 : Pure.sizeClassStride sc ≤ 144 :=
        (by decide : ∀ s : Fin 9, Pure.sizeClassStride s.val ≤ 144) ⟨sc, by omega⟩
      have hmul : c * Pure.sizeClassStride sc ≤ 31 * 144 := Nat.mul_le_mul hc31 hstr8
      rw [hmax8]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      generalize Pure.sizeClassStride sc = str at *; omega
    · have hc8 : c < 8 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ ⟨c, hc8⟩ hsc9 (Or.inl ⟨hm0, hcnt7⟩) hov
    · have hc8 : c < 8 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ ⟨c, hc8⟩ hsc9 (Or.inr (Or.inl ⟨hm1, hcnt3⟩)) hov
    · have hc8 : c < 8 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ ⟨c, hc8⟩ hsc9 (Or.inr (Or.inr (Or.inl ⟨hm2, hcnt5⟩))) hov
    · have hc8 : c < 8 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      have h9 : 9 ≤ sc := by omega
      exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ ⟨c, hc8⟩ h9
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsc23_eq, hcnt2⟩)))) hov
    · have hc8 : c < 8 := by rcases hov with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
      have h9 : 9 ≤ sc := by omega
      exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ ⟨c, hc8⟩ h9
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsc27, hm3, hcnt1⟩)))) hov
  rcases hchoice with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, ⟨c, hov, _, rfl⟩ | ⟨_, _, rfl⟩⟩
  · exact hcnt_le cnt (Or.inl rfl)
  · exact Nat.le_trans hreq_pg h1_le
  · exact hcnt_le c hov
  · exact Nat.le_trans hreq_pg h1_le

private theorem sub_4096_sub_le {pb pb2 a b : Nat}
    (hlo2 : pb - 4096 ≤ pb2) (hle : 4096 + b ≤ a) :
    pb - a ≤ pb2 - b := by omega

theorem root_smallUsage_cap_sub {sc req pgLen physBudget physBudget2 : Nat}
    (hlo2 : physBudget - 4096 ≤ physBudget2)
    (hpg_max : pgLen ≤ Pure.maxSmallRootPhys sc)
    (h39_eq : 39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 →
      pgLen = Arm64.pageAlignUp (req + 20)) :
    physBudget - smallUsagePhysCap sc req ≤ physBudget2 - pgLen := by
  unfold smallUsagePhysCap
  by_cases hsc23 : sc ≤ 23
  · have hmax16k : Pure.maxSmallRootPhys sc ≤ 16384 :=
      (by decide : ∀ s : Fin 24, Pure.maxSmallRootPhys s.val ≤ 16384) ⟨sc, Nat.lt_succ_of_le hsc23⟩
    have hpg16 : pgLen ≤ 16384 := Nat.le_trans hpg_max hmax16k
    simp only [hsc23, ↓reduceIte]
    refine sub_4096_sub_le hlo2 ?_
    calc 4096 + pgLen ≤ 4096 + 16384 := Nat.add_le_add_left hpg16 4096
      _ = 4096 * 1 + 16384 := by rfl
      _ ≤ 4096 * (Pure.allocSlotMaxDepth sc + 1) + 16384 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4096 (Nat.succ_le_succ (Nat.zero_le _))) 16384
  · simp only [hsc23, ↓reduceIte]
    split
    · next h39 => exact sub_4096_sub_le hlo2 (by rw [h39_eq h39]; exact Nat.le_refl _)
    · exact sub_4096_sub_le hlo2 (Nat.add_le_add_left hpg_max 4096)

end VerifiedLibraries.Mallocng

end
