/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure

/-!
# Pure `mallocng` Slab-Pool Budget & Conservation (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool`)

Proves pure `mallocng` size-class minimality (`sizeToClass_prev_stride_le`, `SlottedChoice`),
small/medium nesting regimes (`small_allocSlot_regime`), guarded root-`mmap` bounds
(`GuardedRootMmapChoice`, `guardedRootMmap_bounds`), `VaGranularity`-compatible `metaAllocShift`
and `sc = 63` slot bounds (`metaAllocShift_le_of_avail0`, `metaAllocShift_le_17_of_avail0`,
`mmap63_pageBytes_lt_slot`), exact physical/VMA-slot conservation (`SlabPoolBounds`, `SlabPoolInv`,
`heapUsed_partition_of_inv`), and parametric budget sufficiency (`slabPool_budget_sufficient`,
`default_slabPool_budget_sufficient`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Budget Constants & `VaGranularity`-Compatible Slot Safety -/

/-- Default baseline physical-memory budget (`1,280 MiB = 1,342,177,280` B). -/
@[expose] def DEFAULT_SLAB_PHYS_BUDGET : Nat := 1342177280

/-- Default `.gib2` `vaSlots` supply (`130,800` slots; `2` slots per `mmap`). -/
@[expose] def DEFAULT_SLAB_VA_SLOTS : Nat := 130800

/-- Virtual-address span of one `.gib64` `vaSlot` (`64 GiB = 2 ^ 36` B). -/
@[expose] def GIB64_SLOT_BYTES : Nat := 2 ^ 36

/-- Virtual-address span of one `.gib2` `vaSlot` (`2 GiB = 2 ^ 31` B). -/
@[expose] def GIB2_SLOT_BYTES : Nat := 2 ^ 31

/-- Virtual-address span of one `.mib256` `vaSlot` (`256 MiB = 2 ^ 28` B). -/
@[expose] def MIB256_SLOT_BYTES : Nat := 2 ^ 28

/-- Virtual-address span of one `.mib64` `vaSlot` (`64 MiB = 2 ^ 26` B). -/
@[expose] def MIB64_SLOT_BYTES : Nat := 2 ^ 26

/-- Per-request ceiling (`1 GiB = 2 ^ 30` B) within `.gib2` `vaSlots`. -/
@[expose] def MAX_GIB2_MALLOC_REQ : Nat := 2 ^ 30

/-- Regime-1 single-allocation ceiling (`256 MiB = 268,435,456` B) when `mmapPhysCapSum ≤ 280,000,000`. -/
@[expose] def SLAB_REGIME1_MAX_REQ : Nat := 256 * (2 ^ 20)

/-- Regime-2 single-allocation ceiling (`200 MiB = 209,715,200` B) when `mmapPhysCapSum ≤ 570,000,000`. -/
@[expose] def SLAB_REGIME2_MAX_REQ : Nat := 200 * (2 ^ 20)

theorem default_slab_phys_budget_le_max_heap_init :
    DEFAULT_SLAB_PHYS_BUDGET ≤ MAX_HEAP_PHYS_INIT := by
  decide

/-- Under `4096 * st.metaAreas.length ≤ DEFAULT_SLAB_PHYS_BUDGET`, at most `327,680` `meta_area`
    pages exist. -/
theorem metaAreas_length_le_of_budget {st : MallocngState}
    (hphys : 4096 * st.metaAreas.length ≤ DEFAULT_SLAB_PHYS_BUDGET) :
    st.metaAreas.length ≤ 327680 := by
  unfold DEFAULT_SLAB_PHYS_BUDGET at hphys
  omega

private theorem two_pow_ge_linear_add {a b : Nat} (hab : a ≤ b) :
    2 ^ (a + 1) + 2 * (b - a) ≤ 2 ^ (b + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (a + (k + 1) + 1) = 2 * 2 ^ (a + k + 1) := by
      rw [show a + (k + 1) + 1 = (a + k + 1) + 1 from by omega, Nat.pow_succ]
      omega
    have hge2 : 2 ≤ 2 ^ (a + k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (a + k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega

/-- Generic `alloc_meta` `mmap` shift safety for any `VaGranularity` shift ceiling `maxShift`:
    whenever `MallocngStateInv st`, `st.availMetaAreas = 0`, and
    `st.metaAreas.length + 2 * (maxShift + 1) + 2 < 2 ^ (maxShift + 2)`,
    we have `st.metaAllocShift ≤ maxShift` and
    `4096 * 2 ^ (st.metaAllocShift + 1) ≤ 4096 * 2 ^ (maxShift + 1)`.
    Covers `.mib64` (`maxShift = 13`, `metaAreas.length ≤ 32,737`), `.mib256` (`maxShift = 15`,
    `≤ 131,037`), `.gib2` (`maxShift = 17`, `≤ 524,249`), and `.gib64` (`maxShift = 23`). -/
theorem metaAllocShift_le_of_avail0 {st : MallocngState} {maxShift : Nat}
    (hinv : MallocngStateInv st)
    (hma : st.metaAreas.length + 2 * (maxShift + 1) + 2 < 2 ^ (maxShift + 2))
    (hav0 : st.availMetaAreas = 0) :
    st.metaAllocShift ≤ maxShift ∧
    4096 * 2 ^ (st.metaAllocShift + 1) ≤ 4096 * 2 ^ (maxShift + 1) := by
  have hsh : st.metaAllocShift ≤ maxShift :=
    Classical.byContradiction fun hgt => by
      have hge : maxShift + 1 ≤ st.metaAllocShift := by omega
      have hlb := hinv.shift_area_lb (by omega)
      have hm_le := mprotectMetaCount_le_length st.metaAreas
      have hmono := two_pow_ge_linear_add hge
      have hpow_eq : maxShift + 1 + 1 = maxShift + 2 := by omega
      rw [hpow_eq] at hmono
      omega
  have hpow_le : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ (maxShift + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hsh, Nat.mul_le_mul_left 4096 hpow_le⟩

/-- **`.gib2` `alloc_meta` `mmap` Safety**: whenever `MallocngStateInv st` holds,
    `4096 * st.metaAreas.length ≤ DEFAULT_SLAB_PHYS_BUDGET`, and `st.availMetaAreas = 0`,
    `st.metaAllocShift ≤ 17`, so `4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 < GIB2_SLOT_BYTES`. -/
theorem metaAllocShift_le_17_of_avail0 {st : MallocngState}
    (hinv : MallocngStateInv st)
    (hphys : 4096 * st.metaAreas.length ≤ DEFAULT_SLAB_PHYS_BUDGET)
    (hav0 : st.availMetaAreas = 0) :
    st.metaAllocShift ≤ 17 ∧
    4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
    4096 * 2 ^ (st.metaAllocShift + 1) < GIB2_SLOT_BYTES := by
  have hma_le : st.metaAreas.length ≤ 327680 := metaAreas_length_le_of_budget hphys
  have hpow19 : (2 : Nat) ^ (17 + 2) = 524288 := by decide
  obtain ⟨hsh, hbytes⟩ := metaAllocShift_le_of_avail0 (maxShift := 17) hinv (by omega) hav0
  have hcap : 4096 * 2 ^ (17 + 1) = 2 ^ 30 := by decide
  exact ⟨hsh, hcap ▸ hbytes, by unfold GIB2_SLOT_BYTES; omega⟩

/-- Individual-`mmap` (`sc = 63`) and `mremap` page-aligned sizes fit strictly within any
    `slotBytes` window whenever `req + 8200 < slotBytes` and `off ≤ 255`. -/
theorem mmap63_pageBytes_lt_slot {req off slotBytes : Nat}
    (hreq : req + 8200 < slotBytes) (hoff : off ≤ 255) :
    Arm64.Process.pageAlignUp (req + 20) < slotBytes ∧
    mmapAllocPageBytes req (16 * off) < slotBytes := by
  unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

/-- Individual-`mmap` (`sc = 63`) and `mremap` page-aligned sizes for `req ≤ MAX_GIB2_MALLOC_REQ`
    and `off ≤ 255` fit strictly within a single `.gib2` `vaSlot` (`< 2 ^ 31` B). -/
theorem mmap63_pageBytes_lt_gib2 {req off : Nat}
    (hreq : req ≤ MAX_GIB2_MALLOC_REQ) (hoff : off ≤ 255) :
    Arm64.Process.pageAlignUp (req + 20) < GIB2_SLOT_BYTES ∧
    mmapAllocPageBytes req (16 * off) < GIB2_SLOT_BYTES :=
  mmap63_pageBytes_lt_slot (by unfold MAX_GIB2_MALLOC_REQ GIB2_SLOT_BYTES at *; omega) hoff

/-! ## 2. `sizeToClass` Minimality, `SlottedChoice`, Nesting Geometry, & Guarded Root-`mmap` Bounds -/

private def slabLog2Bucket (u : Nat) : Nat :=
  if u < 16 then 3
  else if u < 32 then 4
  else if u < 64 then 5
  else if u < 128 then 6
  else if u < 256 then 7
  else if u < 512 then 8
  else if u < 1024 then 9
  else if u < 2048 then 10
  else if u < 4096 then 11
  else 12

private theorem slabLog2Bucket_spec {u : Nat} (hlo : 11 ≤ u) (hhi : u ≤ 8191) :
    3 ≤ slabLog2Bucket u ∧ slabLog2Bucket u ≤ 12 ∧
    2 ^ slabLog2Bucket u ≤ u ∧ u < 2 ^ (slabLog2Bucket u + 1) := by
  unfold slabLog2Bucket
  repeat (split <;> try omega)

private theorem slabBitSmear_eq_mask {u k : Nat}
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ 15) (hlo : 2 ^ k ≤ u) (hhi : u < 2 ^ (k + 1)) :
    sizeClassBitSmear (BitVec.ofNat 32 u) = BitVec.ofNat 32 (2 ^ k - 1) := by
  have hlsb_k : (BitVec.ofNat 32 u).getLsbD k = true := by
    simp only [BitVec.getLsbD_ofNat, show k < 32 by omega, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hge1 : 1 ≤ u / 2 ^ k := Nat.div_pos hlo hpos
    have hlt2 : u / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hdiv : u / 2 ^ k = 1 := by omega
    simp [hdiv]
  have hlsb_gt : ∀ m, k < m → (BitVec.ofNat 32 u).getLsbD m = false := by
    intro m hm
    by_cases hm32 : m < 32
    · simp only [BitVec.getLsbD_ofNat, hm32, decide_true, Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      simp [Nat.div_eq_of_lt (by omega : u < 2 ^ m)]
    · exact BitVec.getLsbD_of_ge _ m (by omega)
  have hmask_lt : ∀ i (hi : i < 32),
      (BitVec.ofNat 32 (2 ^ k - 1))[i]'hi = decide (i < k) := by
    intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_sub_one k i
  ext i hi
  rw [hmask_lt i hi, ← BitVec.getLsbD_eq_getElem hi]
  unfold sizeClassBitSmear
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  by_cases hik : i < k
  · simp only [hik, decide_true, Bool.or_eq_true]
    have hd : k - i = 1 ∨ k - i = 2 ∨ k - i = 3 ∨ k - i = 4 ∨ k - i = 5 ∨
        k - i = 6 ∨ k - i = 7 ∨ k - i = 8 ∨ k - i = 9 ∨ k - i = 10 ∨
        k - i = 11 ∨ k - i = 12 ∨ k - i = 13 ∨ k - i = 14 ∨ k - i = 15 := by omega
    rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · left; left; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; right; right; exact (congrArg _ (by omega)).trans hlsb_k
  · simp only [hik, decide_false, Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩ <;>
      exact hlsb_gt _ (by omega)

private def slabBucketMinOk (i : Fin 10) : Bool :=
  let k := i.val + 3
  let mask := BitVec.ofNat 32 (2 ^ k - 1)
  let p2 := (mask + 1#32) &&& (~~~mask)
  let idx := ((p2 * 0x076be629#32) >>> 27).toNat
  let kOut := (debruijn32Bytes.getD idx 0#8).toNat
  let base := (k - 1) * 4
  (p2 == (1#32 <<< k)) &&
  (kOut == k) &&
  decide (1 ≤ base) &&
  (if k == 3 then sizeClassUnits (base + 1) == 10
   else sizeClassUnits (base - 1) == 2 ^ k - 1)

private theorem slabBucketMinOk_all (i : Fin 10) : slabBucketMinOk i = true := by
  revert i; decide

private theorem small_q_prev_units (i : Fin 10) :
    1 ≤ i.val → sizeClassUnits (i.val - 1) < i.val + 1 := by
  revert i; decide

/-- Minimality of `sizeToClassFromQ`: whenever `1 ≤ sizeToClassFromQ q` (`q < 8191`), the
    preceding size class is strictly too small (`sizeClassUnits (sizeToClassFromQ q - 1) < q + 1`). -/
theorem sizeToClassFromQ_prev_units_lt {q : Nat} (hq : q < 8191)
    (hpos : 1 ≤ sizeToClassFromQ q) :
    sizeClassUnits (sizeToClassFromQ q - 1) < q + 1 := by
  by_cases hle9 : q ≤ 9
  · have heq : sizeToClassFromQ q = q := by unfold sizeToClassFromQ; simp [hle9]
    rw [heq] at hpos ⊢
    exact small_q_prev_units ⟨q, by omega⟩ hpos
  · obtain ⟨hk_lo, hk_hi, hpow_lo, hpow_hi⟩ := slabLog2Bucket_spec (u := q + 1) (by omega) (by omega)
    let k0 := slabLog2Bucket (q + 1)
    have hpow_lo' : 2 ^ k0 ≤ q + 1 := hpow_lo
    have hsm := slabBitSmear_eq_mask (u := q + 1) (k := k0) (by omega) (by omega) hpow_lo hpow_hi
    have htab := slabBucketMinOk_all ⟨k0 - 3, by omega⟩
    unfold slabBucketMinOk at htab
    simp only [show k0 - 3 + 3 = k0 by omega, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htab
    rcases htab with ⟨⟨⟨hp2, hkOut⟩, hbase1⟩, hu_prev⟩
    have hk_eq : (debruijn32Bytes.getD (sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) 0#8).toNat = k0 := by
      unfold sizeClassDebruijnIdx sizeClassBitSmearP2
      rw [hsm, hp2]
      rw [hp2] at hkOut
      exact hkOut
    have hsc_def : sizeToClassFromQ q =
        let base := (k0 - 1) * 4
        let cur := if sizeClassUnits (base + 1) < q + 1 then base + 2 else base
        if sizeClassUnits cur < q + 1 then cur + 1 else cur := by
      unfold sizeToClassFromQ
      simp only [hle9, ↓reduceIte, hk_eq]
    rw [hsc_def]; dsimp only []
    by_cases h1 : sizeClassUnits ((k0 - 1) * 4 + 1) < q + 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sizeClassUnits ((k0 - 1) * 4 + 2) < q + 1
      · simp only [h2, ↓reduceIte]
        rw [show (k0 - 1) * 4 + 2 + 1 - 1 = (k0 - 1) * 4 + 2 by omega]
        exact h2
      · simp only [h2, ↓reduceIte]
        rw [show (k0 - 1) * 4 + 2 - 1 = (k0 - 1) * 4 + 1 by omega]
        exact h1
    · simp only [h1, ↓reduceIte]
      by_cases hk3 : k0 = 3
      · simp only [hk3, ↓reduceIte, beq_iff_eq] at hu_prev
        rw [hk3] at h1
        omega
      · simp only [hk3, ↓reduceIte, beq_iff_eq] at hu_prev
        by_cases h0 : sizeClassUnits ((k0 - 1) * 4) < q + 1
        · simp only [h0, ↓reduceIte]
          rw [show (k0 - 1) * 4 + 1 - 1 = (k0 - 1) * 4 by omega]
          exact h0
        · simp only [h0, ↓reduceIte]
          omega

/-- Byte-level minimality of `sizeToClass`: whenever `1 ≤ sizeToClass req` and
    `req < MMAP_THRESHOLD`, `sizeClassStride (sizeToClass req - 1) ≤ req + 3`. -/
theorem sizeToClass_prev_stride_le {req : Nat} (hreq : req < MMAP_THRESHOLD)
    (hpos : 1 ≤ sizeToClass req) :
    sizeClassStride (sizeToClass req - 1) ≤ req + 3 := by
  have hm : MMAP_THRESHOLD = 131052 := rfl
  have hsc_lt : sizeToClass req < 48 := sizeToClass_lt_48 hreq
  have hu : sizeClassUnits (sizeToClass req - 1) < (req + 3) / 16 + 1 :=
    sizeToClassFromQ_prev_units_lt (q := (req + 3) / 16) (by omega) hpos
  have hstr_eq : sizeClassStride (sizeToClass req - 1) = 16 * sizeClassUnits (sizeToClass req - 1) :=
    (by decide : ∀ s : Fin 48, sizeClassStride s.val = 16 * sizeClassUnits s.val)
      ⟨sizeToClass req - 1, by omega⟩
  omega

/-- Valid slotted size-class choice in `mallocng` for `req < MMAP_THRESHOLD`: either the exact
    class `sizeToClass req`, or its `+1` bump when `sizeToClass req < 32`, even, and `≠ 6`. -/
@[expose] def SlottedChoice (req sc : Nat) : Prop :=
  sc = sizeToClass req ∨
  (sizeToClass req < 32 ∧ sizeToClass req % 2 = 0 ∧ sizeToClass req ≠ 6 ∧
   sc = sizeToClass req + 1)

/-- Minimum positive request byte size (`1 ≤ req`) that can be assigned to slotted class `sc`
    under `SlottedChoice`. -/
@[expose] def minSlottedReq (sc : Nat) : Nat :=
  if sc ≤ 1 then 1
  else if sc < 33 ∧ sc % 2 = 1 ∧ sc ≠ 7 then sizeClassStride (sc - 2) - 3
  else sizeClassStride (sc - 1) - 3

private theorem slottedChoice_fin_props (s0 : Fin 48) :
    1 ≤ s0.val →
    (sizeClassStride s0.val ≤ 2 * sizeClassStride (s0.val - 1) ∧
     minSlottedReq s0.val ≤ sizeClassStride (s0.val - 1) - 3 ∧
     (s0.val < 32 ∧ s0.val % 2 = 0 ∧ s0.val ≠ 6 →
       sizeClassStride s0.val ≤ sizeClassStride (s0.val + 1) ∧
       sizeClassStride (s0.val + 1) ≤ 2 * sizeClassStride (s0.val - 1) ∧
       minSlottedReq (s0.val + 1) = sizeClassStride (s0.val - 1) - 3)) := by
  revert s0; decide

/-- Tight upper and lower stride/request bounds for every `SlottedChoice req sc`
    (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem SlottedChoice_bounds {req sc : Nat}
    (hpos : 1 ≤ req) (hreq : req < MMAP_THRESHOLD) (hch : SlottedChoice req sc) :
    sc < 48 ∧
    req + 4 ≤ sizeClassStride sc ∧
    sizeClassStride sc ≤ 2 * req + 30 ∧
    (13 ≤ req → 1 ≤ sc ∧ sizeClassStride sc ≤ 2 * req + 6) ∧
    minSlottedReq sc ≤ req := by
  have hsc0_lt : sizeToClass req < 48 := sizeToClass_lt_48 hreq
  have hge0 : req + 4 ≤ sizeClassStride (sizeToClass req) := sizeToClass_stride_ge hreq
  by_cases hsc0_pos : 1 ≤ sizeToClass req
  · have hprev : sizeClassStride (sizeToClass req - 1) ≤ req + 3 :=
      sizeToClass_prev_stride_le hreq hsc0_pos
    have hprev16 : 16 ≤ sizeClassStride (sizeToClass req - 1) :=
      (sizeClassStride_bounds (by omega)).1
    obtain ⟨hub0, hmin0, hbump⟩ := slottedChoice_fin_props ⟨sizeToClass req, hsc0_lt⟩ hsc0_pos
    dsimp only [] at hub0 hmin0 hbump
    rcases hch with rfl | ⟨hlt32, heven, hne6, rfl⟩
    · refine ⟨hsc0_lt, hge0, by omega, fun _ => ⟨hsc0_pos, by omega⟩, by omega⟩
    · obtain ⟨hmono, hub1, hmin1⟩ := hbump ⟨hlt32, heven, hne6⟩
      refine ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, by omega⟩
  · have hsc0_z : sizeToClass req = 0 := by omega
    have hstr0 : sizeClassStride 0 = 16 := rfl
    have hstr01 : sizeClassStride (0 + 1) = 32 := rfl
    have hmin0 : minSlottedReq 0 = 1 := rfl
    have hmin01 : minSlottedReq (0 + 1) = 1 := rfl
    unfold SlottedChoice at hch
    rw [hsc0_z] at hge0 hch
    rcases hch with rfl | ⟨_, _, _, rfl⟩
    · refine ⟨by omega, hge0, by omega, fun h13 => by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega, fun h13 => by omega, by omega⟩

/-- Cold-start (`inUse = 0`) slot count `small_cnt_tab[sc][2]` for `sc ≤ 8`. -/
@[expose] def smallJ2Cnt (sc : Nat) : Nat :=
  (smallCntTabBytes.getD (3 * sc + 2) 0#8).toNat

private theorem small_regime_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    let b1 := (smallCntTabBytes.getD (3 * s.val + 1) 0#8).toNat
    (s.val ≤ 6 → cnt * sizeClassStride s.val + 16 ≤ 2048) ∧
    (1 ≤ j.val → cnt * sizeClassStride s.val + 16 ≤ 2048) ∧
    (cnt ≠ smallJ2Cnt s.val → j.val < 2 ∧ 8 ≤ cnt) ∧
    (cnt * sizeClassStride s.val + 16 ≤ 2048 →
      let p := sizeToClass (cnt * sizeClassStride s.val + 12)
      p = 15 ∨ p = 19 ∨ p = 23) ∧
    (4 * b1 ≤ 120 ∧ smallJ2Cnt s.val ≤ 30) := by
  revert s j; decide

/-- Complete regime classification for small size classes `sc ≤ 8` under `exactAllocSlotCnt`. -/
theorem small_allocSlot_regime {sc inUse : Nat} (hsc : sc ≤ 8) :
    let cnt := exactAllocSlotCnt sc inUse
    (sc ≤ 6 → cnt * sizeClassStride sc + 16 ≤ 2048) ∧
    (inUse < 112 → cnt * sizeClassStride sc + 16 ≤ 2048) ∧
    (inUse = 0 → cnt = smallJ2Cnt sc) ∧
    (cnt ≠ smallJ2Cnt sc → 4 * cnt ≤ inUse ∧ 8 ≤ cnt) ∧
    (cnt * sizeClassStride sc + 16 ≤ 2048 →
      ∀ p, SlottedChoice (cnt * sizeClassStride sc + 12) p → p = 15 ∨ p = 19 ∨ p = 23) := by
  dsimp only []
  let j := exactSmallCntIdx sc inUse
  have hent : exactAllocSlotCnt sc inUse = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat := by
    unfold exactAllocSlotCnt; simp [hsc, j]
  have hj : j < 3 := exactSmallCntIdx_lt_3 sc inUse
  obtain ⟨hc6, hj1, hne, hp_mem, _⟩ := small_regime_fin ⟨sc, by omega⟩ ⟨j, hj⟩
  dsimp only [] at hc6 hj1 hne hp_mem
  rw [hent]
  refine ⟨hc6, ?_, ?_, ?_, ?_⟩
  · intro hlt112
    by_cases hgt : 2048 < (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat * sizeClassStride sc + 16
    · rw [← hent] at hgt
      rcases exactAllocSlotCnt_small_root_cases hsc hgt with ⟨_, hin, _⟩ | ⟨_, hin, _⟩ <;> omega
    · omega
  · intro hin0
    subst hin0
    have hb0_pos : 1 ≤ (smallCntTabBytes.getD (3 * sc) 0#8).toNat ∧
        1 ≤ (smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat :=
      (by decide : ∀ s : Fin 9,
        1 ≤ (smallCntTabBytes.getD (3 * s.val) 0#8).toNat ∧
        1 ≤ (smallCntTabBytes.getD (3 * s.val + 1) 0#8).toNat) ⟨sc, by omega⟩
    have hj2 : j = 2 := by
      dsimp only [j]; unfold exactSmallCntIdx; dsimp only []
      split
      · omega
      · split <;> omega
    rw [hj2]; rfl
  · intro hne_cnt
    obtain ⟨hj_lt2, h8⟩ := hne hne_cnt
    have h4 : 4 * (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat ≤ inUse := by
      dsimp only [j] at hj_lt2 ⊢
      unfold exactSmallCntIdx at hj_lt2 ⊢
      dsimp only [] at hj_lt2 ⊢
      split
      · next hge0 => simpa using hge0
      · next hlt0 =>
        split
        · next hge1 => simpa using hge1
        · next hlt1 =>
          exfalso
          simp only [hlt0, hlt1, ↓reduceIte] at hj_lt2
          omega
    exact ⟨h4, h8⟩
  · intro hfit p hch
    have hp0 := hp_mem hfit
    unfold SlottedChoice at hch
    rcases hp0 with hp | hp | hp <;> rw [hp] at hch <;> omega

/-- Valid guarded root-`mmap` slot count `cnt'` chosen by `alloc_slot` at `(sc, inUse)`. -/
@[expose] def GuardedRootMmapChoice (sc inUse cnt' : Nat) : Prop :=
  sc < 48 ∧
  2048 < exactAllocSlotCnt sc inUse * sizeClassStride sc + 16 ∧
  isGuardedCntOverride sc (exactAllocSlotCnt sc inUse) cnt' = true

private theorem guardedRoot_small_fin (s : Fin 9) (c : Fin 33) :
    let cnt := (smallCntTabBytes.getD (3 * s.val) 0#8).toNat
    2048 < cnt * sizeClassStride s.val + 16 →
    isGuardedCntOverride s.val cnt c.val = true →
    ((s.val = 7 ∧ c.val = 31) ∨ (s.val = 8 ∧ c.val = 28)) ∧
    2048 ≤ c.val * sizeClassStride s.val ∧
    Arm64.Process.pageAlignUp (c.val * sizeClassStride s.val + 16) = 4096 := by
  revert s c; decide

private def medIterCnt (sc k : Nat) : Nat :=
  let base := medHalve2Pure (sizeClassStride sc) 5
    (iterEvenHalve k (medCntTabBytes.getD (sc % 4) 0#8).toNat)
  if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2 else base

private def guardedRootMedOk (s : Fin 48) (k : Fin 6) (c : Fin 33) : Bool :=
  let cnt := medIterCnt s.val k.val
  let pgLen := Arm64.Process.pageAlignUp (c.val * sizeClassStride s.val + 16)
  !decide (9 ≤ s.val ∧ 2048 < cnt * sizeClassStride s.val + 16) ||
  !isGuardedCntOverride s.val cnt c.val ||
  (decide (1 ≤ c.val ∧ c.val ≤ 32 ∧ 2048 ≤ c.val * sizeClassStride s.val ∧
     pgLen ≤ 2 * (c.val * sizeClassStride s.val) ∧ pgLen < MIB64_SLOT_BYTES) &&
   (!decide (k.val = 0) ||
    decide ((s.val = 9 → 24 ≤ c.val) ∧ (s.val = 10 → 20 ≤ c.val) ∧ (s.val = 16 → 5 ≤ c.val) ∧
      ((s.val = 15 ∨ s.val = 19 ∨ s.val = 23) → c.val = 32) ∧
      (s.val ≠ 9 → s.val ≠ 10 → s.val ≠ 16 → 8192 ≤ pgLen))))

private theorem guardedRootMedOk_all (s : Fin 48) (k : Fin 6) (c : Fin 33) :
    guardedRootMedOk s k c = true := by
  revert s k c; decide

/-- Density, `vaSlots` safety (`pgLen < MIB64_SLOT_BYTES < GIB2_SLOT_BYTES`), `sc ∈ {7, 8}`
    root-`mmap` threshold (`124` / `112`), and steady-state (`128 ≤ inUse`) page-size floor for
    every `GuardedRootMmapChoice sc inUse cnt'`. -/
theorem guardedRootMmap_bounds {sc inUse cnt' : Nat}
    (hch : GuardedRootMmapChoice sc inUse cnt') :
    let pgLen := Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)
    7 ≤ sc ∧ 1 ≤ cnt' ∧ cnt' ≤ 32 ∧
    2048 ≤ cnt' * sizeClassStride sc ∧
    pgLen ≤ 2 * (cnt' * sizeClassStride sc) ∧
    pgLen < GIB2_SLOT_BYTES ∧
    (sc ≤ 8 → ((sc = 7 ∧ 124 ≤ inUse ∧ cnt' = 31) ∨ (sc = 8 ∧ 112 ≤ inUse ∧ cnt' = 28)) ∧
      pgLen = 4096) ∧
    (9 ≤ sc → 128 ≤ inUse →
      (sc = 9 → 24 ≤ cnt') ∧ (sc = 10 → 20 ≤ cnt') ∧ (sc = 16 → 5 ≤ cnt') ∧
      ((sc = 15 ∨ sc = 19 ∨ sc = 23) → cnt' = 32) ∧
      (sc ≠ 9 → sc ≠ 10 → sc ≠ 16 → 8192 ≤ pgLen)) := by
  rcases hch with ⟨hsc48, hgt2048, hov⟩
  dsimp only []
  have hcnt_le32 : exactAllocSlotCnt sc inUse ≤ 32 := by
    by_cases hsc8 : sc ≤ 8
    · have hj : exactSmallCntIdx sc inUse < 3 := exactSmallCntIdx_lt_3 sc inUse
      have hsmall := (by decide : ∀ (s : Fin 9) (j : Fin 3),
        (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat ≤ 32)
        ⟨sc, by omega⟩ ⟨exactSmallCntIdx sc inUse, hj⟩
      dsimp only [] at hsmall
      unfold exactAllocSlotCnt; simp only [hsc8, ↓reduceIte]; exact hsmall
    · rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 (by omega)]
      obtain ⟨k, hk5, hk_eq⟩ :=
        medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat
      have hmed := (by decide : ∀ (s : Fin 48) (k : Fin 6), medIterCnt s.val k.val ≤ 32)
        ⟨sc, hsc48⟩ ⟨k, by omega⟩
      dsimp only [medIterCnt] at hmed
      unfold allocSlotCnt allocSlotBaseCnt
      simp only [hsc8, ↓reduceIte, hk_eq]; exact hmed
  have hcnt'_le32 : cnt' ≤ 32 := by
    unfold isGuardedCntOverride at hov
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hov
    omega
  by_cases hsc8 : sc ≤ 8
  · rcases exactAllocSlotCnt_small_root_cases hsc8 hgt2048 with
      ⟨rfl, hin124, hcnt31⟩ | ⟨rfl, hin112, hcnt28⟩
    · rw [hcnt31] at hgt2048 hov
      obtain ⟨h78, h2048, hpg⟩ :=
        guardedRoot_small_fin ⟨7, by decide⟩ ⟨cnt', by omega⟩ hgt2048 hov
      dsimp only [] at h78 h2048 hpg
      rcases h78 with ⟨_, rfl⟩ | ⟨hfalse, _⟩
      · refine ⟨by decide, by decide, by decide, h2048, by omega, ?_,
          fun _ => ⟨Or.inl ⟨rfl, hin124, rfl⟩, hpg⟩, fun h9 => by omega⟩
        unfold GIB2_SLOT_BYTES; omega
      · omega
    · rw [hcnt28] at hgt2048 hov
      obtain ⟨h78, h2048, hpg⟩ :=
        guardedRoot_small_fin ⟨8, by decide⟩ ⟨cnt', by omega⟩ hgt2048 hov
      dsimp only [] at h78 h2048 hpg
      rcases h78 with ⟨hfalse, _⟩ | ⟨_, rfl⟩
      · omega
      · refine ⟨by decide, by decide, by decide, h2048, by omega, ?_,
          fun _ => ⟨Or.inr ⟨rfl, hin112, rfl⟩, hpg⟩, fun h9 => by omega⟩
        unfold GIB2_SLOT_BYTES; omega
  · have h9 : 9 ≤ sc := by omega
    rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 h9] at hgt2048 hov
    obtain ⟨k, hk5, hk_eq⟩ :=
      medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat
    have hent : allocSlotCnt sc inUse = medIterCnt sc k := by
      unfold allocSlotCnt allocSlotBaseCnt medIterCnt; simp only [hsc8, ↓reduceIte, hk_eq]
    rw [hent] at hgt2048 hov
    have hok := guardedRootMedOk_all ⟨sc, hsc48⟩ ⟨k, by omega⟩ ⟨cnt', by omega⟩
    unfold guardedRootMedOk at hok
    dsimp only [] at hok
    have hcond1 : decide (9 ≤ sc ∧ 2048 < medIterCnt sc k * sizeClassStride sc + 16) = true :=
      decide_eq_true ⟨h9, hgt2048⟩
    rw [hcond1, hov] at hok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hc1, hc32, h2048, hpg2, hlt_mib⟩, hk0_or⟩
    have hlt_gib : Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) < GIB2_SLOT_BYTES := by
      unfold MIB64_SLOT_BYTES at hlt_mib; unfold GIB2_SLOT_BYTES; omega
    refine ⟨by omega, hc1, hc32, h2048, hpg2, hlt_gib, fun hle8 => by omega, ?_⟩
    intro _ hin128
    have hc0_props := (by decide : ∀ r : Fin 4,
      let c0 := (medCntTabBytes.getD r.val 0#8).toNat
      c0 ≤ 32 ∧ (∀ k : Fin 6, 1 ≤ k.val → iterEvenHalve k.val c0 < c0)) ⟨sc % 4, by omega⟩
    dsimp only [] at hc0_props
    have hm1_eq : medHalve1Pure inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat =
        (medCntTabBytes.getD (sc % 4) 0#8).toNat := by
      unfold medHalve1Pure; split
      · rfl
      · split
        · omega
        · rfl
    have hk0 : k = 0 :=
      Classical.byContradiction fun hne0 => by
        have hlt := hc0_props.2 ⟨k, by omega⟩ (by dsimp only []; omega)
        dsimp only [] at hlt; omega
    simp only [hk0, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk0_or
    exact hk0_or

/-- Amortized steady-state root-`mmap` physical byte weight of one permanent slotted allocation in
    size class `sc < 48`. -/
@[expose] def slottedRootPhysWeight (sc : Nat) : Nat :=
  if sc ≤ 6 then (992 + smallJ2Cnt sc - 1) / smallJ2Cnt sc
  else if sc ≤ 8 then (2016 + smallJ2Cnt sc - 1) / smallJ2Cnt sc
  else 2 * sizeClassStride sc

private theorem slottedRootPhysWeight_fin (s0 : Fin 48) :
    1 ≤ s0.val →
    (slottedRootPhysWeight s0.val ≤ 4 * (sizeClassStride (s0.val - 1) - 3) + 48 ∧
     (s0.val < 32 ∧ s0.val % 2 = 0 ∧ s0.val ≠ 6 →
       slottedRootPhysWeight (s0.val + 1) ≤ 4 * (sizeClassStride (s0.val - 1) - 3) + 48)) := by
  revert s0; decide

/-- Universal linear upper bound on `slottedRootPhysWeight sc` for every `SlottedChoice req sc`. -/
theorem slottedRootPhysWeight_le_of_choice {req sc : Nat}
    (hpos : 1 ≤ req) (hreq : req < MMAP_THRESHOLD) (hch : SlottedChoice req sc) :
    slottedRootPhysWeight sc ≤ 4 * req + 63 ∧
    (13 ≤ req → slottedRootPhysWeight sc ≤ 4 * req + 48) := by
  have hsc0_lt : sizeToClass req < 48 := sizeToClass_lt_48 hreq
  by_cases hsc0_pos : 1 ≤ sizeToClass req
  · have hprev : sizeClassStride (sizeToClass req - 1) ≤ req + 3 :=
      sizeToClass_prev_stride_le hreq hsc0_pos
    have hprev16 : 16 ≤ sizeClassStride (sizeToClass req - 1) :=
      (sizeClassStride_bounds (by omega)).1
    obtain ⟨hw0, hwb⟩ := slottedRootPhysWeight_fin ⟨sizeToClass req, hsc0_lt⟩ hsc0_pos
    dsimp only [] at hw0 hwb
    rcases hch with rfl | ⟨hlt32, hev, hne6, rfl⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · have hw1 := hwb ⟨hlt32, hev, hne6⟩
      exact ⟨by omega, fun _ => by omega⟩
  · have hsc0_z : sizeToClass req = 0 := by omega
    have hge0 : req + 4 ≤ sizeClassStride (sizeToClass req) := sizeToClass_stride_ge hreq
    have hw0 : slottedRootPhysWeight 0 = 34 := rfl
    have hw01 : slottedRootPhysWeight (0 + 1) = 67 := rfl
    have hstr0 : sizeClassStride 0 = 16 := rfl
    unfold SlottedChoice at hch
    rw [hsc0_z] at hge0 hch
    rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨by omega, fun h13 => by omega⟩

/-! ## 3. Exact `MallocngState` Conservation & Resize Step Lemmas -/

/-- Per-class nested group count `#{g ∈ st.groups | g.sc = sc ∧ g.mapPages = 0}`. -/
@[expose] def nestedGroupsAtSc (st : MallocngState) (sc : Nat) : Nat :=
  (st.groups.filter (fun g => (g.sc == sc) && (g.mapPages == 0))).length

/-- Whenever a step allocates a fresh `meta_area` (`freeMetaRing = []` and `availMetaCount ≤ 100`),
    `PoolStructInv.meta_supply` bounds `metaAreas.length ≤ (groups.length + 100) / 101`. -/
theorem metaAreas_le_of_meta_supply {st : MallocngState}
    (hp : PoolStructInv st)
    (hfree : st.freeMetaRing = [])
    (havail : st.availMetaCount ≤ 100) :
    st.metaAreas.length ≤ (st.groups.length + 100) / 101 := by
  have hms := hp.meta_supply
  rw [hfree] at hms
  simp only [List.length_nil] at hms
  omega

private theorem map_set_sum_rel {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (f : α → Nat) :
    ((xs.set i v).map f).sum + f (xs[i]'hi) = (xs.map f).sum + f v := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero => simp [List.set, List.sum_cons]; omega
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih hj
      simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem filter_set_len_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (hp : p v = p (xs[i]'hi)) :
    ((xs.set i v).filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp only [List.set, List.filter_cons, hp]
      cases p x <;> rfl
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hp
      have hrec := ih hj hp
      simp only [List.set, List.filter_cons]
      split <;> simp [hrec]

/-- `inPlaceResizeState` preserves `heapPhysUsed` and `heapSlotsUsed` identically. -/
theorem heapUsed_inPlaceResize {st : MallocngState} {gPos idx allocId newReq off : Nat}
    (hgPos : gPos < st.groups.length) :
    let st' := inPlaceResizeState st gPos idx allocId newReq off
    heapPhysUsed st' = heapPhysUsed st ∧
    heapSlotsUsed st' = heapSlotsUsed st := by
  dsimp only [heapPhysUsed, heapSlotsUsed, mappedGroupCount, inPlaceResizeState]
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only []
  have hsum := map_set_sum_rel st.groups hgPos
    { st.groups[gPos]'hgPos with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
    GroupDesc.physBytes
  have hlen := filter_set_len_eq st.groups hgPos
    { st.groups[gPos]'hgPos with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
    (fun g => decide (0 < g.mapPages)) rfl
  simp only [GroupDesc.physBytes] at hsum
  rw [hlen]; omega

/-- `mremapResizeState` (`0 < g.mapPages`, `0 < newPages`) adds `newPages * 4096 - g.mapPages * 4096`
    bytes and consumes **zero** net `vaSlots`. -/
theorem heapUsed_mremapResize {st : MallocngState} {gPos newPages allocId newReq off : Nat}
    (newGroupAddr : BitVec 64)
    (hgPos : gPos < st.groups.length)
    (hmp_old : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hmp_new : 0 < newPages) :
    let g := st.groups[gPos]'hgPos
    let st' := mremapResizeState st gPos newGroupAddr newPages allocId newReq off
    heapPhysUsed st' + g.mapPages * 4096 = heapPhysUsed st + newPages * 4096 ∧
    heapSlotsUsed st' = heapSlotsUsed st := by
  dsimp only [heapPhysUsed, heapSlotsUsed, mappedGroupCount, mremapResizeState]
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only []
  have hsum := map_set_sum_rel st.groups hgPos
    (mremapResizeGroup (st.groups[gPos]'hgPos) newGroupAddr newPages allocId newReq off)
    GroupDesc.physBytes
  have hlen := filter_set_len_eq st.groups hgPos
    (mremapResizeGroup (st.groups[gPos]'hgPos) newGroupAddr newPages allocId newReq off)
    (fun g => decide (0 < g.mapPages))
    (by simp [mremapResizeGroup, hmp_old, hmp_new])
  have hp1 : (mremapResizeGroup (st.groups[gPos]'hgPos) newGroupAddr newPages allocId newReq off).physBytes =
      newPages * 4096 := rfl
  have hp0 : (st.groups[gPos]'hgPos).physBytes = (st.groups[gPos]'hgPos).mapPages * 4096 := rfl
  rw [hp1, hp0] at hsum
  rw [hlen]; omega

/-! ## 4. `SlabPoolBounds`, `SlabPoolInv`, `steadyRootSlotWeight`, & Budget Sufficiency -/

/-- Maximum `altStackTotalPgLen` mapped by runtime signal-stack initialization outside
    `MallocngState` (`≤ 528,384` B and `2` `vaSlots`). -/
@[expose] def ALTSTACK_MAX_PHYS : Nat := 528384
@[expose] def ALTSTACK_VA_SLOTS : Nat := 2

/-- Configuration caps for `SlabPoolInv` and amortized slab-pool invariants. -/
structure SlabPoolBounds where
  physInit : Nat
  slotsInit : Nat
  maxMetaAreas : Nat
  maxSlottedPhys : Nat
  maxSlottedMappedGroups : Nat
  maxMetaPlusSlottedMapped : Nat
  deriving DecidableEq, Repr

/-- Amortized `mallocng` slab-pool invariant pairing `MallocngStateInv` and `PoolStructInv`
    with exact `(physTotal, slotsTotal)` conservation and whole-run slotted slab bounds. -/
structure SlabPoolInv (cfg : SlabPoolBounds) (st : MallocngState)
    (physTotal slotsTotal : Nat) : Prop where
  state_inv : MallocngStateInv st
  pool_inv : PoolStructInv st
  phys_conserved : cfg.physInit ≤ physTotal + heapPhysUsed st
  slots_conserved : cfg.slotsInit ≤ slotsTotal + heapSlotsUsed st
  meta_areas_le : st.metaAreas.length ≤ cfg.maxMetaAreas
  slotted_phys_le : slottedRootPhysUsed st ≤ cfg.maxSlottedPhys
  slotted_mapped_le : slottedMappedGroupCount st ≤ cfg.maxSlottedMappedGroups
  meta_plus_slotted_mapped_le :
    st.metaAreas.length + slottedMappedGroupCount st ≤ cfg.maxMetaPlusSlottedMapped
  med_nested_slots_le : ∀ sc, 9 ≤ sc → sc ≤ 19 → nestedSlotsAtSc st sc ≤ 159

/-- @[inv_witness SlabPoolInv] Initial `.bss` state satisfies `SlabPoolInv`. -/
theorem SlabPoolInv_empty (cfg : SlabPoolBounds) {brk0 : BitVec 64} {physTotal slotsTotal : Nat}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physTotal)
    (hslots : cfg.slotsInit ≤ slotsTotal) :
    SlabPoolInv cfg (.empty brk0) physTotal slotsTotal where
  state_inv := MallocngStateInv_init hmin hlim
  pool_inv := PoolStructInv_empty brk0
  phys_conserved := by simp [heapUsed_empty]; omega
  slots_conserved := by simp [heapUsed_empty]; omega
  meta_areas_le := by simp [MallocngState.empty]
  slotted_phys_le := by simp [slottedRootPhysUsed, MallocngState.empty]
  slotted_mapped_le := by simp [slottedMappedGroupCount, MallocngState.empty]
  meta_plus_slotted_mapped_le := by simp [slottedMappedGroupCount, MallocngState.empty]
  med_nested_slots_le := by intro _ _ _; simp [nestedSlotsAtSc, MallocngState.empty]

/-- Exact partition of `heapPhysUsed` and `heapSlotsUsed` into `meta_area`s, slotted root `mmap`
    groups (`sc < 48`), and individual `sc = 63` `mmap` groups under `MallocngStateInv`. -/
theorem heapUsed_partition_of_inv {st : MallocngState} (hinv : MallocngStateInv st) :
    heapPhysUsed st = 4096 * st.metaAreas.length + slottedRootPhysUsed st + mmap63PhysUsed st ∧
    heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * (st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := by
  have hgwf : ∀ g ∈ st.groups, GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpart : ∀ (gs : List GroupDesc),
      (∀ g ∈ gs, (g.sc < 48 ∨ g.sc = MMAP_SC) ∧ (g.sc = MMAP_SC → 0 < g.mapPages)) →
      (gs.map GroupDesc.physBytes).sum =
        ((gs.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum +
        ((gs.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum ∧
      (gs.filter (fun g => decide (0 < g.mapPages))).length =
        (gs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length +
        (gs.filter (fun g => g.sc == MMAP_SC)).length := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons g tl ih =>
      obtain ⟨hsc_or, hmp63⟩ := hgs g (List.mem_cons_self ..)
      obtain ⟨ih1, ih2⟩ := ih (fun x hx => hgs x (List.mem_cons_of_mem g hx))
      rcases hsc_or with hlt48 | heq63
      · have hne63 : (g.sc == MMAP_SC) = false := by
          unfold MMAP_SC; exact beq_false_of_ne (by omega)
        by_cases hmp : 0 < g.mapPages
        · simp only [List.map_cons, List.sum_cons, List.filter_cons,
            decide_eq_true_eq.mpr hlt48, decide_eq_true_eq.mpr hmp, hne63, Bool.and_self,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have hmpf : decide (0 < g.mapPages) = false := decide_eq_false hmp
          simp only [List.map_cons, List.sum_cons, List.filter_cons,
            decide_eq_true_eq.mpr hlt48, hmpf, hne63, Bool.and_false,
            ↓reduceIte, Bool.false_eq_true]
          omega
      · have hmp : 0 < g.mapPages := hmp63 heq63
        have hnlt : decide (g.sc < 48) = false := by
          unfold MMAP_SC at heq63; exact decide_eq_false (by omega)
        have hb63 : (g.sc == MMAP_SC) = true := beq_iff_eq.mpr heq63
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hnlt,
          decide_eq_true_eq.mpr hmp, hb63, Bool.false_and, ↓reduceIte, Bool.false_eq_true,
          List.length_cons]
        omega
  obtain ⟨hp1, hp2⟩ := hpart st.groups fun g hg =>
    ⟨(hgwf g hg).2.2.2.2.2.2.2.2.1, fun h63 => ((hgwf g hg).2.2.2.2.2.2.2.2.2.1 h63).2.1⟩
  unfold heapPhysUsed slottedRootPhysUsed mmap63PhysUsed heapSlotsUsed mappedGroupCount
  omega

/-- Per-slot weight bounding steady-state (`128 ≤ inUse` or `sc ∈ {7, 8}`) root `mmap` group count
    (`≥ 8,192` weight per root group across all `7 ≤ sc < 48`). -/
@[expose] def steadyRootSlotWeight (sc : Nat) : Nat :=
  if sc == 9 then 342
  else if sc == 10 then 410
  else if sc == 16 then 1640
  else slottedRootPhysWeight sc

/-- Steady-state root-`mmap` weight bounds across all `7 ≤ sc < 48` and `SlottedChoice`. -/
theorem steadyRootSlotWeight_bounds :
    (∀ {sc inUse cnt' : Nat}, GuardedRootMmapChoice sc inUse cnt' →
      (sc ≤ 8 ∨ 128 ≤ inUse) →
      8192 ≤ cnt' * steadyRootSlotWeight sc ∧
      ((sc = 15 ∨ sc = 19 ∨ sc = 23) → 31744 ≤ cnt' * steadyRootSlotWeight sc)) ∧
    (∀ {req sc : Nat}, 1 ≤ req → req < MMAP_THRESHOLD → SlottedChoice req sc →
      steadyRootSlotWeight sc ≤ 4 * req + 63 ∧
      (13 ≤ req → steadyRootSlotWeight sc ≤ 4 * req + 48)) := by
  refine ⟨?_, ?_⟩
  · intro sc inUse cnt' hch hsteady
    obtain ⟨hsc7, _, _, _, hpg_le, _, h78, h9⟩ := guardedRootMmap_bounds hch
    by_cases hsc8 : sc ≤ 8
    · obtain ⟨hcases, _⟩ := h78 hsc8
      rcases hcases with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
      · exact ⟨by decide, fun hp => by omega⟩
      · exact ⟨by decide, fun hp => by omega⟩
    · have hsc9 : 9 ≤ sc := by omega
      have hin128 : 128 ≤ inUse := by omega
      obtain ⟨hc9, hc10, hc16, hp32, h8192⟩ := h9 hsc9 hin128
      refine ⟨?_, ?_⟩
      · unfold steadyRootSlotWeight slottedRootPhysWeight
        by_cases e9 : sc = 9
        · have := hc9 e9; subst e9; simp; omega
        · by_cases e10 : sc = 10
          · have := hc10 e10; subst e10; simp; omega
          · by_cases e16 : sc = 16
            · have := hc16 e16; subst e16; simp; omega
            · have hpg := h8192 e9 e10 e16
              have n9 : (sc == 9) = false := beq_false_of_ne e9
              have n10 : (sc == 10) = false := beq_false_of_ne e10
              have n16 : (sc == 16) = false := beq_false_of_ne e16
              have hmul : 2 * (cnt' * sizeClassStride sc) = cnt' * (2 * sizeClassStride sc) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2 cnt', Nat.mul_assoc]
              simp only [n9, n10, n16, Bool.false_eq_true, ↓reduceIte,
                show ¬(sc ≤ 6) from by omega, show ¬(sc ≤ 8) from by omega]
              omega
      · intro hp
        have hc32 : cnt' = 32 := hp32 hp
        subst hc32
        rcases hp with rfl | rfl | rfl <;> decide
  · intro req sc hpos hreq hch
    have hsc0_lt : sizeToClass req < 48 := sizeToClass_lt_48 hreq
    by_cases hsc0_pos : 1 ≤ sizeToClass req
    · have hprev : sizeClassStride (sizeToClass req - 1) ≤ req + 3 :=
        sizeToClass_prev_stride_le hreq hsc0_pos
      have hprev16 : 16 ≤ sizeClassStride (sizeToClass req - 1) :=
        (sizeClassStride_bounds (by omega)).1
      have hfin := (by decide : ∀ s0 : Fin 48, 1 ≤ s0.val →
        steadyRootSlotWeight s0.val ≤ 4 * (sizeClassStride (s0.val - 1) - 3) + 48 ∧
        (s0.val < 32 ∧ s0.val % 2 = 0 ∧ s0.val ≠ 6 →
          steadyRootSlotWeight (s0.val + 1) ≤ 4 * (sizeClassStride (s0.val - 1) - 3) + 48))
        ⟨sizeToClass req, hsc0_lt⟩ hsc0_pos
      dsimp only [] at hfin
      rcases hch with rfl | ⟨hlt32, hev, hne6, rfl⟩
      · exact ⟨by omega, fun _ => by omega⟩
      · have hw1 := hfin.2 ⟨hlt32, hev, hne6⟩
        exact ⟨by omega, fun _ => by omega⟩
    · have hsc0_z : sizeToClass req = 0 := by omega
      have hge0 : req + 4 ≤ sizeClassStride (sizeToClass req) := sizeToClass_stride_ge hreq
      unfold SlottedChoice at hch
      rw [hsc0_z] at hge0 hch
      have hstr0 : sizeClassStride 0 = 16 := rfl
      have hw01 : steadyRootSlotWeight 0 = 34 ∧ steadyRootSlotWeight (0 + 1) = 67 := ⟨rfl, rfl⟩
      rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨by omega, fun _ => by omega⟩

/-- Default `.gib2` slab-pool bounds (`physInit = 1,341,648,896` B, `slotsInit = 130,798`
    `.gib2` `vaSlots`, `≤ 2,200` `meta_area` pages, `≤ 515,000,000` B slotted root `physBytes`,
    `≤ 54,200` combined `meta_area` + slotted root VMA units). -/
@[expose] def DEFAULT_SLAB_BOUNDS : SlabPoolBounds where
  physInit := DEFAULT_SLAB_PHYS_BUDGET - ALTSTACK_MAX_PHYS
  slotsInit := DEFAULT_SLAB_VA_SLOTS - ALTSTACK_VA_SLOTS
  maxMetaAreas := 2200
  maxSlottedPhys := 515000000
  maxSlottedMappedGroups := 52000
  maxMetaPlusSlottedMapped := 54200

/-- Parametric headroom theorem for any `cfg : SlabPoolBounds`: whenever live `sc = 63` usage and
    the next request's `realloc` cost plus desired margins fit inside `cfg.physInit` and
    `cfg.slotsInit`, `(physTotal, slotsTotal)` meets both `malloc` and `realloc` costs with the
    requested margins. -/
theorem slabPool_budget_sufficient {cfg : SlabPoolBounds} {st : MallocngState}
    {physTotal slotsTotal req mmapPhysCap mmapCntCap physMargin slotsMargin : Nat}
    (hinv : SlabPoolInv cfg st physTotal slotsTotal)
    (hm_phys : mmap63PhysUsed st ≤ mmapPhysCap)
    (hm_cnt : (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ mmapCntCap)
    (hphys_fit : 4096 * cfg.maxMetaAreas + cfg.maxSlottedPhys + mmapPhysCap +
      reallocPhysCost req + physMargin ≤ cfg.physInit)
    (hslots_fit : 2 * cfg.maxMetaPlusSlottedMapped + 2 * mmapCntCap +
      reallocSlotsCost req + slotsMargin ≤ cfg.slotsInit) :
    mallocPhysCost req ≤ reallocPhysCost req ∧
    mallocSlotsCost req ≤ reallocSlotsCost req ∧
    reallocPhysCost req + physMargin ≤ physTotal ∧
    reallocSlotsCost req + slotsMargin ≤ slotsTotal := by
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv hinv.state_inv
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := hs_part
  have hpc := hinv.phys_conserved
  have hsc := hinv.slots_conserved
  have hma := hinv.meta_areas_le
  have hsl := hinv.slotted_phys_le
  have hcomb := hinv.meta_plus_slotted_mapped_le
  unfold reallocPhysCost at hphys_fit ⊢
  unfold reallocSlotsCost at hslots_fit ⊢
  omega

/-- End-to-end `.gib2` budget sufficiency under `SlabPoolInv DEFAULT_SLAB_BOUNDS`:
    1. Regime 1 (`req ≤ 256 MiB`, `mmap63PhysUsed ≤ 280,000,000`, `mmap63Count ≤ 120`):
       `reallocPhysCost req + 250,000,000 ≤ physTotal` and `reallocSlotsCost req + 1,000 ≤ slotsTotal`;
    2. Regime 2 (`req ≤ 200 MiB`, `mmap63PhysUsed ≤ 570,000,000`, `mmap63Count ≤ 240`):
       `reallocPhysCost req + 35,000,000 ≤ physTotal` and `reallocSlotsCost req + 500 ≤ slotsTotal`;
    3. Every `__malloc_alloc_meta` `mmap` stays strictly below `.gib2` (`metaAllocShift ≤ 17`). -/
theorem default_slabPool_budget_sufficient {st : MallocngState} {physTotal slotsTotal : Nat}
    (hinv : SlabPoolInv DEFAULT_SLAB_BOUNDS st physTotal slotsTotal) :
    (∀ req, req ≤ SLAB_REGIME1_MAX_REQ →
      mmap63PhysUsed st ≤ 280000000 →
      (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ 120 →
        mallocPhysCost req ≤ reallocPhysCost req ∧
        mallocSlotsCost req ≤ reallocSlotsCost req ∧
        reallocPhysCost req + 250000000 ≤ physTotal ∧
        reallocSlotsCost req + 1000 ≤ slotsTotal) ∧
    (∀ req, req ≤ SLAB_REGIME2_MAX_REQ →
      mmap63PhysUsed st ≤ 570000000 →
      (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ 240 →
        mallocPhysCost req ≤ reallocPhysCost req ∧
        mallocSlotsCost req ≤ reallocSlotsCost req ∧
        reallocPhysCost req + 35000000 ≤ physTotal ∧
        reallocSlotsCost req + 500 ≤ slotsTotal) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < GIB2_SLOT_BYTES) := by
  refine ⟨?_, ?_, ?_⟩
  · intro req hreq hm_phys hm_cnt
    refine slabPool_budget_sufficient hinv hm_phys hm_cnt ?_ ?_
    · unfold SLAB_REGIME1_MAX_REQ at hreq
      unfold DEFAULT_SLAB_BOUNDS DEFAULT_SLAB_PHYS_BUDGET ALTSTACK_MAX_PHYS
        reallocPhysCost mallocPhysCost MMAP_THRESHOLD Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      dsimp only []
      by_cases hlt : req < 131052
      · simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
      · simp only [hlt, ↓reduceIte]; omega
    · unfold DEFAULT_SLAB_BOUNDS DEFAULT_SLAB_VA_SLOTS ALTSTACK_VA_SLOTS
        reallocSlotsCost mallocSlotsCost MMAP_THRESHOLD
      dsimp only []
      split <;> omega
  · intro req hreq hm_phys hm_cnt
    refine slabPool_budget_sufficient hinv hm_phys hm_cnt ?_ ?_
    · unfold SLAB_REGIME2_MAX_REQ at hreq
      unfold DEFAULT_SLAB_BOUNDS DEFAULT_SLAB_PHYS_BUDGET ALTSTACK_MAX_PHYS
        reallocPhysCost mallocPhysCost MMAP_THRESHOLD Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      dsimp only []
      by_cases hlt : req < 131052
      · simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
      · simp only [hlt, ↓reduceIte]; omega
    · unfold DEFAULT_SLAB_BOUNDS DEFAULT_SLAB_VA_SLOTS ALTSTACK_VA_SLOTS
        reallocSlotsCost mallocSlotsCost MMAP_THRESHOLD
      dsimp only []
      split <;> omega
  · intro hav0
    have hma := hinv.meta_areas_le
    dsimp only [DEFAULT_SLAB_BOUNDS] at hma
    exact metaAllocShift_le_17_of_avail0 hinv.state_inv
      (by unfold DEFAULT_SLAB_PHYS_BUDGET; omega) hav0

end VerifiedLibraries.Mallocng.Pure

end
