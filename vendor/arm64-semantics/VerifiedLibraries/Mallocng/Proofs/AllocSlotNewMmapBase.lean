/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure

/-!
# Shared Group Initialization & Root Consolidation Invariants (`AllocSlotNewMmapBase`)

Provides:
1. Standalone preservation theorems for the Phase 2 consolidation invariants (`hsc0_act`,
   `hlast0_sc`, `hsc48_stride`) across `insertRootMmapGroupState`.
2. `newGroupBodyTailSep` and bitfield packing helpers (`packMetaFlags_merge_u16`, `init_4a4_bv`,
   `bfxil_active_byte`).
3. `allocSlot_group_init_4a4`: shared verification of `alloc_slot+0x4a4 .. 0x524` +
   `0x8cc .. 0x924` -> `allocSlot_epilogue_240`, shared by both root `mmap` (`AllocSlotNewMmap`)
   and nested child group creation (`AllocSlotNewNested`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariant Preservation Lemmas -/

/-- `insertRootMmapGroupState` preserves `g.sc = 0 → g.activeIdx = g.lastIdx` (`0 < sc`). -/
theorem insertRootMmapGroupState_sc0_act {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hsc_pos : 0 < sc)
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h0
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h0
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at h0; omega

/-- `insertRootMmapGroupState` preserves `28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)` on single-slot
    `mmap` groups (`sc = 27` with `inUse = 0` produces `cnt = 1, mapPages = 1`). -/
theorem insertRootMmapGroupState_last0_sc27 {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hl0_new : lastIdx = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1))
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at hl0; exact hl0_new hl0

/-- `insertRootMmapGroupState` preserves `28 ≤ g.sc` when `lastIdx = 0 → 28 ≤ sc`. -/
theorem insertRootMmapGroupState_last0_sc {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hl0_new : lastIdx = 0 → 28 ≤ sc)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at hl0; exact hl0_new hl0

/-- `insertRootMmapGroupState` preserves `g.sc < 48 → g.stride < 2 ^ 31`. -/
theorem insertRootMmapGroupState_sc48_stride {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hmp_lt : mapPages * 4096 < 2 ^ 31)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.GroupDesc.stride, Pure.mkRootMmapGroup] at h48 ⊢
    unfold Pure.groupStride; split
    · split
      · omega
      · have := (Pure.sizeClassStride_bounds h48).2; omega
    · omega

/-! ## 2. Shared Group Body Predicate & Bitfield Helpers -/

def etaSimd (s : AtomSep.SimdRegs) : AtomSep.SimdRegs :=
  AtomSep.SimdRegs.mk s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
    s.v16 s.v17 s.v18 s.v19 s.v20 s.v21 s.v22 s.v23
    s.v24 s.v25 s.v26 s.v27 s.v28 s.v29 s.v30 s.v31

/-- Spatial body + end-canary + backing-tail predicate of `groupSepAt vg newG` beyond `[g, g + 12)`.
    When `isTrimmedSingleMmapGroup newG = true`, slot 0 is preserved as freshly `mmap`-ed zero bytes
    `[g + 12 .. g + mapPages * 4096 - 4)` for zero-preserving `enframe` / `calloc`. -/
@[irreducible] def newGroupBodyTailSepAt (vg : VaGranularity) (newG : Pure.GroupDesc) : SepProp :=
  let cnt := newG.lastIdx + 1
  let endAll := newG.groupAddr + BitVec.ofNat 64 (12 + cnt * newG.stride)
  (if isTrimmedSingleMmapGroup newG then
     ptsTo (newG.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
     ptsTo (newG.groupAddr + 16#64) .full (List.replicate (newG.mapPages * 4096 - 20) 0#8)
   else
     sepList (slotSep newG) newG.slots.zipIdx) ∗
  (if 0 < newG.mapPages then
    let mapBytes := newG.mapPages * 4096
    ptsTo endAll .full [0#8] ∗
    ptsToUninit (endAll + 1#64) (mapBytes - (13 + cnt * newG.stride)) ∗
    anonRange newG.groupAddr mapBytes ∗
    vmaTokenAt vg newG.groupAddr mapBytes
  else if 12 + cnt * newG.stride < newG.nestedBytes then
    ptsTo endAll .full [0#8] ∗
    ptsToUninit (endAll + 1#64) (newG.nestedBytes - (13 + cnt * newG.stride))
  else emp)

abbrev newGroupBodyTailSep (newG : Pure.GroupDesc) : SepProp :=
  newGroupBodyTailSepAt .gib64 newG

/-- Writing the low 16 bits `(w2_lo | (w21_old & 0xf000))` over a 64-bit word whose upper 52 bits
    already hold `mapPages <<< 12` yields `packMetaFlags lastIdx true sc mapPages`. -/
theorem packMetaFlags_merge_u16 {lastIdx sc mapPages : Nat} {w0 : BitVec 64}
    (hlast : lastIdx < 32) (hsc : sc < 48) (hmp : mapPages < 2 ^ 52)
    (hw0 : (w0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 mapPages <<< 12) :
    let lo16 : BitVec 16 := BitVec.truncate 16
      (((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 sc <<< 6)) |||
        (BitVec.zeroExtend 32 (BitVec.truncate 16 w0) &&& 0xfffff000#32))
    leBytes16 lo16 ++ (leBytes64 w0).drop 2 =
      leBytes64 (Pure.packMetaFlags lastIdx true sc mapPages) := by
  intro lo16
  let pf := Pure.packMetaFlags lastIdx true sc mapPages
  have hmp_mod : mapPages % 2 ^ 52 = mapPages := Nat.mod_eq_of_lt hmp
  have hw_lo16 : BitVec.truncate 16 w0 &&& 0xf000#16 = BitVec.ofNat 16 (mapPages % 16) <<< 12 := by
    have htr_and : BitVec.truncate 16 (w0 &&& 0xfffffffffffff000#64) = BitVec.truncate 16 w0 &&& 0xf000#16 := by
      ext i hi; simp [BitVec.truncate]
    rw [← htr_and, hw0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hlo16_eq : lo16 = BitVec.truncate 16 pf := by
    have hlo_w : BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 w0) &&& 0xfffff000#32) =
        BitVec.truncate 16 w0 &&& 0xf000#16 := by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
    have htr_or32 : ∀ a b : BitVec 32, BitVec.truncate 16 (a ||| b) = BitVec.truncate 16 a ||| BitVec.truncate 16 b :=
      fun a b => by ext i hi; simp [BitVec.truncate]
    have htr_or64 : ∀ a b : BitVec 64, BitVec.truncate 16 (a ||| b) = BitVec.truncate 16 a ||| BitVec.truncate 16 b :=
      fun a b => by ext i hi; simp [BitVec.truncate]
    have hpf_sh : BitVec.truncate 16 (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 16 (mapPages % 16) <<< 12 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    dsimp only [lo16, pf]; unfold Pure.packMetaFlags; simp only [↓reduceIte]
    rw [htr_or32, hlo_w, hw_lo16, htr_or64, hpf_sh]; congr 1
    exact (by decide : ∀ (l : Fin 32) (s : Fin 48),
      BitVec.truncate 16 ((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 s.val <<< 6)) =
        BitVec.truncate 16 (BitVec.ofNat 64 (l.val % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (s.val % 64) <<< 6)))
      ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩
  have hshr16 : w0 >>> 16 = pf >>> 16 := by
    have hw_shr : w0 >>> 16 = (w0 &&& 0xfffffffffffff000#64) >>> 16 := by
      ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
      by_cases h48 : i < 48
      · rw [(by decide : ∀ k : Fin 48, (0xfffffffffffff000#64 : BitVec 64).getLsbD (16 + k.val) = true) ⟨i, h48⟩, Bool.and_true]
      · rw [BitVec.getLsbD_of_ge w0 (16 + i) (by omega), Bool.false_and]
    have hpf_shr : pf >>> 16 = (BitVec.ofNat 64 mapPages <<< 12) >>> 16 := by
      have hlo0 : (BitVec.ofNat 64 (lastIdx % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (sc % 64) <<< 6)) >>> 16 = 0#64 :=
        (by decide : ∀ (l : Fin 32) (s : Fin 48),
          (BitVec.ofNat 64 (l.val % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (s.val % 64) <<< 6)) >>> 16 = 0#64)
          ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩
      ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      dsimp only [pf]; unfold Pure.packMetaFlags
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, ↓reduceIte]
      have h0 := congrArg (fun x : BitVec 64 => x.getLsbD i) hlo0
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0
      rw [h0, Bool.false_or]
    rw [hw_shr, hw0, hpf_shr]
  have hextr_hi : ∀ (v : BitVec 64) (k : Nat), 16 ≤ k →
      v.extractLsb' k 8 = (v >>> 16).extractLsb' (k - 16) 8 := fun v k hk => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16 + (k - 16) = k by omega]
  have hdrop_eq : (leBytes64 w0).drop 2 = (leBytes64 pf).drop 2 := by
    unfold leBytes64; simp only [List.drop]
    rw [hextr_hi w0 16 (by omega), hextr_hi w0 24 (by omega), hextr_hi w0 32 (by omega),
        hextr_hi w0 40 (by omega), hextr_hi w0 48 (by omega), hextr_hi w0 56 (by omega),
        hextr_hi pf 16 (by omega), hextr_hi pf 24 (by omega), hextr_hi pf 32 (by omega),
        hextr_hi pf 40 (by omega), hextr_hi pf 48 (by omega), hextr_hi pf 56 (by omega), hshr16]
  have hb0 : pf.extractLsb' 0 8 = (BitVec.truncate 16 pf).extractLsb' 0 8 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate]
  have hb1 : pf.extractLsb' 8 8 = (BitVec.truncate 16 pf).extractLsb' 8 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.truncate, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]; omega
  dsimp only [pf] at hlo16_eq hdrop_eq hb0 hb1
  rw [hlo16_eq, hdrop_eq]
  unfold leBytes64 leBytes16; simp [BitVec.truncate] at hb0 hb1 ⊢; exact ⟨hb0.symm, hb1.symm⟩

theorem init_4a4_bv {activeIdx lastIdx sc : Nat}
    (hsc : sc < 48) (hact_le : activeIdx ≤ lastIdx) (hlast : lastIdx < 32) :
    ((2#32 <<< (BitVec.ofNat 32 activeIdx).toNat) - 1#32 = Pure.fullSlotMask32 activeIdx) ∧
    ((2#32 <<< (BitVec.ofNat 32 lastIdx).toNat) + ~~~Pure.fullSlotMask32 activeIdx =
      (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx)) ∧
    (((BitVec.truncate 32 (BitVec.ofNat 64 lastIdx) &&& 0x1f#32) ||| 0x20#32) |||
        (BitVec.ofNat 32 sc <<< 6) =
      ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 sc <<< 6))) ∧
    (Pure.fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx)) := by
  have h12 : ∀ (a l : Fin 32), a.val ≤ l.val →
      ((2#32 <<< (BitVec.ofNat 32 a.val).toNat) - 1#32 = Pure.fullSlotMask32 a.val) ∧
      ((2#32 <<< (BitVec.ofNat 32 l.val).toNat) + ~~~Pure.fullSlotMask32 a.val =
        (Pure.fullSlotMask32 l.val &&& ~~~Pure.fullSlotMask32 a.val)) ∧
      (Pure.fullSlotMask32 a.val - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 a.val)) := by decide
  obtain ⟨ha, hf, hp⟩ := h12 ⟨activeIdx, by omega⟩ ⟨lastIdx, hlast⟩ hact_le
  have h3 : ∀ (l : Fin 32) (s : Fin 48),
      (((BitVec.truncate 32 (BitVec.ofNat 64 l.val) &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 s.val <<< 6) =
      ((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 s.val <<< 6))) := by decide
  exact ⟨ha, hf, h3 ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩, hp⟩

private theorem bfxil_active_byte_fin (a : Fin 32) (k : Fin 8) (bit : Bool) :
    ((bit && (224#8)[k.val] || (BitVec.ofNat 8 a.val)[k.val] && (31#8)[k.val]) &&
      (31#8)[k.val]) = (BitVec.ofNat 8 (a.val % 32))[k.val] := by
  revert a k bit; decide

theorem bfxil_active_byte {activeIdx : Nat} (hact : activeIdx < 32) (b0 : BitVec 8) :
    let w3 : BitVec 32 := (BitVec.zeroExtend 32 b0 &&& 0xffffffe0#32) |||
      (BitVec.ofNat 32 activeIdx &&& 0x1f#32)
    (BitVec.truncate 8 w3 &&& 0x1f#8) = BitVec.ofNat 8 (activeIdx % 32) := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  exact bfxil_active_byte_fin ⟨activeIdx, hact⟩ ⟨i, hi⟩ (b0[i])

/-! ## 3. Shared Group-Init & Empty-Ring Enqueue (`0x4a4 .. 0x524` + `0x8cc .. 0x924`) -/

set_option maxHeartbeats 400000 in
private theorem allocSlot_group_init_4fc {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {sc req : Nat} {st0 st₁ st' : Pure.MallocngState}
    {prevGroups : List Pure.GroupDesc} {newG : Pure.GroupDesc} {w_flags0 : BitVec 64} {b0 : BitVec 8}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb) (hsc : sc < 48)
    (hm_al : newG.metaAddr.toNat % 8 = 0) (hm_lim : newG.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hg_lim : newG.groupAddr.toNat + 16 ≤ USER_VA_LIMIT)
    (hprev : newG.prevMeta = newG.metaAddr) (hnext : newG.nextMeta = newG.metaAddr)
    (hfreeable : newG.freeable = true) (hg_sc : newG.sc = sc)
    (hact_le : newG.activeIdx ≤ newG.lastIdx) (hlast : newG.lastIdx < 32) (hmp52 : newG.mapPages < 2 ^ 52)
    (hav_eq : newG.availMask = Pure.fullSlotMask32 newG.activeIdx)
    (hfm_eq : newG.freedMask = Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx)
    (hw_flags : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 newG.mapPages <<< 12)
    (hx0 : rb.x0 = newG.groupAddr) (hx1 : rb.x1 = BitVec.ofNat 64 newG.activeIdx)
    (hx2 : rb.x2 = BitVec.zeroExtend 64
      (((BitVec.ofNat 32 newG.lastIdx &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 sc <<< 6)))
    (hx3 : rb.x3 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0))
    (hx19 : rb.x19 = newG.metaAddr) (hx22 : rb.x22 = pl.atomAddr malloc_contextAtomId)
    (hx23 : rb.x23 = BitVec.ofNat 64 sc) (hring_in : st₁.activeRings[sc]? = some [])
    (hgrps' : st'.groups = prevGroups ++ [newG]) (hok : Pure.AllocSlotPostOk sc req st' prevGroups.length)
    (hmono : Pure.AllocSlotMetaMono st0 st')
    (hring' : st'.activeRings[sc]? = some [newG.groupId])
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?) (htbl : st'.allocTable = st0.allocTable)
    (hact_head : activeHeadMetaAddr st' sc = newG.metaAddr)
    (hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st' sc physBudget' slotsBudget' =
      mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st₁ sc physBudget' slotsBudget')
    (hextra : AllocSlotExtraPost fastSmall sc req st0 st' prevGroups.length
      physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    let m := newG.metaAddr
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x4fc#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
        (allocSlotFullStackSep rb0 sp' sc ∗ allocMetaStateSepAt vg pl st₁ physBudget' slotsBudget' ∗
          sepList (groupSepAt vg) prevGroups ∗ ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
          ptsToU64 (m + 16#64) .full newG.groupAddr ∗
          ptsToU32 (m + 24#64) .full (Pure.fullSlotMask32 newG.activeIdx) ∗
          ptsToU32 (m + 28#64) .full (Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx) ∗
          ptsToU64 (m + 32#64) .full w_flags0 ∗
          ptsToU64 newG.groupAddr .full m ∗ ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG))
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp' m
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm_off : ∀ off : Nat, off ≤ 36 → (m + BitVec.ofNat 64 off).toNat = newG.metaAddr.toNat + off := fun off hoff => by
    dsimp only [m]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newG.metaAddr.toNat + off < 2 ^ 64)]
  have hm0_al : m.toNat % 8 = 0 ∧ m.toNat + 16 ≤ 2 ^ 64 ∧ m.toNat + 8 ≤ 2 ^ 64 :=
    ⟨hm_al, by dsimp only [m]; omega, by dsimp only [m]; omega⟩
  have hm8_al : (m + 8#64).toNat % 8 = 0 ∧ (m + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hm_off 8 (by omega)]
    exact ⟨by omega, by omega⟩
  have hm24_al : (m + 24#64).toNat % 4 = 0 ∧ (m + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hm_off 24 (by omega)]
    exact ⟨by omega, by omega⟩
  have hm32_al : (m + 32#64).toNat % 2 = 0 ∧ (m + 32#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, hm_off 32 (by omega)]
    exact ⟨by omega, by omega⟩
  have hg8_lim : (newG.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := by
    have h8 : (newG.groupAddr + 8#64).toNat = newG.groupAddr.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newG.groupAddr.toNat + 8 < 2 ^ 64)]
    omega
  have hact_al' : (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat % 8 = 0 ∧
      (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
    rw [active_addr_lsl3 ctxAddr hsc]
    exact ⟨by dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_align8 _ hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
           by dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_bound _ 8 hpl.ctx_bound (by omega)⟩
  obtain ⟨_, _, _, hpop_bv⟩ := init_4a4_bv hsc hact_le hlast
  rw [ptsToU64_eq_u16_rest (m + 32#64) .full w_flags0,
      show (m + 32#64) + 2#64 = m + 34#64 by bv_omega]
  have hrb : rb = MachineRegs.mk newG.groupAddr (BitVec.ofNat 64 newG.activeIdx)
      (BitVec.zeroExtend 64 (((BitVec.ofNat 32 newG.lastIdx &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 sc <<< 6)))
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0)) rb.x4 rb.x5 rb.x6 rb.x7 rb.x8 rb.x9 rb.x10 rb.x11
      rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 m rb.x20 rb.x21
      ctxAddr (BitVec.ofNat 64 sc) rb.x24 rb.x25 rb.x26 rb.x27
      rb.x28 rb.x29 rb.x30 sp' rb.pstate rb.fpsr (etaSimd rb.simd) := by
    dsimp only [ctxAddr, m, sp', etaSimd]
    conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx1, hx2, hx3, hx19, hx22, hx23, hsimd.sp_eq, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]
  sym_steps 10; sym_branch hcbz_next
  sym_steps 1; sym_branch hcbz_prev
  rw [allocMetaStateSepAt_eq_active_split pl st₁ hsc physBudget' slotsBudget',
      activeHeadMetaAddr_of_nil (st := st₁) hring_in, ← active_addr_lsl3 ctxAddr hsc]
  sym_steps 2; sym_branch hcbz_act
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub96_aligned16 hsp0
    (by have := Pure.allocSlotMaxDepth_le_6 sc; unfold allocSlotStackNeed at hsp_bound; omega)
  have hsp'_le : sp'.toNat + 96 ≤ 2 ^ 64 := by
    dsimp only [sp']
    have h60 : (0x60#64 : BitVec 64).toNat ≤ rb0.sp.toNat := by
      change 96 ≤ rb0.sp.toNat; unfold allocSlotStackNeed at hsp_bound; omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h60)]
    change rb0.sp.toNat - 96 + 96 ≤ 2 ^ 64; have := rb0.sp.isLt; omega
  have hsp_off : ∀ off : Nat, off ≤ 0x50 → (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : sp'.toNat + off < 2 ^ 64)]
  have hsp10_al : (sp' + 0x10#64).toNat % 8 = 0 ∧ (sp' + 0x10#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, hsp_off 0x10 (by omega)]; exact ⟨by omega, by omega⟩
  have hsp50_al : (sp' + 0x50#64).toNat % 8 = 0 ∧ (sp' + 0x50#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 0x50 from rfl, hsp_off 0x50 (by omega)]; exact ⟨by omega, by omega⟩
  unfold allocSlotFullStackSep
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ ptsTo m .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full 0#64 ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsTo (sp' + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
      ((∃ₛ activeByte : BitVec 8, ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
          ptsTo (newG.groupAddr + 8#64) .full [activeByte]) ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        StackBelow sp' (allocSlotStackNeed sc - 96) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st₁ sc physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) prevGroups ∗ ptsToU64 (m + 16#64) .full newG.groupAddr ∗
        ptsToU32 (m + 24#64) .full (Pure.popLowestBit32 (Pure.fullSlotMask32 newG.activeIdx)) ∗
        ptsToU32 (m + 28#64) .full (Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx) ∗
        ptsToU64 (m + 32#64) .full (Pure.packMetaFlags newG.lastIdx true sc newG.mapPages) ∗
        ptsToU64 newG.groupAddr .full m ∗ ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG))
    (by
      rw [ptsTo_pair64 m .full 0#64 0#64]
      have hor32 : ∀ a b : BitVec 64, BitVec.truncate 32 (a ||| b) = BitVec.truncate 32 a ||| BitVec.truncate 32 b :=
        fun a b => by ext i hi; simp [BitVec.truncate]
      have hand32 : ∀ a b : BitVec 64, BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b :=
        fun a b => by ext i hi; simp [BitVec.truncate]
      have htr_zext : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
        fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
      let v16 : BitVec 16 := BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 newG.lastIdx &&& 0x1f#32 ||| 0x20#32 ||| BitVec.ofNat 32 sc <<< 6) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 16 w_flags0) &&& 18446726485818470400#64)))))
      have hflags_bytes : ptsToU16 (m + 32#64) .full v16 ∗ ptsTo (m + 34#64) .full ((leBytes64 w_flags0).drop 2) =
          ptsToU64 (m + 32#64) .full (Pure.packMetaFlags newG.lastIdx true sc newG.mapPages) := by
        unfold ptsToU16 ptsToU64
        rw [← show (m + 32#64) + BitVec.ofNat 64 (leBytes16 v16).length = m + 34#64 by simp,
            ← ptsTo_append (by simp)]
        congr 1; dsimp only [v16]
        have htr16_64 : ∀ x : BitVec 32, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = BitVec.truncate 16 x :=
          fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
        have hand_w : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 16 w_flags0) &&& 18446726485818470400#64) =
            BitVec.zeroExtend 32 (BitVec.truncate 16 w_flags0) &&& 0xfffff000#32 := by
          ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
        simpa [htr16_64, hor32, htr_zext, hand_w] using packMetaFlags_merge_u16 hlast hsc hmp52 hw_flags
      let abOut : BitVec 8 := BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 b0 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 newG.activeIdx)) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1))))
      have hbfxil : abOut &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32) := by
        dsimp only [abOut]
        have htr8_64 : ∀ x : BitVec 32, BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x :=
          fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
        have hb0_32 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 :=
          by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
        have ha32 : BitVec.truncate 32 (BitVec.ofNat 64 newG.activeIdx) = BitVec.ofNat 32 newG.activeIdx :=
          (by decide : ∀ a : Fin 32, BitVec.truncate 32 (BitVec.ofNat 64 a.val) = BitVec.ofNat 32 a.val) ⟨newG.activeIdx, by omega⟩
        have hc0 : BitVec.truncate 32 (~~~BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1)) = 0xffffffe0#32 := rfl
        have hc1 : BitVec.truncate 32 (BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1)) = 0x1f#32 := rfl
        rw [htr8_64, hor32, hand32, hand32, hb0_32, hc0, hc1, ha32, htr_zext]
        exact bfxil_active_byte (by omega) b0
      have hex_ab : ptsTo (newG.groupAddr + 8#64) .full [abOut] ⊢
          (∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
            ptsTo (newG.groupAddr + 8#64) .full [ab]) :=
        Entails.trans (pure_sepConj_intro_left hbfxil (Entails.refl _))
          (sepExists_intro (fun ab : BitVec 8 => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
            ptsTo (newG.groupAddr + 8#64) .full [ab]) abOut)
      have hc1_32 : BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 := rfl
      simp only [hc1_32, hpop_bv]; rw [← hflags_bytes]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hex_ab)))))))
      dsimp only [abOut]; sep_frame) ?_
  sym_steps 6
  refine cnt_reaches_with_regs fun rb_end hrb_end => ?_
  have hgPos : prevGroups.length < st'.groups.length := by rw [hgrps', List.length_append]; simp
  have hg_at : st'.groups[prevGroups.length]'hgPos = newG := by simp [hgrps']
  have hpost_grps : allocSlotGroupsPostSepAt vg st' prevGroups.length =
      (sepList (groupSepAt vg) prevGroups ∗ groupSepPoppedForSlotAt vg newG) :=
    allocSlotGroupsPostSepAt_eq_append_singleton vg st' prevGroups newG hgrps'
  have hnewG_pop : groupSepPoppedForSlotAt vg newG =
      (ptsTo m .full (leBytes64 m ++ leBytes64 m) ∗
        ptsToU64 (m + 16#64) .full newG.groupAddr ∗
        ptsToU32 (m + 24#64) .full (Pure.popLowestBit32 (Pure.fullSlotMask32 newG.activeIdx)) ∗
        ptsToU32 (m + 28#64) .full (Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx) ∗
        ptsToU64 (m + 32#64) .full (Pure.packMetaFlags newG.lastIdx true sc newG.mapPages) ∗
        ptsToU64 newG.groupAddr .full m ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
          ptsTo (newG.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG) := by
    unfold groupSepPoppedForSlotAt groupSepPoppedAt groupSepAt newGroupBodyTailSepAt
    by_cases htr : isTrimmedSingleMmapGroup newG = true
    · have hmp_pos : 0 < newG.mapPages := (by simpa [isTrimmedSingleMmapGroup] using htr :
        newG.sc < 48 ∧ newG.lastIdx = 0 ∧ 0 < newG.mapPages ∧ _).2.2.1
      simp only [htr, ↓reduceIte, hmp_pos]
      have hstr_eq : ({ newG with availMask := Pure.popLowestBit32 newG.availMask }).stride = newG.stride := rfl
      rw [hstr_eq]
      dsimp only [m]
      rw [ptsTo_pair64 newG.metaAddr .full newG.metaAddr newG.metaAddr, hprev, hnext, hfreeable,
          hg_sc, hav_eq, hfm_eq]
      sep_perm
    · simp only [htr, Bool.false_eq_true, ↓reduceIte]
      rw [slotSep_with_availMask]
      have hstr_eq : ({ newG with availMask := Pure.popLowestBit32 newG.availMask }).stride = newG.stride := rfl
      rw [hstr_eq]
      dsimp only [m]
      rw [ptsTo_pair64 newG.metaAddr .full newG.metaAddr newG.metaAddr, hprev, hnext, hfreeable,
          hg_sc, hav_eq, hfm_eq]
      sep_perm
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_end ∗
      allocSlotFastStackSep rb0 sp' sc ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      allocSlotGroupsPostSepAt vg st' prevGroups.length)
    (by
      unfold allocSlotFastStackSep
      rw [allocMetaStateSepAt_eq_active_split pl st' hsc physBudget' slotsBudget',
          hact_head, hnon_act, ← active_addr_lsl3 ctxAddr hsc, hpost_grps, hnewG_pop]
      dsimp only [m]
      sep_frame) ?_
  have hf_end : AllocSlotFrameFast rb0 rb_end := by
    subst hrb_end
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
      hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  obtain ⟨_, hmask_ne, hctz0, _⟩ := Pure.newGroupMask_props hact_le hlast
  exact allocSlot_epilogue_240 hcode hsp0 hsp_bound hf_end hgPos hok hmono
    (by rw [hg_at]; exact hring') hring_lt htbl (by rw [hg_at, hav_eq]; exact hmask_ne)
    (by subst hrb_end; rw [hg_at, hav_eq, hctz0]; rfl)
    hextra hphys_hi hslots_hi hphys_cap

/-- Shared group-init & empty-ring enqueue tail (`alloc_slot+0x4a4 .. 0x524` + `0x8cc .. 0x924`
    -> `allocSlot_epilogue_240`), used by both root `mmap` (`AllocSlotNewMmap`) and nested child
    group creation (`AllocSlotNewNested`). -/
theorem allocSlot_group_init_4a4 {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {sc req : Nat} {st0 st_in st' : Pure.MallocngState}
    {prevGroups : List Pure.GroupDesc} {newG : Pure.GroupDesc} {w_flags0 : BitVec 64}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb) (hsc : sc < 48)
    (hm_al : newG.metaAddr.toNat % 8 = 0) (hm_lim : newG.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hg_al : newG.groupAddr.toNat % 16 = 0) (hg_lim : newG.groupAddr.toNat + 16 ≤ USER_VA_LIMIT)
    (hprev : newG.prevMeta = newG.metaAddr) (hnext : newG.nextMeta = newG.metaAddr)
    (hfreeable : newG.freeable = true) (hg_sc : newG.sc = sc)
    (hact_le : newG.activeIdx ≤ newG.lastIdx) (hlast : newG.lastIdx < 32) (hmp52 : newG.mapPages < 2 ^ 52)
    (hav_eq : newG.availMask = Pure.fullSlotMask32 newG.activeIdx)
    (hfm_eq : newG.freedMask = Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx)
    (hw_flags : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 newG.mapPages <<< 12)
    (hx0 : rb.x0 = newG.groupAddr) (hx1 : rb.x1 = BitVec.ofNat 64 newG.activeIdx)
    (hx2 : rb.x2 = BitVec.ofNat 64 newG.lastIdx) (hx19 : rb.x19 = newG.metaAddr)
    (hx21 : (BitVec.truncate 32 rb.x21 &&& 0x3f#32) = BitVec.ofNat 32 sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc) (hx28 : rb.x28 = BitVec.ofNat 64 (newG.lastIdx + 1))
    (husg_len : st_in.usageByClass.length = 48) (hring_in : st_in.activeRings[sc]? = some [])
    (hgrps' : st'.groups = prevGroups ++ [newG]) (hok : Pure.AllocSlotPostOk sc req st' prevGroups.length)
    (hmono : Pure.AllocSlotMetaMono st0 st')
    (hring' : st'.activeRings[sc]? = some [newG.groupId])
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?) (htbl : st'.allocTable = st0.allocTable)
    (hact_head : activeHeadMetaAddr st' sc = newG.metaAddr)
    (hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st' sc physBudget' slotsBudget' =
      mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId)
        { st_in with usageByClass := (st_in.usageByClass.set sc
            (st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1))) }
        sc physBudget' slotsBudget')
    (hextra : AllocSlotExtraPost fastSmall sc req st0 st' prevGroups.length
      physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    let m := newG.metaAddr
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x4a4#64)
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st_in physBudget' slotsBudget' ∗ sepList (groupSepAt vg) prevGroups ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
        ptsToU64 (m + 32#64) .full w_flags0 ∗
        ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
        ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp' m
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm_off : ∀ off : Nat, off ≤ 36 → (m + BitVec.ofNat 64 off).toNat = newG.metaAddr.toNat + off := fun off hoff => by
    dsimp only [m]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newG.metaAddr.toNat + off < 2 ^ 64)]
  have hm16_al : (m + 16#64).toNat % 8 = 0 ∧ (m + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hm_off 16 (by omega)]; exact ⟨by omega, by omega⟩
  have hm24_al : (m + 24#64).toNat % 4 = 0 ∧ (m + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hm_off 24 (by omega)]; exact ⟨by omega, by omega⟩
  have hm28_al : (m + 28#64).toNat % 4 = 0 ∧ (m + 28#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, hm_off 28 (by omega)]; exact ⟨by omega, by omega⟩
  have hg0_al : newG.groupAddr.toNat % 8 = 0 ∧ newG.groupAddr.toNat + 8 ≤ 2 ^ 64 ∧
      (newG.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := by
    have h8 : (newG.groupAddr + 8#64).toNat = newG.groupAddr.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newG.groupAddr.toNat + 8 < 2 ^ 64)]
    exact ⟨by omega, by omega, by omega⟩
  have husg_off : (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * s.val)) ⟨sc, hsc⟩
  have husg_al : (ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3).toNat % 8 = 0 ∧
      (ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
    rw [husg_off]
    exact ⟨by dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_align8 _ hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
           by dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_bound _ 8 hpl.ctx_bound (by omega)⟩
  obtain ⟨hav_bv, hfm_bv, hlo_bv, _⟩ := init_4a4_bv hsc hact_le hlast
  let st₁ : Pure.MallocngState := { st_in with usageByClass := (st_in.usageByClass.set sc
    (st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1))) }
  rw [allocMetaStateSep_eq_usage_split pl st_in hsc physBudget' slotsBudget', hmca, ← husg_off]
  have hrb0 : rb = MachineRegs.mk newG.groupAddr (BitVec.ofNat 64 newG.activeIdx)
      (BitVec.ofNat 64 newG.lastIdx) rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 rb.x8 rb.x9 rb.x10 rb.x11
      rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 m rb.x20 rb.x21
      (Arm64.Obj.pageOf ctxAddr) (BitVec.ofNat 64 sc) rb.x24 rb.x25 rb.x26 rb.x27
      (BitVec.ofNat 64 (newG.lastIdx + 1)) rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr (etaSimd rb.simd) := by
    dsimp only [ctxAddr, m, etaSimd]
    conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx1, hx2, hx19, hx22, hmca, hx23, hx28, AtomSep.SimdRegs.eta_eq rb.simd]
  have hsh1 : (BitVec.truncate 32 (BitVec.ofNat 64 newG.activeIdx)).toNat % 32 = (BitVec.ofNat 32 newG.activeIdx).toNat :=
    (by decide : ∀ a : Fin 32, (BitVec.truncate 32 (BitVec.ofNat 64 a.val)).toNat % 32 = (BitVec.ofNat 32 a.val).toNat) ⟨newG.activeIdx, by omega⟩
  have hsh2 : (BitVec.truncate 32 (BitVec.ofNat 64 newG.lastIdx)).toNat % 32 = (BitVec.ofNat 32 newG.lastIdx).toNat :=
    (by decide : ∀ l : Fin 32, (BitVec.truncate 32 (BitVec.ofNat 64 l.val)).toNat % 32 = (BitVec.ofNat 32 l.val).toNat) ⟨newG.lastIdx, hlast⟩
  have hc2 : BitVec.truncate 32 (2#64 : BitVec 64) = 2#32 := rfl
  have hc1 : BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 := rfl
  rw [hrb0]
  sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 11
  simp only [hc2, hc1, hsh1, hsh2, hav_bv]
  sym_steps 9
  rw [husg_off]
  have hmvn_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      ~~~BitVec.zeroExtend 64 (Pure.fullSlotMask32 newG.activeIdx)) = ~~~Pure.fullSlotMask32 newG.activeIdx := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  have husg_set_self : st₁.usageByClass.getD sc 0#64 =
      st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1) := by
    dsimp only [st₁]; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hnon_usg : mallocCtxNonUsageSepAt vg pl st₁ sc physBudget' slotsBudget' =
      mallocCtxNonUsageSepAt vg pl st_in sc physBudget' slotsBudget' := by
    unfold mallocCtxNonUsageSepAt; dsimp only; let ca := pl.atomAddr malloc_contextAtom.id
    rw [mallocCtxHeadSep_congr (st := st_in) (st' := st₁) ca rfl rfl,
        mallocCtxMidSep_congr (st := st_in) (st' := st₁) ca rfl rfl rfl rfl rfl rfl rfl rfl,
        mallocCtxActiveSep_congr (st := st_in) (st' := st₁) ca rfl rfl,
        mallocCtxUnmapSep_congr (st := st_in) (st' := st₁) ca rfl,
        mallocCtxBouncesSep_congr (st := st_in) (st' := st₁) ca rfl,
        mallocCtxTailSep_congr (st := st_in) (st' := st₁) ca rfl rfl rfl rfl rfl rfl rfl rfl,
        mallocCtxUsageRestSep_congr (st := st_in) (st' := st₁) ca fun j hj => by
          simp only [st₁, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]]
  refine cnt_reaches_with_regs fun rb_4f8 hrb_4f8 => ?_
  have hx0_4f8 : rb_4f8.x0 = newG.groupAddr := by rw [hrb_4f8]
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_4f8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
      (allocSlotFullStackSep rb0 sp' sc ∗ allocMetaStateSepAt vg pl st₁ physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) prevGroups ∗ ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToU64 (m + 16#64) .full newG.groupAddr ∗ ptsToU32 (m + 24#64) .full (Pure.fullSlotMask32 newG.activeIdx) ∗
        ptsToU32 (m + 28#64) .full (Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx) ∗
        ptsToU64 (m + 32#64) .full w_flags0 ∗ ptsToU64 newG.groupAddr .full m ∗
        ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG))
    (by rw [allocMetaStateSep_eq_usage_split pl st₁ hsc physBudget' slotsBudget', hmca,
            husg_set_self, hnon_usg, hmvn_eq, hfm_bv]; sep_frame) ?_
  let inst4f8 : Instr := .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 8#64)
  have hdec4f8 : Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x4f8) = some inst4f8 := by
    have hw : word32OfBytesLE alloc_slotAtom.bytes 0x4f8 = 0x39402003#32 := by decide +kernel
    rw [hw]; decide
  have had4f8 : AtomSep.evalMemReadAddr? (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 0x4f8)
      inst4f8 rb_4f8 = some (newG.groupAddr + 8#64, 1) := by
    dsimp only [inst4f8, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
    have hr0 : rb_4f8.readReg64 (.gpr 0#5) = rb_4f8.x0 := rfl; rw [hr0, hx0_4f8]
  refine step_noReloc_read_uninit deps hcode (off := 0x4f8) (inst := inst4f8)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec4f8 rfl had4f8 ?_
  intro bs1 hbs1; rcases bs1 with _ | ⟨b0, _ | _⟩
  · simp at hbs1
  · refine ⟨_, rfl, ?_⟩
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0x4f8 + 4#64 = 0x4fc#64 from rfl]
    refine cnt_reaches_with_regs fun rb_4fc hrb_4fc => ?_
    have hsp_4fc : rb_4fc.sp = rb0.sp - 0x60#64 := by rw [hrb_4fc, hrb_4f8]; exact hsimd.sp_eq
    have hsimd_eq : rb_4fc.simd = etaSimd rb.simd := by rw [hrb_4fc, hrb_4f8]; rfl
    have hf_4fc : AllocSlotSimd rb0 rb_4fc := ⟨hsp_4fc,
      by rw [hsimd_eq]; exact hsimd.d8_eq, by rw [hsimd_eq]; exact hsimd.d9_eq,
      by rw [hsimd_eq]; exact hsimd.d10_eq, by rw [hsimd_eq]; exact hsimd.d11_eq,
      by rw [hsimd_eq]; exact hsimd.d12_eq, by rw [hsimd_eq]; exact hsimd.d13_eq,
      by rw [hsimd_eq]; exact hsimd.d14_eq, by rw [hsimd_eq]; exact hsimd.d15_eq⟩
    have hx2_4fc : rb_4fc.x2 = BitVec.zeroExtend 64
        (((BitVec.ofNat 32 newG.lastIdx &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 sc <<< 6)) := by
      have hx21_w : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x21) &&& 270582939711#64) =
          BitVec.ofNat 32 sc := by
        rw [← hx21]; ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
      rw [hrb_4fc, hrb_4f8]
      dsimp only [AtomSep.applyAddrWritebackPure, MachineRegs.writeReg, MachineRegs.writeGpr]
      rw [hx21_w]
      exact (by decide : ∀ (l : Fin 32) (s : Fin 48),
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 l.val)) &&& 133143986207#64)) |||
              137438953504#64)) |||
            BitVec.zeroExtend 64 (BitVec.ofNat 32 s.val <<< 6))) =
        BitVec.zeroExtend 64 (((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 s.val <<< 6)))
        ⟨newG.lastIdx, hlast⟩ ⟨sc, hsc⟩
    exact allocSlot_group_init_4fc (st₁ := st₁) (b0 := b0) hpl hcode hsp0 hsp_bound hf_4fc hsc hm_al hm_lim hg_lim
      hprev hnext hfreeable hg_sc hact_le hlast hmp52 hav_eq hfm_eq hw_flags
      (by rw [hrb_4fc, hrb_4f8]; rfl) (by rw [hrb_4fc, hrb_4f8]; rfl) hx2_4fc
      (by rw [hrb_4fc, hrb_4f8]; dsimp only [AtomSep.applyAddrWritebackPure, MachineRegs.writeReg, MachineRegs.writeGpr]; exact (by decide : ∀ b : BitVec 8, BitVec.zeroExtend 64 (BitVec.truncate 32 (AtomSep.decodeMemSizedPure .B8 false [b] 0)) = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) b0)
      (by rw [hrb_4fc, hrb_4f8]; rfl) (by rw [hrb_4fc, hrb_4f8]; rfl) (by rw [hrb_4fc, hrb_4f8]; rfl)
      (by dsimp only [st₁]; exact hring_in) hgrps' hok hmono hring' hring_lt htbl hact_head hnon_act
      hextra hphys_hi hslots_hi hphys_cap
  · simp at hbs1

end VerifiedLibraries.Mallocng

end
