/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.ClearDecomp

/-!
# Machine Verification of `hashbrown_clear` (`CaseStudies.Hashbrown.Proofs.Clear`)

Verifies `hashbrown_clear(&mut map)` against `hbClearSpec` via VDec V2 + IPM:
- Fast path (`items == 0`): returns immediately without calling `memset`, preserving `entries`
  unchanged (`m = []` since `entries.countP BucketEntry.isFull = 0`).
- Non-empty path (`items ≠ 0`): calls `memset(ctrl, 0xff, bucket_mask + 9)` on the allocated
  control array, recomputes `growth_left = fullCapacity buckets`, resets `(growth_left, items)` to
  `(fullCapacity buckets, 0)`, and forgets all `.full` bucket slots to `ptsToUninit` (`BucketSlotOwn .empty`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.MuslRust
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.ClearDecomp

/-! ## 1. Pure & Spatial Helper Lemmas -/

private theorem refinesAssocMap_nil_of_countP_zero {entries : List BucketEntry}
    (hcnt : entries.countP BucketEntry.isFull = 0) :
    RefinesAssocMap entries [] := by
  refine ⟨List.Pairwise.nil, hcnt, fun k v => ⟨fun h => by simp [assocLookup] at h, ?_⟩⟩
  rintro ⟨idx, hget⟩
  have hmem : BucketEntry.full k v ∈ entries := List.mem_of_getElem? hget
  have hall := List.countP_eq_zero.mp hcnt
  exact absurd rfl (hall _ hmem)

private theorem allocated_of_items_ne_zero {entries : List BucketEntry}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items)
    (hne : items ≠ 0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
  rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact absurd h0 hne
  · exact ⟨k, hk2, hk30, hlen⟩

private theorem replicate_append_replicate {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, n, _ => by simp
  | m + 1, n, x => by
    rw [List.replicate_succ, List.cons_append, replicate_append_replicate m n x,
      Nat.succ_add, List.replicate_succ]

private theorem mirrorCtrlBytes_length_of_pow2 {k : Nat} {primary : List (BitVec 8)}
    (hk2 : 2 ≤ k) (hlen : primary.length = 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) primary).length = 2 ^ k + 8 := by
  unfold mirrorCtrlBytes
  split
  · next h4 => simp [h4, hlen]
  · next h4 =>
    have hk3 : 3 ≤ k := by
      match k with
      | 0 | 1 => omega
      | 2 => exact absurd rfl h4
      | _ + 3 => omega
    have h8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    simp [List.length_append, List.length_take, hlen, Nat.min_eq_left h8]

private theorem replicate_tagEmpty_eq_mirrorCtrlBytes {k : Nat} (hk2 : 2 ≤ k) :
    List.replicate (2 ^ k + 8) TAG_EMPTY =
      mirrorCtrlBytes (2 ^ k) ((List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte) := by
  have hmap :
      (List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte =
        List.replicate (2 ^ k) TAG_EMPTY := by
    simp [List.map_replicate, BucketEntry.ctrlByte]
  rw [hmap]
  unfold mirrorCtrlBytes
  split
  · next h4 =>
    rw [h4, replicate_append_replicate, replicate_append_replicate]
  · next h4 =>
    have hk3 : 3 ≤ k := by
      match k with
      | 0 | 1 => omega
      | 2 => exact absurd rfl h4
      | _ + 3 => omega
    have h8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    rw [List.take_replicate, Nat.min_eq_left h8, replicate_append_replicate]

private theorem filterMap_key_replicate_empty :
    ∀ n : Nat, (List.replicate n BucketEntry.empty).filterMap BucketEntry.key? = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    exact filterMap_key_replicate_empty n

private theorem swissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    SwissTableInv (List.replicate (2 ^ k) BucketEntry.empty) (fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [List.countP_replicate, BucketEntry.isFull]
  · simp [List.countP_replicate, BucketEntry.isDeleted]
  · rw [filterMap_key_replicate_empty]
    exact List.Pairwise.nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

private theorem refinesAssocMap_replicate_empty (n : Nat) :
    RefinesAssocMap (List.replicate n BucketEntry.empty) [] := by
  apply refinesAssocMap_nil_of_countP_zero
  simp [List.countP_replicate, BucketEntry.isFull]

private theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    fullCapacity (2 ^ k) < 2 ^ 64 := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
  unfold fullCapacity
  split
  · omega
  · split <;> omega

private theorem clear_growthLeft_bv_eq {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k - 1)
    let q := (mask + 1#64) >>> 3
    (if BitVec.ult mask 8#64 then mask else (q <<< 3) - q) =
      BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
  dsimp only
  by_cases hk_le3 : k ≤ 3
  · have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl <;> decide
  · have hk4 : 4 ≤ k := by omega
    have h16 : 16 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
      omega
    have hmask_toNat : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hult_false : BitVec.ult (BitVec.ofNat 64 (2 ^ k - 1)) 8#64 = false := by
      simp [BitVec.ult, hmask_toNat]
      omega
    rw [hult_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hmask_toNat, BitVec.toNat_ofNat]
      change (2 ^ k - 1 + 1) % 2 ^ 64 = 2 ^ k % 2 ^ 64
      omega
    rw [hadd1]
    have hdiv8_mul : (2 ^ k / 8) * 8 = 2 ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      change (2 ^ m * 8) / 8 * 8 = 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
    have hq_toNat : ((BitVec.ofNat 64 (2 ^ k)) >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.shiftRight_eq_div_pow (2 ^ k) 3
    have hlsl_toNat : ((((BitVec.ofNat 64 (2 ^ k)) >>> 3) <<< 3)).toNat = (2 ^ k / 8) * 8 := by
      rw [BitVec.toNat_shiftLeft, hq_toNat, Nat.shiftLeft_eq]
      change ((2 ^ k / 8) * 8) % 2 ^ 64 = (2 ^ k / 8) * 8
      exact Nat.mod_eq_of_lt (by omega)
    have hcap_eq : fullCapacity (2 ^ k) = (2 ^ k / 8) * 7 := by
      unfold fullCapacity
      split
      · omega
      · split
        · omega
        · rfl
    rw [hcap_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hlsl_toNat, hq_toNat, BitVec.toNat_ofNat]
    omega

private theorem tableBucketsPrefixOwn_to_empty (ctrl : BitVec 64)
    (entries : List BucketEntry) (buckets : Nat) :
    ∀ n : Nat, n ≤ buckets →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (List.replicate buckets BucketEntry.empty) n
  | 0, _ => bupd_intro emp
  | n + 1, hn => by
    unfold TableBucketsPrefixOwn
    have hrep : ((List.replicate buckets BucketEntry.empty)[n]?).getD .empty = .empty := by
      rw [List.getElem?_replicate]
      simp [show n < buckets by omega]
    rw [hrep]
    iStart
    iMod (tableBucketsPrefixOwn_to_empty ctrl entries buckets n (by omega)) as hpref'
    iMod (bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)) as hslot'
    iModIntro
    dsimp only [BucketSlotOwn]
    iFrame!

private theorem tableBucketsOwn_to_empty (ctrl : BitVec 64) (entries : List BucketEntry) :
    TableBucketsOwn ctrl entries ⊢
      |==> TableBucketsOwn ctrl (List.replicate entries.length BucketEntry.empty) := by
  unfold TableBucketsOwn
  rw [List.length_replicate]
  exact tableBucketsPrefixOwn_to_empty ctrl entries entries.length entries.length (Nat.le_refl _)

/-! ## 2. V2 Call Specs & Machine Proofs (`hb_clear_atom_ok` & `hb_clear_ok`) -/

private abbrev memsetCallSpec (oldBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3 0
    (pre := fun dst _ n =>
      ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldBs)
    (post := fun dst c n ret =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗
      ⌜ret = dst⌝)

private abbrev hbClearCallSpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) : CallSpec :=
  CallSpec.fn1 64
    (pre := fun x0 => ⌜x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m)
    (post := fun _ _ =>
      ∃ₛ entries' : List BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
        U64MapOwn block mapPtr entries' [])

/-- Atom-level contract for `hbClearAtom` (`hashbrown_clear`). -/
theorem hb_clear_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hven : pl.veneerAt hbClearAtom.id 0x2c = none)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.atomAddr hbClearAtom.id) ctx (hbClearSpec block mapPtr entries m) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded hbClearAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        rw [hbClear_relocs_eq] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hven
  have hmemsetV2 : ∀ oldBs : List (BitVec 8),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (memsetCallSpec oldBs) := fun oldBs =>
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ _ => Entails.rfl) (hmemset oldBs)
  refine VDec.V2.liftFn_abiCallOk_decompiled hbClearAtom hbClearMachCFG hbClearHints hbClearIR
    (hbClearCallSpec block mapPtr entries m) hcode hvenLoaded hbClear_decompiled ?_
    (hchkSpec := by dsimp only [hbClearCallSpec, CallSpec.fn1]; decide)
  v2_start
  iUnfold [hbClearCallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    U64MapOwn, rawMapHdrOwn, ptsToU64]
  iDestruct H1 as %hx0
  iDestruct H11 as ⟨h, [%hmap_pure [hctrl hmask hgl hitems] hback]⟩
  subst hx0
  rcases hmap_pure with ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
  wp_steps
  wp_branch
  · -- Fast path: `items == 0` -> blk 5 (`ret`)
    intro hzero
    wp_steps
    wp_ret
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hzero
    have hit0 : h.items.toNat = 0 := by
      have : h.items = 0#64 := eq_of_beq hzero
      simp [this]
    have hcnt0 : entries.countP BucketEntry.isFull = 0 := by
      rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hcnt, _⟩
      · rfl
      · omega
    iExists entries
    iSplit
    · exact ⟨rfl, Nat.le_refl _⟩
    · iExists h
      iSplit
      · exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv, refinesAssocMap_nil_of_countP_zero hcnt0⟩
      · iFrame!
  · -- Non-empty path: `items ≠ 0` -> blk 1 -> blk 2 (`memset`) -> blk 4 (`storePair64`) -> blk 5
    intro hnz
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hnz
    have hit_ne : h.items.toNat ≠ 0 := by
      intro h0
      have : h.items = 0#64 := BitVec.eq_of_toNat_eq h0
      simp [this] at hnz
    obtain ⟨k, hk2, hk30, hlen_pow2⟩ := allocated_of_items_ne_zero hinv hit_ne
    have hpow_lo : 4 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
      omega
    have hpow_hi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
    have hne_empty : entries.isEmpty = false := by
      cases entries with
      | nil => simp at hlen_pow2; omega
      | cons _ _ => rfl
    iUnfold [TableBackingOwn]
    rw [hne_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iDestruct hback as [%hback_pure hblk hbuckets hctrl_bytes]
    rcases hback_pure with
      ⟨hbmask, _hgl_bv, _hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
    wp_steps
    wp_branch
    · -- Unreachable branch: `bucketMask == 0` impossible since `buckets = 2^k ≥ 4`
      intro hbmask0
      simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbmask0
      have h0 : h.bucketMask = 0#64 := eq_of_beq hbmask0
      rw [hbmask, hlen_pow2] at h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      change 2 ^ k - 1 = 0 at ht
      omega
    · -- Main branch: blk 2 (`memset`) -> blk 4 (`storePair64`) -> blk 5 (`ret`)
      intro _
      wp_steps
      let oldBs := mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)
      have hsym0 :
          (VDec.V2.CallCfg.ofFn pl hbClearMachCFG hbClearHints
            ((CallSig.c 1 1 64).stackNeed - hbClearHints.layout.frameSize)
            (CallSig.c 1 1 64).flavor).symAddr 0 = pl.symAddr "memset" := by
        simp [VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hbClearMachCFG]
      iDestruct (hsym0 ▸ hmemsetV2 oldBs) as #hmemsetSpec
      have hctrl_bnd : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64 := by
        unfold tableAllocBytes at halloc_u64
        rw [hlen_pow2] at hctrl_nat halloc_u64
        omega
      have hmir_len : oldBs.length = 2 ^ k + 8 := by
        dsimp only [oldBs]
        rw [hlen_pow2]
        exact mirrorCtrlBytes_length_of_pow2 hk2 (by simp [hlen_pow2])
      have hx2_eq : h.bucketMask + 9#64 = BitVec.ofNat 64 (2 ^ k + 8) := by
        rw [hbmask, hlen_pow2]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change ((2 ^ k - 1) % 2 ^ 64 + 9) % 2 ^ 64 = (2 ^ k + 8) % 2 ^ 64
        omega
      have hx2_nat : (h.bucketMask + 9#64).toNat = 2 ^ k + 8 := by
        rw [hx2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      wp_call (memsetCallSpec oldBs)
      iDestruct hCallPost as [hctrl_post _]
      wp_steps
      wp_jump
      wp_steps
      have h16_add8 : (a0 + 16#64) + 8#64 = a0 + 24#64 := by
        rw [BitVec.add_assoc]; rfl
      refine EnvsEntails.conseq_goal
        (VDec.V2.wpOps_storePair64_full (oldBs1 := leBytes64 h.growthLeft)
          (oldBs2 := leBytes64 h.items) (by simp) (by simp)) ?_
      dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
      rw [h16_add8]
      iFrame [hgl hitems]
      iIntros [hgl' hitems']
      wp_steps
      wp_jump
      wp_steps
      iMod (tableBucketsOwn_to_empty h.ctrl entries) as hbuckets'
      wp_ret
      let entries' := List.replicate entries.length BucketEntry.empty
      let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
      let h' : RawMapHdr :=
        { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := newGl, items := 0#64 }
      have hnewGl_eq :
          (if ConditionHolds CondCode.CC (VDec.IR.Val.flags (subPState h.bucketMask 8#64)).asFlags = true then
             h.bucketMask
           else (h.bucketMask + 1#64) >>> 3 <<< 3 - (h.bucketMask + 1#64) >>> 3) = newGl := by
        have hcc : ConditionHolds CondCode.CC (VDec.IR.Val.flags (subPState h.bucketMask 8#64)).asFlags =
            BitVec.ult h.bucketMask 8#64 := by
          dsimp only [VDec.IR.Val.asFlags]
          rw [conditionHolds_CC_subPState]
          apply Bool.eq_iff_iff.mpr
          simp [BitVec.lt_def, BitVec.ult]
        rw [hcc, hbmask, hlen_pow2]
        exact clear_growthLeft_bv_eq hk2 hk30
      have hent_len : entries'.length = entries.length := List.length_replicate
      have hent_nonempty : entries'.isEmpty = false := by
        cases hrep : entries' with
        | nil =>
          have h0 : entries'.length = 0 := by rw [hrep]; rfl
          rw [hent_len, hlen_pow2] at h0
          omega
        | cons _ _ => rfl
      have hmir_new :
          List.replicate (2 ^ k + 8) TAG_EMPTY =
            mirrorCtrlBytes entries'.length (entries'.map BucketEntry.ctrlByte) := by
        dsimp only [entries']
        rw [List.length_replicate, hlen_pow2]
        exact replicate_tagEmpty_eq_mirrorCtrlBytes hk2
      have hnewGl_nat : newGl.toNat = fullCapacity (2 ^ k) := by
        dsimp only [newGl]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fullCapacity_pow2_lt_u64 hk2 hk30)]
      have hinv_new : SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat := by
        dsimp only [entries', h']
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hlen_pow2, hnewGl_nat, h0]
        exact swissTableInv_replicate_empty hk2 hk30
      have htag_ff : BitVec.truncate 8 (BitVec.zeroExtend 64 255#32) = TAG_EMPTY := rfl
      iDestruct (congrArg (fun v => ptsTo (a0 + 16#64) .full (leBytes64 v)) hnewGl_eq) as hgl''
      iDestruct (congrArg (fun bs => ptsTo h.ctrl .full bs)
        (by rw [hx2_nat, htag_ff]; exact hmir_new :
          List.replicate (h.bucketMask + 9#64).toNat (BitVec.truncate 8 (BitVec.zeroExtend 64 255#32)) =
          mirrorCtrlBytes entries'.length (entries'.map BucketEntry.ctrlByte))) as hctrl_new
      iExists entries'
      iSplit
      · refine ⟨hent_len, ?_⟩
        dsimp only [entries']
        simp [List.countP_replicate, BucketEntry.isDeleted]
      · iExists h'
        rw [hent_nonempty]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iSplit
        · exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, refinesAssocMap_replicate_empty entries.length⟩
        · iSplitL [hctrl hmask hgl'' hitems']
          · iFrame!
          · iSplit
            · dsimp only [h']
              rw [hent_len]
              exact ⟨hbmask, by rw [hnewGl_nat], rfl, halloc_ne, halloc_al,
                hctrl_nat, halloc_uva, halloc_u64⟩
            · rw [hent_len]
              iFrame!

/-- Symbol-level contract for `hashbrown_clear` matching `HashbrownMapOps.clear_ok`. -/
@[fn_spec "hashbrown_clear"]
theorem hb_clear_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_clear") ctx (hbClearSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_clear]
  exact hb_clear_atom_ok block mapPtr entries m hpl.ven_hb_clear_memset hcode hmemset

end CaseStudies.Hashbrown

end
